//! Writes what the leanVM aggregate verifier of this library is built and tested from, with the Rust leanVM
//! (github.com/leanEthereum/leanVM) at commit 17cb5cc6bb9af2321cfff3a50ccbeaf612e0113b, protocol version 1, the commit
//! of the Ethereum.LeanPq 0.19.2 bindings, and times its native verifier. Copy this file as
//! crates/lean_vm/examples/pq_leanvm.rs of that commit and run it from the repository root:
//!
//!     cargo run --release --locked -p lean_vm --example pq_leanvm -- <folder>
//!     brotli -q 11 -w 24 -c <folder>/AggregationGuest.bin > src/Nethermind.PQ.Ethereum/LeanVm/AggregationGuest.bin.br
//!
//! Into the folder: AggregationGuest.bin, the aggregation program in the compact form LeanVmProgram.cs reads, and the
//! tests' aggregates with their claims (AggregateClaims::to_bytes): LeanVmLeaf, a leaf of three leanSPHINCS claims;
//! LeanVmRoot, a node over that leaf and a 2-claim leanXMSS leaf; LeanVmLeafRate1, 3 and 4, the first leaf proved
//! at the other log inverse rates. Proving is deterministic, so the files do not
//! change. It prints "operation,microseconds" lines.

use std::time::Instant;

use isa::{DerefMode, Op, OutCells};
use lean_vm::{AggregateClaims, AggregateProof, OutputClaims, aggregate, lean_sphincs, lean_xmss, setup};
use verifier::layout::{OP_DEREF, OP_JUMP, OP_KECCAK, OP_MUL, OP_SET, OP_XOR};

/// Repeatable bytes (SplitMix64), as in the other examples: each is copied alone into a leanVM crate, so each keeps a copy.
struct Stream(u64);

impl Stream {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn bytes(&mut self) -> [u8; 32] {
        let mut out = [0; 32];
        for chunk in out.chunks_exact_mut(8) {
            chunk.copy_from_slice(&self.next().to_le_bytes());
        }
        out
    }
}

fn varint(out: &mut Vec<u8>, mut value: u64) {
    while value >= 0x80 {
        out.push(value as u8 | 0x80);
        value >>= 7;
    }
    out.push(value as u8);
}

/// The instruction count, then each instruction: a tag byte (the opcode, then its flags from bit 3) and its offsets
/// and immediates as LEB128 varints, in the order of its bytecode tuple (isa::program's `encode`).
fn compact(program: &[Op]) -> Vec<u8> {
    let mut out = Vec::new();
    varint(&mut out, program.len() as u64);
    for op in program {
        let mut put = |opcode: usize, flags: u8, fields: &[u64]| {
            out.push(opcode as u8 | flags << 3);
            for &field in fields {
                varint(&mut out, field);
            }
        };
        match *op {
            Op::Xor { a, b, c } => put(OP_XOR, 0, &[a.into(), b.into(), c.into()]),
            Op::Mul { a, b, c } => put(OP_MUL, 0, &[a.into(), b.into(), c.into()]),
            Op::Jump { oc, od, of } => put(OP_JUMP, 0, &[oc.into(), od.into(), of.into()]),
            Op::Set { o, k } => put(OP_SET, 0, &[o.into(), k.c0, k.c1]),
            Op::Deref { o1, o2, o3, mode } => {
                let flags = match mode {
                    DerefMode::Cell => 0,
                    DerefMode::Pc => 1,
                    DerefMode::Fp => 2,
                };
                put(OP_DEREF, flags, &[o1.into(), o2.into(), o3.into()]);
            }
            Op::Keccak { m, tail, b8, cap, out: o, in_odd, out_odd, out_cells } => {
                let cells = match out_cells {
                    OutCells::One => 0,
                    OutCells::Two => 1,
                    OutCells::All => 2,
                };
                let flags = u8::from(in_odd) | u8::from(out_odd) << 1 | cells << 2;
                let offsets = [m[0], m[1], m[2], m[3], tail, b8, cap, o].map(u64::from);
                put(OP_KECCAK, flags, &offsets);
            }
        }
    }
    out
}

fn time(name: &str, rounds: usize, mut f: impl FnMut()) {
    for _ in 0..3 {
        f();
    }
    let mut best = f64::MAX;
    for _ in 0..rounds {
        let start = Instant::now();
        f();
        best = best.min(start.elapsed().as_secs_f64() * 1e6);
    }
    println!("{name},{best:.1}");
}

fn main() {
    let folder = std::env::args().nth(1).expect("a folder to write into");
    setup(0);
    let guest = aggregation::unified_guest();
    std::fs::write(format!("{folder}/AggregationGuest.bin"), compact(&guest.prog)).expect("writing the program");

    let mut stream = Stream(8288);
    let sphincs: Vec<_> = (0..3)
        .map(|_| {
            let secret = stream.bytes();
            let message = stream.bytes();
            (lean_sphincs::key_gen(&secret), message, lean_sphincs::sign(&secret, &message))
        })
        .collect();
    let xmss: Vec<_> = (0..2)
        .map(|index| {
            let (secret, public) = lean_xmss::key_gen(&stream.bytes());
            let message = stream.bytes();
            (public, message, lean_xmss::sign(&secret, &message, index))
        })
        .collect();
    let write = |name: &str, (claims, proof): &(AggregateClaims, AggregateProof)| {
        std::fs::write(format!("{folder}/{name}.proof"), proof.to_bytes()).expect("writing a proof");
        std::fs::write(format!("{folder}/{name}.claims"), claims.to_bytes()).expect("writing claims");
    };
    // The bindings prove at log inverse rate 2; the leaves at 1, 3 and 4 cover the verifier's other query schedules.
    for rate in [1, 3, 4] {
        let leaf = aggregate(&[], vec![], sphincs.clone(), None, OutputClaims::All, rate).expect("a leaf");
        write(&format!("LeanVmLeafRate{rate}"), &leaf);
    }
    let leaf_sphincs = aggregate(&[], vec![], sphincs, None, OutputClaims::All, 2).expect("a leaf");
    let leaf_xmss = aggregate(&[], xmss, vec![], None, OutputClaims::All, 2).expect("a leaf");
    let root = aggregate(&[leaf_sphincs.clone(), leaf_xmss], vec![], vec![], None, OutputClaims::All, 2).expect("a node");
    write("LeanVmLeaf", &leaf_sphincs);
    write("LeanVmRoot", &root);

    // The two aggregates the C# benchmark group LeanVm times, in the same way: warm-up, then the fastest of 21 rounds.
    fn verify((claims, proof): &(AggregateClaims, AggregateProof)) -> impl FnMut() + '_ {
        let bytes = proof.to_bytes();
        move || assert!(AggregateProof::from_bytes(&bytes).expect("a proof").verify(claims))
    }
    time("verify a leaf of three leanSPHINCS claims", 21, verify(&leaf_sphincs));
    time("verify the node over two leaves", 21, verify(&root));
}
