# Performance

Unless a section gives a different date, the measurements were taken on 6 December 2026 on one machine using this repository’s benchmark program and the reference implementations’ timing programs.

```powershell
dotnet run --project benchmarks/Nethermind.PQ.Benchmarks -c Release
pwsh scripts/build-native-baselines.ps1     # a C compiler and the SPHINCS+ reference, which the benchmark then loads
pwsh scripts/build-native-references.ps1    # the other C and Rust references: built, then timed
```

- **Machine**: Ryzen 9 9950X3D in a virtual machine with 12 logical processors, Windows 11, .NET 11.0.0. The processor has AVX-512 and the SHA extensions. "All threads" means 12.
- **Libraries**: BouncyCastle 2.7.0 (managed C#), the system library as .NET calls it (CNG), and OpenSSL 3.5.7 (`libcrypto`, called through its EVP interface; it uses the SHA extensions and its assembly Keccak). OpenSSL and BouncyCastle are the SLH-DSA implementations most programs use today.
- **C and Rust references, built on this machine**: the SPHINCS+ reference implementation with AVX2 (the code that PQClean and liboqs ship), the Keccak code package of the Keccak team (XKCP), the LMS implementation of the authors of RFC 8554 (`cisco/hash-sigs`), the XMSS reference implementation of the authors of RFC 8391, leanSig (Rust, on Plonky3) and the leanXMSS and leanSPHINCS crates of leanVM (Rust). They are compiled for this processor, so their compilers use AVX-512 where they can. [The last section](#how-the-references-were-built) has the versions, the commits and the flags.
- **Same work**: every other implementation in a table runs the same parameter set. For SLH-DSA, OpenSSL and BouncyCastle were given the same seeds and message, and the benchmark compares their public key and signature with ours before it times anything: every SLH-DSA table printed "keys and signatures agree". The Rust references of leanXMSS and leanSPHINCS get the same seeds and messages as this library, and the tests check that both make the same keys and signatures, byte for byte.
- **Method**: a row is the fastest of 21 rounds after a warm-up, or of 3 rounds when one call takes more than half a second. Operations whose cost is random (a randomizer search) are the mean over a fixed number of messages, which the row says. Times are for one call, on one thread unless the column says otherwise. The timing programs of the references take the fastest of several rounds in the same way.
- **Several runs**: the complete benchmark was run three times that day (and the leanSig part once more), and the timing programs of the references two or three times. A table shows the fastest value of each row, for this library and for the others alike. One-thread rows of different runs differ by a few percent; rows on all threads differ more, see [all threads](#all-threads).
- **Batches**: none of the references verifies in batches. Where a batch row has a number under "×", it compares one signature in a batch here with a single verification there.

## Against the fastest other implementation

How many times faster this library is than the fastest other implementation of each scheme that could be built or loaded on this machine; one thread, AVX-512.

| Scheme | Fastest other implementation | Key generation | Sign | Verify |
|---|---|---:|---:|---:|
| SLH-DSA, the six SHA2 sets | SPHINCS+ AVX2 (C) | 4.0 to 4.3 | 3.3 to 4.1 | 2.1 to 2.6 |
| SLH-DSA, the six SHAKE sets | SPHINCS+ AVX2 (C) | 2.0 to 3.2 | 2.0 to 3.0 | 1.9 to 2.1 |
| leanXMSS | leanVM (Rust) | 1.19 | 1.10 | 1.56 |
| leanSPHINCS | leanVM (Rust) | 8.9 | 18.0 | 4.5 |
| leanSig | leanSig (Rust) | 1.38 | 18.6 | 5.8 |
| LMS, three sets | hash-sigs (C) | 5.7 to 6.0 | 4.3 to 12.3 | 1.8 to 4.0 |
| XMSS, XMSS^MT | xmss-reference (C) | 23 to 24 | 191 to 230 | 16 to 18 |

What the table does not say:

- **Where this library is behind.** One SHA-256 or SHA-512 hash at a time is faster in OpenSSL (0.065 µs against 0.116 µs for SHA-256 of 55 bytes, 0.113 µs against 0.151 µs for SHA-512 of 111 bytes): .NET gives no access to the SHA extensions of the processor. The schemes hash that way only where one hash needs the result of the one before.
- **Signing of LMS and XMSS is not the same work.** hash-sigs and xmss-reference keep a small state and compute part of the tree again for every signature; this library keeps the tree and signs with one one-time signature. The sections below say what each side stores.
- **leanXMSS and leanSig are close.** Their references use AVX-512 for the same hashes, so the difference is what is left after that: how full the batches are and what is done between two hash calls.
- **Without AVX-512** the order is the same and the distances are smaller; see [without AVX-512](#without-avx-512).

## Hash engines

Microseconds per call.

| Operation | This | BouncyCastle | .NET (system) | OpenSSL | XKCP (C) |
|---|---:|---:|---:|---:|---:|
| Keccak-f[1600], one state | 0.140 |  |  |  |  |
| Keccak-f[1600], eight states | 0.152 |  |  |  | 0.165 |
| Keccak-256 of 64 bytes | 0.150 | 0.231 | 0.302 | 0.206 |  |
| Keccak-256 of 64 bytes, eight messages | 0.191 | 1.81 | 2.40 | 1.65 |  |
| SHA-256 compression, one state | 0.101 |  |  |  |  |
| SHA-256 compression, sixteen states | 0.116 |  |  |  |  |
| SHA-256 of 55 bytes | 0.116 | 0.185 | 0.122 | 0.065 |  |
| SHA-256 of 55 bytes, sixteen messages | 0.133 | 2.87 | 1.92 | 1.01 |  |
| SHA-512 compression, one state | 0.134 |  |  |  |  |
| SHA-512 compression, eight states | 0.144 |  |  |  |  |
| SHA-512 of 111 bytes | 0.151 | 0.236 | 0.246 | 0.113 |  |
| SHA-512 of 111 bytes, eight messages | 0.159 | 1.84 | 1.95 | 0.894 |  |
| Poseidon1 over KoalaBear, width 16, sixteen states | 1.89 | | | | |
| Poseidon1 over KoalaBear, width 24, sixteen states | 3.80 | | | | |
| Poseidon1 over KoalaBear, width 24, one state | 0.656 | | | | |

The system library has SHA3-256 and no Keccak-256; the two differ in one padding byte and cost the same, so its column is SHA3-256. The compression rows for many states are for message words that are already in place, which is how the schemes call them.

One message at a time, this library is 1.37 times faster than OpenSSL for Keccak and behind it for SHA-2 (see above). Many messages at a time is where the difference is: eight Keccak hashes cost what 1.3 cost alone, sixteen SHA-256 hashes cost what 1.1 cost alone. Against OpenSSL that is 8.6 times faster for Keccak, 7.6 times for SHA-256 and 5.6 times for SHA-512. Everything below follows from these rows.

The eight-state Keccak permutation is the kernel of every scheme here that is built on Keccak. XKCP has the same kernel in C with AVX-512 intrinsics, written by the authors of Keccak; compiled by gcc for this processor it takes 0.165 µs, and the C# kernel 0.152 µs.

The same kernels on other instruction sets, on this machine:

| Kernel | AVX-512 | AVX2 (AVX-512 switched off) | No vector instructions |
|---|---:|---:|---:|
| Keccak-f[1600], eight states | 0.152 | 0.512 | 1.58 |
| Keccak-f[1600], one state | 0.140 | 0.155 | 0.155 |
| SHA-256 compression, sixteen states | 0.116 | 0.385 | 1.69 |
| SHA-512 compression, eight states | 0.144 | 0.475 | 1.10 |

With AVX2 only, eight Keccak states are two calls for four states. XKCP's code for four states in AVX2 registers, compiled for a processor without AVX-512, takes 0.254 µs for four states in its fastest form (6 rounds written out) and 0.318 µs in its default form (12 rounds). That is 0.508 µs and 0.636 µs for eight states; this library takes 0.512 µs, which is the same within the scatter of the measurements as the fastest form.

## ML-DSA-44 (FIPS 204)

The `MlDsa44` benchmark verifies a 32-byte message with empty context and includes public key
decoding in both implementations. These measurements used the project's default tiered compilation
and dynamic PGO on 21 December 2026, Windows x64, Ryzen 9 9950X3D, AVX-512, one thread.
Each column shows the best time in microseconds per verification across three runs of 21 warm rounds.

| Runtime | Nethermind.PQ | BouncyCastle 2.7.0 |
|---|---:|---:|
| .NET 10.0.16 | 26.511 | 52.629 |
| .NET 11.0.1 | 26.625 | 52.399 |

Append `-- --group MlDsa44` to the benchmark command above. For .NET 10, add
`-p:NethermindPQTestTargetFramework=net10.0` before `--`.

## SLH-DSA (FIPS 205)

Key generation and signing in milliseconds, verification in microseconds; one thread. "×" is how many times faster this library is than the column on its left. Signing is deterministic in every column.

| Parameter set | Operation | This | SPHINCS+ AVX2 (C) | × | OpenSSL 3.5 | × | BouncyCastle | × |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| SHA2-128s | key generation | 2.29 ms | 9.71 ms | 4.2 | 28.7 ms | 12.5 | 60.3 ms | 26 |
|  | sign | 18.3 ms | 74.9 ms | 4.1 | 219 ms | 11.9 | 534 ms | 29 |
|  | verify | 45.1 µs | 109 µs | 2.4 | 217 µs | 4.8 | 475 µs | 10.5 |
| SHAKE-128s | key generation | 5.98 ms | 12.3 ms | 2.1 | 62.9 ms | 10.5 | 70.8 ms | 11.8 |
|  | sign | 46.1 ms | 92.4 ms | 2.0 | 482 ms | 10.5 | 609 ms | 13.2 |
|  | verify | 67.7 µs | 135 µs | 2.0 | 502 µs | 7.4 | 559 µs | 8.3 |
| SHA2-128f | key generation | 0.038 ms | 0.154 ms | 4.0 | 0.453 ms | 11.8 | 0.955 ms | 25 |
|  | sign | 0.961 ms | 3.62 ms | 3.8 | 10.5 ms | 10.9 | 23.6 ms | 25 |
|  | verify | 116 µs | 308 µs | 2.6 | 638 µs | 5.5 | 1,391 µs | 11.9 |
| SHAKE-128f | key generation | 0.095 ms | 0.193 ms | 2.0 | 0.994 ms | 10.4 | 1.10 ms | 11.6 |
|  | sign | 2.26 ms | 4.53 ms | 2.0 | 23.1 ms | 10.2 | 26.9 ms | 11.9 |
|  | verify | 169 µs | 355 µs | 2.1 | 1,361 µs | 8.0 | 1,501 µs | 8.9 |
| SHA2-192s | key generation | 3.43 ms | 14.6 ms | 4.3 | 42.4 ms | 12.4 | 89.4 ms | 26 |
|  | sign | 38.0 ms | 139 ms | 3.7 | 415 ms | 10.9 | 932 ms | 24 |
|  | verify | 71.0 µs | 167 µs | 2.4 | 334 µs | 4.7 | 664 µs | 9.4 |
| SHAKE-192s | key generation | 8.74 ms | 17.8 ms | 2.0 | 93.1 ms | 10.6 | 103 ms | 11.8 |
|  | sign | 81.8 ms | 173 ms | 2.1 | 841 ms | 10.3 | 1,037 ms | 12.7 |
|  | verify | 94.7 µs | 195 µs | 2.1 | 698 µs | 7.4 | 785 µs | 8.3 |
| SHA2-192f | key generation | 0.057 ms | 0.239 ms | 4.2 | 0.668 ms | 11.8 | 1.39 ms | 25 |
|  | sign | 1.73 ms | 6.50 ms | 3.7 | 18.1 ms | 10.5 | 39.4 ms | 23 |
|  | verify | 186 µs | 435 µs | 2.3 | 968 µs | 5.2 | 2,004 µs | 10.8 |
| SHAKE-192f | key generation | 0.139 ms | 0.282 ms | 2.0 | 1.44 ms | 10.4 | 1.63 ms | 11.7 |
|  | sign | 3.67 ms | 7.63 ms | 2.1 | 37.6 ms | 10.3 | 43.2 ms | 11.8 |
|  | verify | 252 µs | 498 µs | 2.0 | 1,997 µs | 7.9 | 2,229 µs | 8.8 |
| SHA2-256s | key generation | 2.35 ms | 9.70 ms | 4.1 | 27.6 ms | 11.7 | 59.1 ms | 25 |
|  | sign | 38.2 ms | 125 ms | 3.3 | 374 ms | 9.8 | 804 ms | 21 |
|  | verify | 108 µs | 240 µs | 2.2 | 493 µs | 4.6 | 999 µs | 9.3 |
| SHAKE-256s | key generation | 5.78 ms | 12.0 ms | 2.1 | 60.9 ms | 10.5 | 67.8 ms | 11.7 |
|  | sign | 73.0 ms | 158 ms | 2.2 | 738 ms | 10.1 | 892 ms | 12.2 |
|  | verify | 139 µs | 279 µs | 2.0 | 1,014 µs | 7.3 | 1,145 µs | 8.2 |
| SHA2-256f | key generation | 0.147 ms | 0.608 ms | 4.1 | 1.73 ms | 11.7 | 3.69 ms | 25 |
|  | sign | 3.58 ms | 12.7 ms | 3.6 | 36.9 ms | 10.3 | 80.4 ms | 22 |
|  | verify | 209 µs | 438 µs | 2.1 | 1,008 µs | 4.8 | 2,095 µs | 10.0 |
| SHAKE-256f | key generation | 0.364 ms | 1.16 ms | 3.2 | 3.81 ms | 10.5 | 4.31 ms | 11.9 |
|  | sign | 7.56 ms | 22.6 ms | 3.0 | 76.8 ms | 10.2 | 90.3 ms | 11.9 |
|  | verify | 269 µs | 511 µs | 1.90 | 2,009 µs | 7.5 | 2,258 µs | 8.4 |

Over the twelve sets, against the C code: key generation 2.0 to 4.3 times faster, signing 2.0 to 4.1 times, verification 1.9 to 2.6 times. Against OpenSSL: key generation 10.4 to 12.5 times, signing 9.8 to 11.9 times, verification 4.6 to 8.0 times.

The SPHINCS+ reference implements round 3.1 of the submission and not FIPS 205: its signatures differ in a few bytes of encoding and the amount of hashing is the same, so it is a measure of speed and not a source of test vectors. It hashes eight SHA-256 states or four Keccak states at a time, in 256-bit registers. The distance is larger for the SHA2 sets because sixteen SHA-256 states fit one 512-bit register and the reference stays at eight. For the SHAKE sets the compiler turns the four-state Keccak of the reference into AVX-512 instructions on 256-bit registers, which halves its cost (the same code built without AVX-512 is twice as slow, see [without AVX-512](#without-avx-512)), and the distance is the factor of two that is left between four states and eight.

With all threads, and verification in batches (this library only; microseconds per signature for the batches):

| Parameter set | Key generation, 12 threads | Sign, 12 threads | Verify alone | Verify, 64 at once | Verify, 64 at once, 12 threads |
|---|---:|---:|---:|---:|---:|
| SHA2-128s | 0.466 ms | 4.38 ms | 45.1 µs | 26.7 µs | 6.54 µs |
| SHAKE-128s | 1.03 ms | 10.5 ms | 67.7 µs | 49.8 µs | 9.82 µs |
| SHA2-128f | 0.039 ms | 0.252 ms | 116 µs | 72.1 µs | 12.9 µs |
| SHAKE-128f | 0.095 ms | 0.478 ms | 169 µs | 142 µs | 18.3 µs |
| SHA2-192s | 0.597 ms | 8.70 ms | 71.0 µs | 43.9 µs | 9.22 µs |
| SHAKE-192s | 1.34 ms | 19.9 ms | 94.7 µs | 71.7 µs | 12.3 µs |
| SHA2-192f | 0.056 ms | 0.435 ms | 186 µs | 114 µs | 17.0 µs |
| SHAKE-192f | 0.138 ms | 0.709 ms | 252 µs | 207 µs | 24.8 µs |
| SHA2-256s | 0.451 ms | 6.97 ms | 108 µs | 66.3 µs | 12.0 µs |
| SHAKE-256s | 0.866 ms | 14.7 ms | 139 µs | 107 µs | 16.0 µs |
| SHA2-256f | 0.148 ms | 0.926 ms | 209 µs | 125 µs | 18.0 µs |
| SHAKE-256f | 0.205 ms | 1.24 ms | 269 µs | 215 µs | 26.2 µs |

A batch on one thread costs 16 to 41% less per signature than single verifications. Key generation of the "f" sets is one small tree and is not divided among threads.

## leanXMSS

The other column is the Rust reference implementation of the scheme (leanVM, `crates/lean_xmss`), at the last commit that has two layers of trees; on 5 December 2026 the reference changed to one tree of height 32, which this library does not implement yet (see [design](design.md#leanxmss)). Both sides get the same seed and the same 512 messages.

| Operation | This | leanVM (Rust) | × | This, 12 threads |
|---|---:|---:|---:|---:|
| Key generation (the top tree: 13.9 million hashes) | 264 ms | 314 ms | 1.19 | 25.3 ms |
| A new bottom tree and its top-layer signature (once per 65,536 signatures) | 265 ms | 308 ms | 1.16 | 26.3 ms |
| Sign, mean of 512 messages (bottom tree ready; about a million hashes of search) | 19.4 ms | 21.3 ms | 1.10 | 1.94 ms |
| Verify | 10.6 µs | 16.5 µs | 1.56 |  |
| Verify, 64 at once, per signature | 4.32 µs | | 3.8 | 1.46 µs |

The reference also hashes eight states at a time with AVX-512, and it has no batch verification; the last row compares a signature in a batch here with a single verification there. The floor is the hash count multiplied by the kernel time: a tree is 13.9 million hashes, which is 264 ms at 19 ns each; a verification is 186 hashes, 3.5 µs when every state of every call is used, which the batch nearly reaches.

## leanSPHINCS n = 20

The Standard profile benchmark uses 64 different messages and checks every signature before timing.
On a Ryzen 9 9950X3D, Windows x64, .NET 11.0.1 Release with AVX-512, a short run measured 19.54 ms
for key generation and 3.38 ms per signature (mean of 64) on one thread. Verification took 151.7 µs
with the scalar reference and 46.5 µs with `LeanSphincsN20.Verify`. A `VerifyBatch` call on 64 signatures
took 2.10 ms on one thread (32.8 µs per signature) and 0.58 ms with a limit of 12 threads. The benchmark
prints the time for the whole batch. These timings exclude the transaction envelope and gas accounting.

## Earlier leanSPHINCS n = 16

The other column is the Rust reference implementation (leanVM, `crates/lean_sphincs`, the same commit), with the same seed and the same 64 messages.

| Operation | This | leanVM (Rust) | × | This, 12 threads | Plain code, one hash at a time |
|---|---:|---:|---:|---:|---:|
| Key generation (271,361 hashes) | 5.39 ms | 48.0 ms | 8.9 | 0.961 ms | 102 ms |
| Sign, mean of 64 messages (about 252,000 hashes) | 5.12 ms | 92.2 ms | 18.0 | 0.925 ms | 193 ms |
| Verify (515 hashes) | 20.2 µs | 91.7 µs | 4.5 |  | 205 µs |
| Verify, 64 at once, per signature | 11.6 µs | | 7.9 | 3.58 µs | |

The reference hashes one message at a time, and its signing builds the top tree again for every signature, which is why a signature costs it about twice a key generation. This library keeps the top tree in the key. The last column is the plain implementation that the tests check against (the same algorithm on the library's one-state Keccak, without batching). The floor of a batched verification is 9.80 µs: 515 eight-state permutations for eight signatures.

## leanSig

The production parameters of the lean specification (lifetime 2^32, 46 chains of 8 positions, Poseidon1 over KoalaBear). The other column is the Rust implementation of the specification (`leanEthereum/leanSig`, on Plonky3, which has AVX-512 code for the field and the permutation).

| Operation | This | leanSig (Rust) | × | This, 12 threads |
|---|---:|---:|---:|---:|
| Key generation of the smallest key (131,072 epochs) | 5.99 s | 8.30 s | 1.38 | 0.690 s |
| Key generation, per 1,024 epochs | 46.4 ms | | | 7.14 ms |
| Sign (840 attempts on average) | 234 µs | 4,367 µs | 18.6 | |
| Verify | 57.5 µs | 335 µs | 5.8 | |
| Verify, 256 at once, per signature | 29.1 µs | | 11.5 | 4.51 µs |

Signing is the mean over 64 random messages here and over 256 there; the messages are not the same ones, the number of attempts is the same on average. A signature is nearly all search for the randomness: this library tries sixteen values at a time and rejects most of them from the digit sum before it extracts a digit. Key generation on all threads is compared in [all threads](#all-threads), where both programs were run alternately.

## leanVM aggregate verification

Both tables in this section predate the change to a reusable 4 KiB Merkle buffer. With that change, `--group LeanVm --quick` on Windows x64 (.NET 11.0.1) reported about 0.88 MB allocated per leaf verification and 0.90 MB per node verification.

The first table shows measurements from an Apple M2 Max (ARM64, macOS 15.7) on 9 December 2026 with `--group LeanVm`. The managed verifier uses `PMULL` for field multiplication. The [pinned Rust verifier](https://github.com/leanEthereum/leanVM/blob/17cb5cc6bb9af2321cfff3a50ccbeaf612e0113b/crates/verifier/src/field.rs#L4-L28) uses integer multiplication and runs through its .NET bindings `Ethereum.LeanPq` 0.19.2 in the same process. Both verify the tests' fixed-seed aggregates (`LeanVmLeaf`, `LeanVmRoot`), which `benchmarks/native/leanvm_bench.rs` writes and times in Rust the same way. Both verifiers run on one thread. Fastest of 21 rounds after a warm-up.

| Aggregate | Size | This, .NET 11 | This, .NET 10 | leanVM (Rust) | × | This, no hardware intrinsics | Allocated by one verification |
|---|---:|---:|---:|---:|---:|---:|---:|
| Leaf, 3 leanSPHINCS claims | 160,016 B | 5.35 ms | 5.04 ms | 7.75 ms | 1.45 | 10.8 ms | 1.07 MB |
| Node over that leaf and a 2-claim leanXMSS leaf | 187,624 B | 7.26 ms | 7.28 ms | 12.2 ms | 1.68 | 15.7 ms | 1.12 MB |

The aggregation program is expanded and checked once per process, in 0.4 to 0.9 s (`LeanVmAggregate.Prepare`). An evaluation of the program's bytecode costs 2.7 ms (5.7 ms without hardware intrinsics): a leaf, which defers the all-zeros point, makes one, at the bus's bytecode point; a node makes a second, at its non-zero deferred point. Decoding the proof takes 0.9 ms. The “This, no hardware intrinsics” column uses `DOTNET_EnableHWIntrinsic=0`, which selects the same plain carry-less multiply as x64 without `PCLMULQDQ`. The last column reports managed allocation.

On x64, an AMD EPYC 7642 (Zen 2, AVX2, Keccak four states at a time), .NET 11, the same driver, the range of two runs:

| Aggregate | This, .NET 11 | leanVM (Rust) | × | Allocated by one verification |
|---|---:|---:|---:|---:|
| Leaf, 3 leanSPHINCS claims | 9.46–9.68 ms | 18.6–20.5 ms | 2.0 | 1.07 MB |
| Node over that leaf and a 2-claim leanXMSS leaf | 13.7–14.6 ms | 28.9–30.5 ms | 2.1 | 1.12 MB |

There, decoding the root proof takes 0.85 ms with its tree nodes hashed four at a time, 1.73 ms one at a time.

## LMS and HSS (RFC 8554)

Key generation in milliseconds, signing and verification in microseconds; one thread except the last column.

| Parameter set | Operation | This | hash-sigs (C) | × | BouncyCastle | × | This, 12 threads |
|---|---|---:|---:|---:|---:|---:|---:|
| LMS, height 10, w = 4 | key generation | 8.58 ms | 50.0 ms | 5.8 | 204 ms | 24 | 1.23 ms |
|  | sign | 6.34 µs | 27.5 µs | 4.3 | 100 µs | 15.8 |  |
|  | verify | 12.3 µs | 23.5 µs | 1.90 | 105 µs | 8.6 |  |
| LMS, height 10, w = 8 | key generation | 66.7 ms | 379 ms | 5.7 | 1,600 ms | 24 | 8.82 ms |
|  | sign | 35.2 µs | 183 µs | 5.2 | 716 µs | 20 |  |
|  | verify | 47.4 µs | 189 µs | 4.0 | 920 µs | 19.4 |  |
| LMS, height 15, w = 4 | key generation | 268 ms | 1,604 ms | 6.0 | 6,595 ms | 25 | 27.0 ms |
|  | sign | 6.32 µs | 77.6 µs | 12.3 | 103 µs | 16.3 |  |
|  | verify | 13.5 µs | 23.9 µs | 1.77 | 108 µs | 8.0 |  |
| HSS, two levels of height 10, w = 4 | key generation | 17.2 ms | 50.2 ms | 2.9 | 410 ms | 24 | 2.35 ms |
|  | sign | 6.36 µs | 78.2 µs | 12.3 | 103 µs | 16.1 |  |
|  | verify | 23.3 µs | 45.9 µs | 2.0 | 188 µs | 8.1 |  |

hash-sigs is the implementation of the authors of the RFC. It takes its SHA-256 from OpenSSL (the SHA extensions), one hash at a time, and it was given all the memory it asks for (a target of 1 GiB and 1 MiB of auxiliary data). It still leaves part of the tree work to signing, so its signing time grows with the height (27.5 µs at height 10, 77.6 µs at height 15), and for HSS its key generation builds only the top tree. This library and BouncyCastle keep the trees of the key, so signing is one one-time signature in both. Verification is the same work in all three.

## XMSS and XMSS^MT (RFC 8391)

| Parameter set | Operation | This | xmss-reference (C) | × | This, 12 threads |
|---|---|---:|---:|---:|---:|
| XMSS-SHA2_10_256 | key generation | 34.6 ms | 814 ms | 24 | 4.68 ms |
|  | sign | 18.8 µs | 3,597 µs | 191 |  |
|  | verify | 26.6 µs | 435 µs | 16.4 |  |
| XMSSMT-SHA2_20/2_256 | key generation | 68.7 ms | 1,641 ms | 24 | 9.25 ms |
|  | sign | 19.1 µs | 4,395 µs | 230 |  |
|  | verify | 50.0 µs | 884 µs | 17.7 |  |
| XMSS-SHA2_16_256 | key generation | 2.26 s | 52.7 s | 23 | 0.202 s |

xmss-reference is the implementation of the authors of the RFC, in its fast variant, which keeps the state of the BDS tree traversal in the secret key; it takes its SHA-256 from OpenSSL, one hash at a time. A signature there computes leaves of the tree again (thousands of hashes); this library keeps the whole tree, so a signature here is one WOTS+ signature and a path lookup. The difference in signing is this difference in what is stored. Key generation and verification are the same work on both sides. BouncyCastle for C# has no XMSS, and OpenSSL has none either. Key generation is at the floor: 4.67 million compressions for XMSS-SHA2_10_256 are 33.9 ms at the kernel's 7.2 ns, and it takes 34.6 ms.

## The basic schemes

Microseconds per call, with 32-byte values; the second column is the plain implementation of the tests on BouncyCastle's Keccak, one hash at a time.

| Scheme | Operation | This | Plain code |
|---|---|---:|---:|
| Lamport | key generation / sign / verify | 40.9 / 21.6 / 24.6 | 426 / 210 / 226 |
| WOTS, w = 16 | key generation / sign / verify | 29.3 / 15.4 / 16.3 | 315 / 164 / 153 |
| WOTS+, w = 16 | key generation / sign / verify | 29.5 / 15.6 / 16.3 | 322 / 163 / 156 |
| WOTS+, w = 4 | key generation / sign / verify | 17.9 / 9.77 / 10.6 | 183 / 97.1 / 92.1 |
| Target sum, 58 chains of 4, sum 106 | key generation / sign / verify | 8.49 / 9.15 / 4.67 | 81.5 / 93.7 / 36.1 |
| Target sum, 64 chains of 4, sum 128 | key generation / sign / verify | 8.50 / 266 / 4.71 | 88.1 / 3,412 / 36.9 |
| HORS, 2^12 values, 21 revealed | key generation / sign / verify | 327 / 329 / 13.6 | 3,382 / 3,393 / 80.0 |
| FORS, 33 trees of height 6 | key generation / sign / verify | 171 / 172 / 11.8 | 1,742 / 1,761 / 69.7 |
| FORS, 14 trees of height 12 | key generation / sign | 4,565 / 4,638 | 49,874 / 58,129 |
| Merkle tree of height 6 over WOTS+, w = 16 | key generation / sign / verify | 1,808 / 15.6 / 17.8 | 20,437 / 157 / 162 |

## Without AVX-512

The same machine with AVX-512 switched off for .NET, which is the code that a processor with AVX2 only runs:

```powershell
$env:DOTNET_EnableAVX512 = '0'
dotnet run --project benchmarks/Nethermind.PQ.Benchmarks -c Release
```

The references were built again for such a processor (`-march=x86-64-v3` for C, `target-cpu=x86-64-v3` for Rust), so that they do not use AVX-512 either: `scripts/build-native-baselines.ps1 -Arch x86-64-v3 -Output native-avx2` with `NETHERMIND_PQ_NATIVE=native-avx2` for the benchmark, and `scripts/build-native-references.ps1 -Arch x86-64-v3`. The Keccak of leanVM chooses AVX-512 while the program runs, whatever the compiler was told; the script takes that one choice out of its source. hash-sigs and xmss-reference do not change: their SHA-256 is OpenSSL's.

One thread; full rounds, except SLH-DSA with short rounds (`--quick`). The other implementation is the reference of the tables above: leanVM, leanSig, SPHINCS+, hash-sigs, xmss-reference. "×" is how many times faster this library is than it on the same instruction set, "÷" how many times slower the row is than the same row of this library with AVX-512.

| Scheme | Operation | This, AVX2 | Other, AVX2 | × | ÷ |
|---|---|---:|---:|---:|---:|
| leanXMSS | key generation | 876 ms | 940 ms | 1.07 | 3.3 |
|  | sign, mean of 512 messages | 62.8 ms | 67.9 ms | 1.08 | 3.2 |
|  | verify | 18.3 µs | 20.6 µs | 1.13 | 1.73 |
|  | verify, 64 at once, per signature | 12.6 µs | 20.6 µs | 1.63 | 2.9 |
| leanSPHINCS | key generation | 17.6 ms | 48.1 ms | 2.7 | 3.3 |
|  | sign, mean of 64 messages | 16.6 ms | 93.2 ms | 5.6 | 3.3 |
|  | verify, measured before the one-state change | 61.2 µs | 92.2 µs | 1.51 | 3.0 |
|  | verify, 64 at once, per signature, measured before the one-state change | 35.7 µs | 92.2 µs | 2.6 | 3.1 |
| leanSig | key generation of the smallest key | 10.1 s | 12.1 s | 1.20 | 1.68 |
|  | sign | 360 µs | 3,742 µs | 10.4 | 1.54 |
|  | verify | 211 µs | 279 µs | 1.32 | 3.7 |
|  | verify, 256 at once, per signature | 49.6 µs | 279 µs | 5.6 | 1.70 |
| SLH-DSA-SHA2-128s | key generation | 8.19 ms | 11.4 ms | 1.39 | 3.6 |
|  | sign | 62.0 ms | 86.7 ms | 1.40 | 3.4 |
|  | verify | 87.2 µs | 124 µs | 1.42 | 1.94 |
|  | verify, 64 at once, per signature | 69.6 µs | 124 µs | 1.78 | 2.6 |
| SLH-DSA-SHAKE-128s | key generation | 19.4 ms | 24.6 ms | 1.27 | 3.2 |
|  | sign | 147 ms | 191 ms | 1.30 | 3.2 |
|  | verify | 174 µs | 229 µs | 1.31 | 2.6 |
|  | verify, 64 at once, per signature | 153 µs | 229 µs | 1.50 | 3.1 |
| LMS, height 10, w = 4 | key generation | 27.9 ms | 49.7 ms | 1.78 | 3.3 |
|  | sign | 16.4 µs | 27.2 µs | 1.65 | 2.6 |
|  | verify | 21.9 µs | 23.5 µs | 1.07 | 1.78 |
| XMSS-SHA2_10_256 | key generation | 114 ms | 810 ms | 7.1 | 3.3 |
|  | sign | 57.5 µs | 3,579 µs | 62 | 3.1 |
|  | verify | 73.9 µs | 437 µs | 5.9 | 2.8 |

The 54 chained one-state calls of a leanSPHINCS verification now take the one-state `Permute` (0.157 µs, [design.md](design.md)) instead of the AVX2 `PermuteX8` (0.512 µs), so these kernel figures predict about 19 µs less per verification; this has not been measured.

What the table says:

- **Keccak and SHA-256.** Key generation and signing are 2.6 to 3.6 times slower than with AVX-512, which is about the ratio of the kernels (3.4 for eight Keccak states, 3.3 for sixteen SHA-256 states). The verification of one signature loses 1.7 to 3.0 times, depending on how well one signature fills the wider batches of the AVX-512 path (the leanSPHINCS rows were measured before the one-state change).
- **leanSig** loses 1.5 to 1.7 times where it works in batches. Its single verification loses 3.7 times: the hashes that depend on one another (the leaf sponge and the Merkle path) use the one-state Poseidon1 that keeps a state in a 512-bit and a 256-bit register, and without AVX-512 they run in plain code. `VerifyBatch` does not have this problem.
- **Against the references on the same instruction set**, this library stays ahead in every row. For SLH-DSA over all twelve sets: key generation 1.24 to 1.43 times faster than the SPHINCS+ code, signing 1.25 to 1.40 times, verification 1.25 to 1.42 times; here both sides hash four Keccak states or eight SHA-256 states per instruction, so this is the distance between the two programs and no longer between two register widths. leanXMSS is 1.07 to 1.13 times faster than its reference.
- **Against the libraries.** OpenSSL and BouncyCastle are not affected by the setting. Over the twelve SLH-DSA sets the AVX2 path generates keys 3.3 to 3.7 times faster than OpenSSL, signs 3.3 to 3.6 times faster and verifies 2.5 to 3.0 times faster.
- **Batch verification of SLH-DSA** gains less here: 3 to 20% per signature on one thread, against 16 to 41% with AVX-512. A single verification already fills the narrower calls of this path well.

## All threads

Rows on all threads are less repeatable on this machine than rows on one thread, for two reasons that were measured:

- Twelve busy threads together need 20 to 29% more processor time than one thread needs for the same work (the leaves of one leanSig bottom tree: 3.89 s of processor time against 3.02 s with AVX-512, 6.23 s against 5.21 s with AVX2). Each processor alone is as fast as any other, so this is the machine under full load and not the way the work is divided: dedicated threads and threads pinned to processors were no faster than the parallel loop of the library.
- The time of one and the same program on all threads changes from hour to hour. The Rust leanSig key generation took 771 ms in one run and about 900 ms in another, and 1,092 ms and about 1,320 ms when built for AVX2.

To compare two implementations on all threads, they were therefore run one after the other, three times. Key generation of the smallest leanSig key (131,072 epochs), each number the best of three keys:

| Instruction set | This, 12 threads | leanSig (Rust), 12 threads | × |
|---|---:|---:|---:|
| AVX-512 | 695 to 721 ms | 892 to 916 ms | 1.24 to 1.32 |
| AVX2 (AVX-512 switched off; the Rust code built for x86-64-v3) | 1,132 to 1,181 ms | 1,309 to 1,332 ms | 1.13 to 1.16 |

The "12 threads" columns of the tables above come from the complete runs and are not paired in this way; read them as what twelve threads gave at that hour.

## How the references were built

Two scripts download, build and run them. They write only inside the repository, under `artifacts`. The Rust toolchain is not downloaded by them and has to be installed first. Every source is fetched at a fixed commit, and the Rust programs are built with the lock file of their repository.

- **Compilers**: gcc 15.2.0 from w64devkit 2.7.0, with `-O3 -march=native -mtune=native -fomit-frame-pointer`; Rust 1.100.1 (`stable-x86_64-pc-windows-gnu`), with `--release --locked` and `target-cpu=native`.
- **SPHINCS+** (`scripts/build-native-baselines.ps1`): `sphincs/sphincsplus` at commit `7ec789ace6874d875f4bb84cb61b81155398167e`, the `sha2-avx2` and `shake-avx2` implementations with the "simple" parameters, one DLL per parameter set in `artifacts/native`. The C# benchmark loads the DLLs and times them in its own rounds, beside this library.
- **XKCP** (`scripts/build-native-references.ps1`, as all that follow): `XKCP/XKCP` at `d789b57c26dd7d5f628f7527c2bd006bc33b6a93`; `KeccakP-1600-times8` with AVX-512 and, for the build without AVX-512, `KeccakP-1600-times4` with AVX2 in its three forms. Timing program: `benchmarks/native/keccakx8_bench.c`, `keccakx4_bench.c`.
- **LMS and HSS**: `cisco/hash-sigs` at `77688282cbfc0070f5355efeae8d2ea2f57b9168`, its build for one thread, SHA-256 from the `libcrypto` of OpenSSL 3.5.7. Timing program: `benchmarks/native/lms_bench.c`.
- **XMSS**: `XMSS/xmss-reference` at `171ccbd26f098542a67eb5d2b128281c80bd71a6`, `xmss_core_fast.c`, SHA-256 from the same `libcrypto`. Timing program: `benchmarks/native/xmss_bench.c`.
- **leanSig**: `leanEthereum/leanSig` at `c08a3bae74b0d85379cab72dcbefa4091546ecbb`, the instantiation `SIGAbortingTargetSumLifetime32Dim46Base8`. Timing program: `benchmarks/native/leansig_bench.rs`; one thread is `RAYON_NUM_THREADS=1`.
- **leanVM aggregates**: `leanEthereum/leanVM` at `17cb5cc6bb9af2321cfff3a50ccbeaf612e0113b`, through the `Ethereum.LeanPq` 0.19.2 package built from it, on macOS (ARM64). `benchmarks/native/leanvm_bench.rs`, run with Rust 1.99.0, writes the embedded program and the tests' aggregates, and times the verifier in Rust on the same aggregates as `--group LeanVm` (8.60 ms for the leaf, 12.6 ms for the node).
- **leanXMSS and leanSPHINCS**: `leanEthereum/leanVM` at `324c10bd3ecfc33375e53e3a4d8573fed145f381`, the last commit before leanXMSS became one tree. Timing programs: `benchmarks/native/leanxmss_bench.rs`, `leansphincs_bench.rs`; with `-Vectors` they also write the keys and signatures that the tests of this library compare with.

What the scripts printed is in `artifacts/native-references.txt` and `artifacts/native-references-x86-64-v3.txt` (the folder is not in git).
