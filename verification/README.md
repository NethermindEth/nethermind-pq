# Verification

Machine-checked proofs, with [LeanCIL](https://github.com/NethermindEth/LeanCIL), about the compiled leanSPHINCS
verifier of `Nethermind.PQ.Ethereum`, against the Lean specification of
[ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs). LeanCIL extracts a method's CIL from the Release
assembly into Lean and checks a proof against its semantics, so a proof is about the code that ships. We prove IL, not
machine code: the JIT and the .NET runtime are trusted.

## Layout

One Lake project, one LeanCIL pin and one `gates.json`.

- `Specs/LeanSphincs/` is ethereum/lean-sphincs's `formal/Scheme/` at 164608f, vendored by
  `scripts/vendor-lean-sphincs-spec.py` (see [its README](Specs/LeanSphincs/README.md)); `SpecTests/` holds its known
  answers, checked by `#guard` when the library builds.
- `Nethermind/PQ/Ethereum/LeanSphincs/` mirrors the C# namespace: `Model.lean` writes each verified method as the
  function of words it computes, `Refinement.lean` proves those functions equal to the specification's, and
  `Gates/` proves each compiled method computes its function. A gate extracts its method with the methods it calls,
  so `Contracts.lean` states each callee's contract once, with a command that proves it in every gate that needs it. Gate proofs import the extracted program, so
  `leancil gates` checks them and `lake build` does not; so is `Hashing.lean`, which imports the `Keccak256` interface.
- `Params.lean` names the byte sizes the statements use, such as `sigLen` and `layerSigLen`, as notations for their
  numerals, each with a lemma tying it to the specification's parameters.
- `interface/` is the interface of the assumed `Keccak256` contract, a Lake project of its own, and `contracts/` the
  contract it exports.
- `Audit.lean` checks the axioms of everything `lake build` builds.
- `artifacts/gates/<gate>` is LeanCIL's output.

## What is proved

| Method of `LeanSphincsN18Core` | Gate | Specification |
| --- | --- | --- |
| `Height(int)` | `Height-scalar`: returns `height` | `height_eq`: `LAYERS` of each layer |
| `LayerOffset(int)` | `LayerOffset-scalar`: returns `layerOffset` | `layerOffset_eq`: where `verify` takes each layer's part |
| `PositionTree(uint, int)` | `PositionTree-scalar`: returns `positionTree` | `position_eq`: the pair is `position` at each layer |
| `PositionLeaf(uint, int)` | `PositionLeaf-scalar`: returns `positionLeaf` | `position_eq` |
| `WriteBigEndian(Span<byte>, ulong, int)` | `WriteBigEndian-scalar`: `writeBigEndianContract`, writes `bigEndian` to the first `width ≤ 8` bytes, nothing else | `bigEndian_eq`: the bytes are `be` |
| `WriteAddress(Span<byte>, int, ulong, int, uint, uint, uint)` | `WriteAddress-scalar`: `writeAddressContract`, writes `addressBytes` to the first 22 bytes, nothing else, through four calls to `WriteBigEndian` | `addressBytes_eq`: the bytes are `adrs` |
| `Digits(ReadOnlySpan<byte>, Span<int>)` | `Digits-scalar`: `digitsContract`, writes `digitList` to the first 36 ints of a span apart from the hash, returns their sum | `digit_eq`: of a 32-byte hash, the digits `digits` takes; `digitList_eq_digits`: the 36 digits are `digits` |
| `WriteDigestInput(Span<byte>, ReadOnlySpan<byte> ×4)` | `WriteDigestInput-scalar`: writes `digestInputBytes` (`r ‖ P ‖ root ‖ 0x00 ‖ 0x28 ‖ Context ‖ message`) to the first 132 bytes of a span apart from its inputs, nothing else | `digestInputBytes_eq`: the bytes are what `digest` hashes; `digest_eq_split`: with `SplitDigest`, the pair is `digest`'s |
| `SplitDigest(ReadOnlySpan<byte>, Span<int>)` | `SplitDigest-scalar`: writes `forsIndices` to the first 16 ints of a span apart from the hash, returns `leafIndex` | `forsIndex_eq`, `leafIndex_eq`: of a 32-byte hash, the indices `digest` takes; `digest_eq_split` |
| `Th(ReadOnlySpan<byte>, int, Span<byte>)` | `Th-scalar`: `thContract`, writes the first 18 bytes of `keccakBytes` of the span's first `40 + payload` bytes to a span apart from it, nothing else, given `Keccak256`'s assumed contract | `thBytes_eq`: of `P ‖ address ‖ x`, the bytes are `th` |
| `Climb(Span<byte>, int, ulong, int, uint, uint, ReadOnlySpan<byte>, int, Span<byte>)` | `Climb-scalar`: `climbContract`, replaces an 18-byte node by `climbNode` of it through a call to `WriteAddress` and one to `Th` per level, writing nothing but the node and bytes 18 to 75 of the buffer, given `Keccak256`'s assumed contract | `climbNode_eq`: the node is `climb`'s through the tree of `th` at the address's layer, tree, type and key pair |
| `ForsPublicKey(Span<byte>, ulong, uint, ReadOnlySpan<int>, ReadOnlySpan<byte>, Span<byte>)` | `ForsPublicKey-scalar`: `forsContract`, writes `forsKey` to an 18-byte key through calls to `WriteAddress`, `Th` and `Climb` for each of the 16 trees and to `WriteAddress` and `Th` for their roots, writing nothing but the key and bytes 18 to 327 of the buffer, given `Keccak256`'s assumed contract | `forsKey_eq`: of indices below `2^A` and a 3,168-byte opening, the key is `forsPkFromSig`'s |
| `WotsPublicKey(Span<byte>, int, ulong, uint, ReadOnlySpan<byte>, ReadOnlySpan<byte>, Span<byte>)` | `WotsPublicKey-scalar`: `wotsContract`, returns whether the 36 digits of the message's hash sum to 340 and, if they do, writes `wotsKey` to an 18-byte key through `Keccak256` and `Digits` calls, calls to `WriteAddress` and `Th` for each step of the 36 chains and to `WriteAddress` and `Th` for their ends, writing nothing but the key and bytes 18 to 687 of the buffer, given `Keccak256`'s assumed contract | `wotsKey_eq`: of a 652-byte signature, `wotsPkFromSig` rejects exactly when the digits do not sum to 340, and otherwise returns the key |
| `Verify(ReadOnlySpan<byte> ×3)` | `Verify-scalar`: `verifyContract`, returns `verifyBytes` of a public key, message and signature, writing no caller memory, through calls to `WriteDigestInput`, `Keccak256`, `SplitDigest`, `ForsPublicKey`, and for each of the three layers `PositionTree`, `PositionLeaf`, `Height`, `LayerOffset`, `WotsPublicKey` and `Climb`, then comparing the node with the root through `SequenceEqual`, given `Keccak256`'s assumed contract | `verify_eq`: the result is `verify`'s |

`Th`, `Climb`, `ForsPublicKey`, `WotsPublicKey` and `Verify` hash with `Nethermind.PQ.Hashing.Keccak.Keccak256`, which is not proved.
`interface/exports.json` exports its contract (`interface/NethermindPQ/Hashing/Contracts.lean`) as an assumption,
that it computes Keccak-256, to `contracts/Nethermind.PQ.leancil.contracts`, and their gates import it. Those gates
hold given that assumption. The five callers require a valid static registry for all descriptors in the linked
program and the round-constant table. The `Keccak256` contract requires `StaticWorldValid [roundConstants]`.
An empty registry is allowed. If the table is cached, its field descriptor and 192 bytes must agree with the
24 little-endian round constants from the specification. Recheck the field identity, alignment and data against the scalar extraction
when updating the assembly.

An interface cannot share a module with the proofs that import it, so the interface states
Keccak-256 with its own copy of the specification's definitions, and `keccak256Bytes_eq` (`Hashing.lean`) proves the
two equal. Its modules are under `NethermindPQ`, not `Nethermind`, because a gate's workspace puts them first on Lean's
search path, where a `Nethermind` directory would hide the proof modules. To re-export after the assembly or the interface changes, run `leancil export-contracts exports.json --output
../contracts/Nethermind.PQ.leancil.contracts` in `interface/` and update the interface digest in `gates.json`.

Each gate takes about 10 to 60 seconds once LeanCIL's library is built, except `Verify`, which takes about 10 minutes. Its axioms are `propext` and `Quot.sound`,
with `Classical.choice` for the gates over spans. `Audit.lean` fails `lake build` if any declaration of the
specification, `Params`, `Model`, `Contracts`, `Digest`, `Positions` or `Refinement` depends on an axiom other than `propext`, `Classical.choice` and
`Quot.sound`, `sorryAx` included.

## Not yet proved

`Position`, which the signer calls, returns the pair of `PositionTree` and
`PositionLeaf` through out parameters and is not proved.

## Pins

- LeanCIL `783b78f4d1bc288c43c927087810d4ac86041c7c` (Lean 4.35.0, .NET SDK 11), from the integration branch
  `integration/nethermind-pq-leansphincs`. The contract interface uses recursive definitions, which need
  [LeanCIL #810](https://github.com/NethermindEth/LeanCIL/pull/810). The other prerequisites have merged into
  LeanCIL `main` (contract handling in #763, #764, #799 and #809, `SequenceEqual` in #800, stack limits in #811
  and Arm64 SHA3 in #755).
- ethereum/lean-sphincs `164608f`.
- .NET SDK `11.0.100`, which builds the `Nethermind.PQ.dll` (SHA-256 in `gates.json`) that the gates and the `Keccak256`
  contract pin. Another SDK, `11.0.100-rc.1.26425.128` among them, can compile a different assembly that the gates
  reject; `verification.yml` pins this one.

## Run

Install elan, jq, .NET SDK `11.0.100` and the `leancil` tool built from the pinned revision.
Run from the repository root. The checked-in `global.json` permits roll-forward. As in CI, pin the
SDK for the proof build. This subshell restores your original SDK selection on exit.

```bash
(
set -eu
root=$PWD
original=$(mktemp)
cp -p global.json "$original"
trap 'mv "$original" "$root/global.json"' EXIT
jq '.sdk.version = "11.0.100" | .sdk.rollForward = "disable"' "$original" > global.json
dotnet --version
dotnet build src/Nethermind.PQ.Ethereum/Nethermind.PQ.Ethereum.csproj -c Release -f net11.0 \
  -p:ContinuousIntegrationBuild=true -p:IncludeSourceRevisionInInformationalVersion=false -p:DebugType=none

cd verification
lake build
leancil gates gates.json
)
```

A cold `leancil gates` first builds LeanCIL's certified library (several minutes). `.github/workflows/verification.yml`
runs both on every change to the verifier or the proofs.
