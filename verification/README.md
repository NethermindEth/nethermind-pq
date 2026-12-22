# Verification

[LeanCIL](https://github.com/NethermindEth/LeanCIL) checks 14 methods of the internal scalar `LeanSphincsN20Core`
against the [ethereum/lean-sphincs specification](Specs/LeanSphincs/README.md). The input is the CIL in the .NET 11
Release build below. The `-scalar` gates use the extraction profile with hardware intrinsics disabled. Five proofs,
including `Verify`, assume the `Keccak256` contract. The JIT, runtime and machine code are outside the proof.

With AVX-512, AVX2 or Arm64 AdvSimd enabled, `LeanSphincsN20.Verify` and `VerifyBatch` use the vector verifier.
They select `LeanSphincsN20Core.Verify` when the Keccak vector width is one. Call `LeanSphincsN20.VerifyScalar`
to select that core explicitly. This choice leaves hardware acceleration inside Keccak enabled where available.
CI checks the scalar forwarder's IL and compares vector results with the reference, including a separate check
of each lane's digit sums before root comparison. The proof excludes the public dispatch, SIMD, signing and key generation.
The separate `LeanSphincs.Verify` and `LeanSphincs.VerifyBatch` paths are also outside its scope.

The proof for `LeanSphincsN20Core.Verify` uses `verify_eq` to state its result directly in terms of
`leanSphincs.Spec.verify`. It preserves the preconditions on the input spans, stack and static data and the
guarantee that the verifier writes no caller memory.

## Layout

One Lake project, one LeanCIL pin and one `gates.json`.

- `Specs/LeanSphincs/` is ethereum/lean-sphincs's `formal/Scheme/` at b8baf1b, vendored by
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

| Method of `LeanSphincsN20Core` | Gate | Specification |
| --- | --- | --- |
| `Height(int)` | `Height-scalar`: returns `height` | `height_eq`: `LAYERS` of each layer |
| `LayerOffset(int)` | `LayerOffset-scalar`: returns `layerOffset` | `layerOffset_eq`: where `verify` takes each layer's part |
| `PositionTree(uint, int)` | `PositionTree-scalar`: returns `positionTree` | `position_eq`: the pair is `position` at each layer |
| `PositionLeaf(uint, int)` | `PositionLeaf-scalar`: returns `positionLeaf` | `position_eq` |
| `WriteBigEndian(Span<byte>, ulong, int)` | `WriteBigEndian-scalar`: `writeBigEndianContract`, writes `bigEndian` to the first `width ≤ 8` bytes, nothing else | `bigEndian_eq`: the bytes are `be` |
| `WriteAddress(Span<byte>, int, ulong, int, uint, uint, uint)` | `WriteAddress-scalar`: `writeAddressContract`, writes `addressBytes` to the first 22 bytes, nothing else, through four calls to `WriteBigEndian` | `addressBytes_eq`: the bytes are `adrs` |
| `Digits(ReadOnlySpan<byte>, Span<int>)` | `Digits-scalar`: `digitsContract`, writes `digitList` to the first 40 ints of a span apart from the hash, returns their sum | `digit_eq`: of a 32-byte hash, the digits `digits` takes; `digitList_eq_digits`: the 40 digits are `digits` |
| `WriteDigestInput(Span<byte>, ReadOnlySpan<byte> ×4)` | `WriteDigestInput-scalar`: writes `digestInputBytes` (`r ‖ P ‖ root ‖ 0x00 ‖ 0x12 ‖ Context ‖ message`) to the first 120 bytes of a span apart from its inputs, nothing else | `digestInputBytes_eq`: the bytes are what `digest` hashes; `digest_eq_split`: with `SplitDigest`, the pair is `digest`'s |
| `SplitDigest(ReadOnlySpan<byte>, Span<int>)` | `SplitDigest-scalar`: writes `forsIndices` to the first 17 ints of a span apart from the hash, returns `leafIndex` | `forsIndex_eq`, `leafIndex_eq`: of a 32-byte hash, the indices `digest` takes; `digest_eq_split` |
| `Th(ReadOnlySpan<byte>, int, Span<byte>)` | `Th-scalar`: `thContract`, writes the first 20 bytes of `keccakBytes` of the span's first `42 + payload` bytes to a span apart from it, nothing else, given `Keccak256`'s assumed contract | `thBytes_eq`: of `P ‖ address ‖ x`, the bytes are `th` |
| `Climb(Span<byte>, int, ulong, int, uint, uint, ReadOnlySpan<byte>, int, Span<byte>)` | `Climb-scalar`: `climbContract`, replaces a 20-byte node by `climbNode` of it through a call to `WriteAddress` and one to `Th` per level, writing nothing but the node and bytes 20 to 81 of the buffer, given `Keccak256`'s assumed contract | `climbNode_eq`: the node is `climb`'s through the tree of `th` at the address's layer, tree, type and key pair |
| `ForsPublicKey(Span<byte>, ulong, uint, ReadOnlySpan<int>, ReadOnlySpan<byte>, Span<byte>)` | `ForsPublicKey-scalar`: `forsContract`, writes `forsKey` to a 20-byte key through calls to `WriteAddress`, `Th` and `Climb` for each of the 17 trees and to `WriteAddress` and `Th` for their roots, writing nothing but the key and bytes 20 to 381 of the buffer, given `Keccak256`'s assumed contract | `forsKey_eq`: of indices below `2^A` and a 3,740-byte opening, the key is `forsPkFromSig`'s |
| `WotsPublicKey(Span<byte>, int, ulong, uint, ReadOnlySpan<byte>, ReadOnlySpan<byte>, Span<byte>)` | `WotsPublicKey-scalar`: `wotsContract`, returns whether the 40 digits of the message's hash sum to 375 and, if they do, writes `wotsKey` to a 20-byte key through `Keccak256` and `Digits` calls, calls to `WriteAddress` and `Th` for each step of the 40 chains and to `WriteAddress` and `Th` for their ends, writing nothing but the key and bytes 20 to 841 of the buffer, given `Keccak256`'s assumed contract | `wotsKey_eq`: of a 804-byte signature, `wotsPkFromSig` rejects exactly when the digits do not sum to 375, and otherwise returns the key |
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
search path, where a `Nethermind` directory would hide the proof modules.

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
- ethereum/lean-sphincs `b8baf1b`.
  This pins the vendored Lean specification independently of the managed test fixtures at `d06a1ad`.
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
mkdir -p artifacts
leancil gates gates.json --results artifacts/results.json
dotnet run --file check-gates.cs
)
```

A cold `leancil gates` first builds LeanCIL's certified library. [CI](../.github/workflows/verification.yml) records
the proved assembly SHA-256 in each `verified.json`. [check-gates.cs](check-gates.cs) checks the build, scalar
production results and proof records against [expected-gates.txt](expected-gates.txt). Each gate pins its name,
method, assumptions, printed statement, axioms and the SHA-256 of `statementIdentity.term` serialized as compact
UTF-8 JSON by System.Text.Json. A missing term fails the check.

LeanCIL expands definitions local to the proof module, including `verifyContract`. Its argument type `VerifyCall`
lives in the imported `Contracts` module so the term can be recorded. Imported definitions remain references.

The statements refer to project definitions in `Contracts.lean`, `Hashing.lean` and `Model.lean`.
The audit pins the SHA-256 of each UTF-8 file with CRLF normalized to LF and checks that every proof record
matches the checkout bytes or the same text with LF or CRLF throughout. Comments and formatting count as changes.
Review the source changes and the diff against `artifacts/gate-statements.txt` before updating the expected file.

CI packs both projects in an isolated output directory. [check-packages.cs](check-packages.cs) compares the
static method signatures, locals and IL of the scalar core, public API, vector verifier and Keccak with the copies in the
.NET 10 and .NET 11 packages. The verification records include assembly hashes and the comparison log.
This checks method bodies across builds. It does not extend the scalar proof to other runtimes or dispatch paths.

## Updating the pins

The PR author updates the pins when the build changes. The five importing gates pin **all of
`Nethermind.PQ.dll`**, so even a SHA-2 change can require a new export.

1. Run the pinned SDK setup and Release build above. In the same subshell, before `cd verification`, run

   ```bash
   (cd verification/interface && lake build &&
     leancil export-contracts exports.json --output ../contracts/Nethermind.PQ.leancil.contracts)
   ```

2. Review the export, including the assumed method and the scalar extraction's round-constant descriptor and
   192 bytes. Copy `implementationSha256` and `interfaceDigest` from the export to the `Nethermind.PQ` entries
   under `importSha256` and `importInterfaceSha256`, respectively, in all five rows of `gates.json`.
3. Run the remaining checks above and the managed tests in CI. Include the export and manifest together in the PR
   and explain any change to the interface or expected statements.

After [LeanCIL #810](https://github.com/NethermindEth/LeanCIL/pull/810) reaches `main`, change both Lake projects
to a full commit on `main` that contains the required features, regenerate both manifests and rebuild the CLI from
the same revision. Repeat the export and all checks before accepting the new pin.
