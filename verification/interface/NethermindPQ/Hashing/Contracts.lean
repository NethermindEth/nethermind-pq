import CIL.Safety.MethodContract
import NethermindPQ.Hashing.Keccak

/-!
# The contract of `Keccak.Keccak256`

`Nethermind.PQ.Hashing.Keccak.Keccak256` is not proved here. Its contract is exported as an assumption, that it
computes `Keccak.keccak256`, and the gates of its callers import it.
-/

open CIL.Safety

namespace Nethermind.PQ.Hashing

/-- The 32 bytes of the Keccak-256 digest of `bytes`. -/
def keccak256Bytes (bytes : List (BitVec 8)) : List (BitVec 8) :=
  (Keccak.digestBytes (Keccak.keccak256 (bytes.map (·.toNat.toUInt8)))).map (BitVec.ofNat 8 ·.toNat)

/-- The spans `Keccak256` is called with: `input` holds `bytes` at `source`; `output` is at `target`. -/
structure Keccak256Call where
  input : SpanView
  output : SpanView
  source : Reference
  target : Reference
  bytes : List (BitVec 8)

/-- `Keccak256(input, output)`: for a read-only byte span holding `bytes` and a writable byte span of at least 32
    bytes, writes `keccak256Bytes bytes` to the first 32 bytes of `output` and no other caller memory.

    The stack quota admits the 200-byte `stackalloc` of the 25-lane state that `Hash` and `PermuteScalarMemory` each
    make in their own activation. -/
def keccak256Contract : MethodContract Keccak256Call Unit where
  args call := [.bufferSpan call.input, .bufferSpan call.output]
  results _ := []
  pre call memory := memory.WellFormed ∧
    call.input.validate memory = .ok () ∧ call.input.width = 1 ∧ call.input.writable = false ∧
    call.input.reference = .address call.source ∧ call.input.length = call.bytes.length ∧
    read memory call.source call.bytes.length 1 = .ok call.bytes ∧
    call.output.validate memory = .ok () ∧ call.output.width = 1 ∧ call.output.writable = true ∧
    call.output.reference = .address call.target ∧ 32 ≤ call.output.length ∧
    access memory call.target 32 1 true = .ok () ∧
    stackReservation 200 ≤ memory.stackLimit ∧ memory.stackLimit ≤ maxDynamicStack
  footprint call := [(call.target, 32)]
  post call _ final _ := read final call.target 32 1 = .ok (keccak256Bytes call.bytes)

end Nethermind.PQ.Hashing
