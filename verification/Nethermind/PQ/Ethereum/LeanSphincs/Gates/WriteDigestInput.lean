import Extracted
import Nethermind.PQ.Ethereum.LeanSphincs.Digest
open CIL.Safety
open CIL (W32 W64)
namespace LeanSphincsProof.WriteDigestInput

bind_method writeDigestInput writeDigestInputBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::WriteDigestInput(System.Span`1<System.Byte>,System.ReadOnlySpan`1<System.Byte>,System.ReadOnlySpan`1<System.Byte>,System.ReadOnlySpan`1<System.Byte>,System.ReadOnlySpan`1<System.Byte>)"
bind_callee context contextBody := call 0 from writeDigestInputBody [0]
prove_write_digest_input writeDigestInput_holds writeDigestInput writeDigestInputBody Extracted.method0 context_holds
  context Extracted.method1StaticFields

/-- For a writable span of at least 132 bytes and read-only spans of `r`, `P`, `root` (18 bytes each) and the message
    (36 bytes) apart from it, `WriteDigestInput` writes `digestInputBytes` to its first 132 bytes and nothing else. -/
theorem correctness (memory : Memory) (input r p root message : SpanView) (base rb pb ob mb : Reference)
    (rs ps os ms : List (BitVec 8)) (formed : memory.WellFormed)
    (world : StaticWorldValid (Extracted.method1StaticFields.map (·.2.descriptor)) memory)
    (valid : input.validate memory = .ok ()) (width : input.width = 1) (writable : input.writable = true)
    (address : input.reference = .address base) (fits : 132 ≤ input.length)
    (room : access memory base 132 1 true = .ok ())
    (rSource : Source memory r rb 18 rs base 132) (pSource : Source memory p pb 18 ps base 132)
    (oSource : Source memory root ob 18 os base 132) (mSource : Source memory message mb 36 ms base 132) :
    ∃ fuel final values, invoke Extracted.program fuel 0
        [.bufferSpan input, .bufferSpan r, .bufferSpan p, .bufferSpan root, .bufferSpan message] memory =
        .ok (final, values) ∧ values = [] ∧
      Contents final base 1 (digestInputBytes rs ps os ms) ∧ Confined [(base, 1 * 132)] memory final :=
  write_digest_input_runs memory input r p root message base rb pb ob mb rs ps os ms formed world valid width writable
    address fits room rSource pSource oSource mSource

#print axioms correctness
#print axioms context_holds

end LeanSphincsProof.WriteDigestInput
