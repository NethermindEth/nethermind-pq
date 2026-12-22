import Extracted
import Nethermind.PQ.Ethereum.LeanSphincs.Digest
open CIL.Safety
namespace LeanSphincsProof.SplitDigest

bind_method splitDigest splitDigestBody :=
  "System.UInt32 Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN20Core::SplitDigest(System.ReadOnlySpan`1<System.Byte>,System.Span`1<System.Int32>)"
prove_split_digest splitDigest_holds splitDigest splitDigestBody

/-- For a hash of at least 27 bytes and a 17-int span apart from it with write authority, `SplitDigest` writes
    `forsIndices bytes 17` to the span, returns `leafIndex bytes` and changes no other caller byte. -/
theorem correctness (initial : Memory) (hash indices : SpanView) (bytes : List (BitVec 8)) (base : Reference)
    (formed : initial.WellFormed) (valid : hash.validate initial = .ok ())
    (readOnly : hash.writable = false) (contents : SpanContents initial hash 1 bytes)
    (long : 27 ≤ bytes.length)
    (valid' : indices.validate initial = .ok ())
    (width' : indices.width = 4) (writable : indices.writable = true)
    (address : indices.reference = .address base) (fits : 17 ≤ indices.length)
    (room : Writable initial base 4 0 17) (apart : SpanApart hash (base, 4 * 17)) :
    ∃ fuel final, invoke Extracted.program fuel 0 [.bufferSpan hash, .bufferSpan indices] initial =
        .ok (final, [.scalar (.i32 (leafIndex bytes))]) ∧
      Contents final base 4 (forsIndices bytes 17) ∧ Confined [(base, 4 * 17)] initial final :=
  split_digest_runs initial hash indices bytes base formed valid readOnly contents long valid' width' writable address
    fits room apart

#print axioms correctness

end LeanSphincsProof.SplitDigest
