import ExtractedImports
import Nethermind.PQ.Ethereum.LeanSphincs.Hashing
open CIL.Safety
open CIL (W32 W64)
namespace LeanSphincsProof.Th

bind_method th thBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::Th(System.ReadOnlySpan`1<System.Byte>,System.Int32,System.Span`1<System.Byte>)"

-- `Th` meets `thContract`, given that its `Keccak256` import meets `keccak256Contract`.
prove_th correctness th thBody Extracted.method0

#print axioms correctness

end LeanSphincsProof.Th
