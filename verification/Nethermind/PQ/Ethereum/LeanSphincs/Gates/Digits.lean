import Extracted
import Nethermind.PQ.Ethereum.LeanSphincs.Contracts
open CIL.Safety
namespace LeanSphincsProof.Digits

bind_method digitsMethod digitsBody :=
  "System.Int32 Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::Digits(System.ReadOnlySpan`1<System.Byte>,System.Span`1<System.Int32>)"
prove_digits correctness digitsMethod digitsBody

#print axioms correctness

end LeanSphincsProof.Digits
