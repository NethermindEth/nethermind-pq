import Extracted
import Nethermind.PQ.Ethereum.LeanSphincs.Contracts
open CIL.Safety
namespace LeanSphincsProof.WriteBigEndian

bind_method writeBigEndian writeBigEndianBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::WriteBigEndian(System.Span`1<System.Byte>,System.UInt64,System.Int32)"

-- `WriteBigEndian` meets `writeBigEndianContract`.
prove_write_big_endian correctness writeBigEndian writeBigEndianBody

#print axioms correctness

end LeanSphincsProof.WriteBigEndian
