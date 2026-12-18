import Extracted
import Nethermind.PQ.Ethereum.LeanSphincs.Contracts
open CIL.Safety
namespace LeanSphincsProof.WriteAddress

bind_method writeAddress writeAddressBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::WriteAddress(System.Span`1<System.Byte>,System.Int32,System.UInt64,System.Int32,System.UInt32,System.UInt32,System.UInt32)"
bind_callee writeBigEndian writeBigEndianBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::WriteBigEndian(System.Span`1<System.Byte>,System.UInt64,System.Int32)"
  from writeAddressBody [0]

prove_write_big_endian writeBigEndian_holds writeBigEndian writeBigEndianBody

-- `WriteAddress` meets `writeAddressContract`, composing its four calls through `writeBigEndianContract`.
prove_write_address correctness writeAddress writeAddressBody writeBigEndian_holds Extracted.method0

#print axioms correctness

end LeanSphincsProof.WriteAddress
