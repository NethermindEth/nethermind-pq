import ExtractedImports
import Nethermind.PQ.Ethereum.LeanSphincs.Fors
open CIL.Safety
open CIL (W32 W64)
namespace LeanSphincsProof.ForsPublicKey

bind_method fors forsBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::ForsPublicKey(System.Span`1<System.Byte>,System.UInt64,System.UInt32,System.ReadOnlySpan`1<System.Int32>,System.ReadOnlySpan`1<System.Byte>,System.Span`1<System.Byte>)"
bind_callee th thBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::Th(System.ReadOnlySpan`1<System.Byte>,System.Int32,System.Span`1<System.Byte>)"
  from forsBody [0]
bind_callee writeAddress writeAddressBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::WriteAddress(System.Span`1<System.Byte>,System.Int32,System.UInt64,System.Int32,System.UInt32,System.UInt32,System.UInt32)"
  from forsBody [0]
bind_callee climb climbBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::Climb(System.Span`1<System.Byte>,System.Int32,System.UInt64,System.Int32,System.UInt32,System.UInt32,System.ReadOnlySpan`1<System.Byte>,System.Int32,System.Span`1<System.Byte>)"
  from forsBody
bind_callee writeBigEndian writeBigEndianBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::WriteBigEndian(System.Span`1<System.Byte>,System.UInt64,System.Int32)"
  from writeAddressBody [0]
prove_write_big_endian writeBigEndian_holds writeBigEndian writeBigEndianBody
prove_write_address writeAddress_holds writeAddress writeAddressBody writeBigEndian_holds Extracted.method3
prove_th th_holds th thBody Extracted.method2
prove_climb climb_holds climb climbBody th writeAddress th_holds writeAddress_holds
prove_fors correctness fors forsBody th writeAddress climb th_holds writeAddress_holds climb_holds

#print axioms correctness

end LeanSphincsProof.ForsPublicKey
