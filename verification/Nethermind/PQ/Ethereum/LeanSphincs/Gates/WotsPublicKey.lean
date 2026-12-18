import ExtractedImports
import Nethermind.PQ.Ethereum.LeanSphincs.Wots
open CIL.Safety
open CIL (W32 W64)
namespace LeanSphincsProof.WotsPublicKey

bind_method wots wotsBody :=
  "System.Boolean Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::WotsPublicKey(System.Span`1<System.Byte>,System.Int32,System.UInt64,System.UInt32,System.ReadOnlySpan`1<System.Byte>,System.ReadOnlySpan`1<System.Byte>,System.Span`1<System.Byte>)"
bind_callee th thBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::Th(System.ReadOnlySpan`1<System.Byte>,System.Int32,System.Span`1<System.Byte>)"
  from wotsBody [0]
bind_callee writeAddress writeAddressBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::WriteAddress(System.Span`1<System.Byte>,System.Int32,System.UInt64,System.Int32,System.UInt32,System.UInt32,System.UInt32)"
  from wotsBody [0]
bind_callee digitsMethod digitsBody :=
  "System.Int32 Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::Digits(System.ReadOnlySpan`1<System.Byte>,System.Span`1<System.Int32>)"
  from wotsBody
bind_callee writeBigEndian writeBigEndianBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::WriteBigEndian(System.Span`1<System.Byte>,System.UInt64,System.Int32)"
  from writeAddressBody [0]


prove_write_big_endian writeBigEndian_holds writeBigEndian writeBigEndianBody
prove_write_address writeAddress_holds writeAddress writeAddressBody writeBigEndian_holds Extracted.method3
prove_th th_holds th thBody Extracted.method1
prove_digits digits_holds digitsMethod digitsBody

prove_wots correctness wots wotsBody th writeAddress digitsMethod th_holds writeAddress_holds digits_holds 5

#print axioms correctness

end LeanSphincsProof.WotsPublicKey
