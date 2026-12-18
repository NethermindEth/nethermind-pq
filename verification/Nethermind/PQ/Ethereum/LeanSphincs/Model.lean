import Specs.LeanSphincs.Keccak
import Nethermind.PQ.Ethereum.LeanSphincs.Params

/-!
# `LeanSphincsN20Core`, as words

The scalar helpers of `Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN20Core`, written over the words they compute
with, in the wrapping arithmetic of `int`, `uint` and `ulong` and with the shift counts masked as the IL masks them.
Each gate proves that the compiled method computes the function of the same name here; `Refinement.lean` relates these
functions to the vendored specification.
-/

namespace LeanSphincsProof

/-- `Height(int)`: the height of a layer's trees, 20 at the top layer and 5 below it. -/
def height (layer : BitVec 32) : BitVec 32 := if layer = 2#32 then 20#32 else 5#32

/-- `LayerOffset(int)`: `N + ForsBytes + layer * (WotsBytes + LowHeight * N)`. -/
def layerOffset (layer : BitVec 32) : BitVec 32 := layer * 904#32 + 3760#32

/-- The index shifted to a layer's trees, `index >> (LowHeight * layer)`. -/
def layerIndex (index layer : BitVec 32) : BitVec 32 := index >>> ((5#32 * layer) &&& 31#32)

/-- `Position(uint, int, out ulong, out uint)`'s tree. -/
def positionTree (index layer : BitVec 32) : BitVec 64 :=
  (layerIndex index layer >>> (height layer &&& 31#32)).setWidth 64

/-- `Position(uint, int, out ulong, out uint)`'s leaf. -/
def positionLeaf (index layer : BitVec 32) : BitVec 32 :=
  layerIndex index layer &&& ((1#32 <<< (height layer &&& 31#32)) - 1#32)

/-- `WriteBigEndian(Span<byte>, ulong, int)`'s byte `i` of the `width`-byte encoding of `value`. -/
def bigEndianByte (value : BitVec 64) (width i : Nat) : BitVec 8 := (value >>> (8 * (width - 1 - i))).setWidth 8

/-- The first `count` bytes that `WriteBigEndian(Span<byte>, ulong, int)` writes. -/
def bigEndian (value : BitVec 64) (width count : Nat) : List (BitVec 8) :=
  (List.range count).map (bigEndianByte value width)

/-- `Digits(ReadOnlySpan<byte>, Span<int>)`'s digit `i`: four bits of the hash, most significant first. -/
def digit (hash : List (BitVec 8)) (i : Nat) : BitVec 32 :=
  BitVec.ofNat 32 ((hash.getD (i / 2) 0).toNat >>> (4 - 4 * (i % 2)) % 16)

/-- The first `count` digits that `Digits(ReadOnlySpan<byte>, Span<int>)` writes. -/
def digitList (hash : List (BitVec 8)) (count : Nat) : List (BitVec (8 * 4)) :=
  (List.range count).map (digit hash)

/-- `SplitDigest(ReadOnlySpan<byte>, Span<int>)`'s FORS index `t`: ten bits of the hash from bit `10 t`,
    read from the two bytes that hold them. -/
def forsIndex (hash : List (BitVec 8)) (t : Nat) : BitVec 32 :=
  BitVec.ofNat 32 ((((hash.getD (10 * t / 8) 0).toNat * 256 + (hash.getD (10 * t / 8 + 1) 0).toNat) >>>
    (6 - 10 * t % 8)) % 1024)

/-- The first `count` FORS indices that `SplitDigest(ReadOnlySpan<byte>, Span<int>)` writes. -/
def forsIndices (hash : List (BitVec 8)) (count : Nat) : List (BitVec (8 * 4)) :=
  (List.range count).map (forsIndex hash)

/-- The hypertree index that `SplitDigest(ReadOnlySpan<byte>, Span<int>)` returns. -/
def leafIndex (hash : List (BitVec 8)) : BitVec 32 :=
  BitVec.ofNat 32 (((hash.getD 22 0).toNat * 16777216 + (hash.getD 23 0).toNat * 65536 +
    (hash.getD 24 0).toNat * 256 + (hash.getD 25 0).toNat) % 2 ^ 25 * 32 + (hash.getD 26 0).toNat % 32)

/-- The 22 bytes `WriteAddress(Span<byte>, int, ulong, int, uint, uint, uint)` writes: the layer and type as one byte
    each, the tree as eight big-endian bytes, and the last three words as four each. -/
def addressBytes (layer : BitVec 32) (tree : BitVec 64) (type keyPair word2 word3 : BitVec 32) : List (BitVec (8 * 1)) :=
  [layer.setWidth 8] ++ bigEndian tree 8 8 ++ [type.setWidth 8] ++ bigEndian (keyPair.setWidth 64) 4 4 ++
    bigEndian (word2.setWidth 64) 4 4 ++ bigEndian (word3.setWidth 64) 4 4

/-- `Context`: the 18-byte domain string of the parameter set, UTF-8. -/
def contextBytes : List (BitVec 8) :=
  "leanSPHINCS:160-v1".toUTF8.toList.map (BitVec.ofNat 8 ·.toNat)

/-- `WriteDigestInput`: `r ‖ P ‖ root ‖ 0x00 ‖ 0x12 ‖ Context ‖ message`, the 120 bytes the digest hashes. -/
def digestInputBytes (rs ps os ms : List (BitVec 8)) : List (BitVec 8) :=
  rs ++ ps ++ os ++ [0#8, 18#8] ++ contextBytes ++ ms

/-- The 32 bytes of the Keccak-256 digest of `bytes`, as the specification computes it. -/
def keccakBytes (bytes : List (BitVec 8)) : List (BitVec 8) :=
  (leanSphincs.Keccak.digestBytes (leanSphincs.Keccak.keccak256 (bytes.map (·.toNat.toUInt8)))).map
    (BitVec.ofNat 8 ·.toNat)

/-- A Keccak-256 digest is 32 bytes. -/
theorem keccak_length (bytes : List (BitVec 8)) : (keccakBytes bytes).length = 32 := by
  simp [keccakBytes, leanSphincs.Keccak.digestBytes, leanSphincs.Keccak.wordBytes,
    List.length_flatMap]
  generalize leanSphincs.Keccak.keccak256 _ = d
  rcases d with ⟨⟨l⟩, h⟩
  simp only [List.size_toArray] at h
  match l, h with
  | [_, _, _, _], _ => rfl

/-- The node `Climb` computes at height `z + 1` from `node` at height `z`: `Th` of the address of height `z + 1`
    and the two children, `node` on the left when bit `z` of `position` is clear. -/
def climbStep (P : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (type keyPair position : BitVec 32)
    (path : List (BitVec 8)) (z : Nat) (node : List (BitVec 8)) : List (BitVec 8) :=
  let sibling := (path.drop (20 * z)).take 20
  let children := if (position >>> z) &&& 1#32 = 0#32 then node ++ sibling else sibling ++ node
  (keccakBytes
    (P ++ addressBytes layer tree type keyPair (BitVec.ofNat 32 (z + 1)) (position >>> (z + 1)) ++ children)).take 20

/-- The node `Climb` holds after `height` steps from `node`. -/
def climbNode (P : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (type keyPair position : BitVec 32)
    (path : List (BitVec 8)) : Nat → List (BitVec 8) → List (BitVec 8)
  | 0, node => node
  | z + 1, node => climbStep P layer tree type keyPair position path z (climbNode P layer tree type keyPair position path z node)

/-- The leaf position `ForsPublicKey` gives tree `c` opening its secret `index`: `(c << 10) + index`. -/
def forsPosition (c : Nat) (index : BitVec 32) : BitVec 32 := (BitVec.ofNat 32 c <<< 10) + index

/-- The root `ForsPublicKey` computes for tree `c` from its `forsPartLen`-byte part of the opening: `Th` of the secret at the
    leaf, then `Climb` through the ten siblings that follow it. -/
def forsRoot (P : List (BitVec 8)) (tree : BitVec 64) (leaf : BitVec 32) (c : Nat) (index : BitVec 32)
    (part : List (BitVec 8)) : List (BitVec 8) :=
  climbNode P 0#32 tree 3#32 leaf (forsPosition c index) (part.drop 20) 10
    ((keccakBytes (P ++ addressBytes 0#32 tree 3#32 leaf 0#32 (forsPosition c index) ++ part.take 20)).take 20)

/-- The roots of the first `count` FORS trees, 20 bytes each, in order. -/
def forsRoots (P : List (BitVec 8)) (tree : BitVec 64) (leaf : BitVec 32) (indices : List (BitVec 32))
    (opening : List (BitVec 8)) (count : Nat) : List (BitVec 8) :=
  ((List.range count).map fun c => forsRoot P tree leaf c (indices.getD c 0) ((opening.drop (forsPartLen * c)).take forsPartLen)).flatten

theorem forsRoots_succ (P : List (BitVec 8)) (tree : BitVec 64) (leaf : BitVec 32) (indices : List (BitVec 32))
    (opening : List (BitVec 8)) (count : Nat) :
    forsRoots P tree leaf indices opening (count + 1) = forsRoots P tree leaf indices opening count ++
      forsRoot P tree leaf count (indices.getD count 0) ((opening.drop (forsPartLen * count)).take forsPartLen) := by
  simp [forsRoots, List.range_succ]

/-- The FORS key `ForsPublicKey` writes: `Th` of the 17 roots. -/
def forsKey (P : List (BitVec 8)) (tree : BitVec 64) (leaf : BitVec 32) (indices : List (BitVec 32))
    (opening : List (BitVec 8)) : List (BitVec 8) :=
  (keccakBytes (P ++ addressBytes 0#32 tree 4#32 leaf 0#32 0#32 ++ forsRoots P tree leaf indices opening 17)).take 20

/-- The 32-byte hash `WotsPublicKey` takes its digits from: Keccak-256 of `P`, the encoding address, the message and
    the counter. -/
def wotsHash (P : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (leaf : BitVec 32)
    (M counter : List (BitVec 8)) : List (BitVec 8) :=
  keccakBytes (P ++ addressBytes layer tree 7#32 leaf 0#32 0#32 ++ M ++ counter)

/-- One step of WOTS chain `i`, at position `j`: `Th` of the value at the chain address. -/
def chainStep (P : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (leaf i j : BitVec 32)
    (value : List (BitVec 8)) : List (BitVec 8) :=
  (keccakBytes (P ++ addressBytes layer tree 0#32 leaf i j ++ value)).take 20

/-- The end of WOTS chain `i` from `value` at position `start`: the steps at positions `start` to 14. -/
def chainEnd (P : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (leaf i : BitVec 32) (start : Nat)
    (value : List (BitVec 8)) : List (BitVec 8) :=
  (List.range' start (15 - start)).foldl (fun value j => chainStep P layer tree leaf i (BitVec.ofNat 32 j) value) value

/-- The ends of the first `count` WOTS chains, 20 bytes each, from the signature's values after its 4-byte counter
    and the digits. -/
def wotsEnds (P : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (leaf : BitVec 32)
    (digits : List (BitVec 32)) (signature : List (BitVec 8)) (count : Nat) : List (BitVec 8) :=
  ((List.range count).map fun i => chainEnd P layer tree leaf (BitVec.ofNat 32 i) (digits.getD i 0).toNat
    ((signature.drop (4 + 20 * i)).take 20)).flatten

/-- The one-time key `WotsPublicKey` writes: `Th` of the 40 chain ends at the WOTS key address. -/
def wotsKey (P : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (leaf : BitVec 32)
    (digits : List (BitVec 32)) (signature : List (BitVec 8)) : List (BitVec 8) :=
  (keccakBytes (P ++ addressBytes layer tree 1#32 leaf 0#32 0#32 ++ wotsEnds P layer tree leaf digits signature 40)).take 20

/-- The node after layer `layer` of the hypertree from `node`: the WOTS key the layer's part of the signature signs
    `node` to, climbed through the path that follows it, or `none` when the part's digits do not sum to 375. -/
def verifyLayer (P : List (BitVec 8)) (index layer : BitVec 32) (signature node : List (BitVec 8)) :
    Option (List (BitVec 8)) :=
  let tree := positionTree index layer
  let leaf := positionLeaf index layer
  let part := (signature.drop (layerOffset layer).toNat).take (layerSigLen + 20 * (height layer).toNat)
  let digits := digitList (wotsHash P layer tree leaf node (part.take 4)) 40
  if digits.sum = 375#32 then
    some (climbNode P layer tree 2#32 0#32 leaf (part.drop layerSigLen) (height layer).toNat
      (wotsKey P layer tree leaf digits (part.take layerSigLen)))
  else none

/-- The node after the first `count` layers of the hypertree from `node`, or `none` when a layer rejects. -/
def verifyLayers (P : List (BitVec 8)) (index : BitVec 32) (signature : List (BitVec 8)) :
    Nat → List (BitVec 8) → Option (List (BitVec 8))
  | 0, node => some node
  | count + 1, node => (verifyLayers P index signature count node).bind
      (verifyLayer P index (BitVec.ofNat 32 count) signature)

/-- What `Verify` returns: whether a `pkLen`-byte public key, an `msgLen`-byte message and a `sigLen`-byte signature climb from the
    FORS key of the digest through the three layers to the key's root. -/
def verifyBytes (publicKey message signature : List (BitVec 8)) : Bool :=
  if publicKey.length ≠ pkLen ∨ message.length ≠ msgLen ∨ signature.length ≠ sigLen then false else
    let P := publicKey.take 20
    let root := publicKey.drop 20
    let hash := keccakBytes (digestInputBytes (signature.take 20) P root message)
    let index := leafIndex hash
    let key := forsKey P (positionTree index 0#32) (positionLeaf index 0#32) (forsIndices hash 17)
      ((signature.drop 20).take forsOpeningLen)
    match verifyLayers P index signature 3 key with
    | some node => node == root
    | none => false

theorem verifyLayers_add_none (P : List (BitVec 8)) (index : BitVec 32) (signature node : List (BitVec 8)) (n : Nat)
    (rejected : verifyLayers P index signature n node = none) :
    ∀ k, verifyLayers P index signature (n + k) node = none
  | 0 => rejected
  | k + 1 => by simp [verifyLayers, ← Nat.add_assoc, verifyLayers_add_none P index signature node n rejected k]

theorem verifyLayers_succ_none (P : List (BitVec 8)) (index : BitVec 32) (signature node : List (BitVec 8)) (n : Nat)
    (before : List (BitVec 8)) (reached : verifyLayers P index signature n node = some before)
    (layer : verifyLayer P index (BitVec.ofNat 32 n) signature before = none) :
    verifyLayers P index signature (n + 1) node = none := by
  simp [verifyLayers, reached, layer]

theorem verifyLayers_succ (P : List (BitVec 8)) (index : BitVec 32) (signature node : List (BitVec 8)) (n : Nat)
    (before after : List (BitVec 8)) (reached : verifyLayers P index signature n node = some before)
    (layer : verifyLayer P index (BitVec.ofNat 32 n) signature before = some after) :
    verifyLayers P index signature (n + 1) node = some after := by
  simp [verifyLayers, reached, layer]

/-- With the lengths `verifyBytes` checks, it compares the node the layers reach with the root, and rejects when a
    layer rejects. -/
theorem verifyBytes_of_lengths (publicKey message signature : List (BitVec 8)) (pkLong : publicKey.length = pkLen)
    (mLong : message.length = msgLen) (sigLong : signature.length = sigLen) :
    verifyBytes publicKey message signature =
      match verifyLayers (publicKey.take 20) (leafIndex (keccakBytes (digestInputBytes (signature.take 20)
          (publicKey.take 20) (publicKey.drop 20) message))) signature 3
          (forsKey (publicKey.take 20)
            (positionTree (leafIndex (keccakBytes (digestInputBytes (signature.take 20) (publicKey.take 20)
              (publicKey.drop 20) message))) 0#32)
            (positionLeaf (leafIndex (keccakBytes (digestInputBytes (signature.take 20) (publicKey.take 20)
              (publicKey.drop 20) message))) 0#32)
            (forsIndices (keccakBytes (digestInputBytes (signature.take 20) (publicKey.take 20) (publicKey.drop 20)
              message)) 17) ((signature.drop 20).take forsOpeningLen)) with
      | some node => node == publicKey.drop 20
      | none => false := by
  simp [verifyBytes, pkLong, mLong, sigLong]

end LeanSphincsProof
