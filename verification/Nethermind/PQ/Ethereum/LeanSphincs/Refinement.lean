import Specs.LeanSphincs.Spec
import Nethermind.PQ.Ethereum.LeanSphincs.Model

/-!
# The words of `LeanSphincsN20Core` are the specification's numbers

For each of the three layers, the functions of `Model.lean` agree with `formal/Scheme/Spec.lean` of
ethereum/lean-sphincs: the heights are `LAYERS`, the layer offsets are where `verify` takes each layer's part of the
signature, `Position` is `position`, `WriteBigEndian` writes `be`, and
`Digits` writes the digits `digits` takes from the hash, `SplitDigest` splits a hash as `digest`
does, `Climb` climbs to the node `climb` does, `ForsPublicKey` writes the key `forsPkFromSig` does, and
`WotsPublicKey` writes the key `wotsPkFromSig` returns.
-/

namespace LeanSphincsProof

open leanSphincs.Spec

/-- `Height` is the height `LAYERS` gives each layer. -/
theorem height_eq (layer : Fin 3) : (height layer.val).toNat = LAYERS.getD layer 0 := by
  revert layer; decide

/-- `LayerOffset` is the offset of a layer's part in a signature: the randomizer, the FORS signature, then the parts
of the layers below, each `4 + V * N` bytes of WOTS+C signature and a path of `5 * N`. -/
theorem layerOffset_eq (layer : Fin 3) :
    (layerOffset layer.val).toNat = N + K * (A + 1) * N + layer * (4 + V * N + 5 * N) := by
  revert layer; decide

/-- `Position` is `position`: the tree and the leaf of a 32-bit index at each layer. -/
theorem position_eq (index : BitVec 32) (layer : Fin 3) :
    ((positionTree index layer.val).toNat, (positionLeaf index layer.val).toNat) =
      position index.toNat layer := by
  have small := index.isLt
  have low (x n : Nat) : x &&& (2 ^ n - 1) = x % 2 ^ n := Nat.and_two_pow_sub_one_eq_mod x n
  rcases layer with ⟨_ | _ | _ | _, bound⟩
  all_goals first
    | omega
    | simp only [positionTree, positionLeaf, layerIndex, height, position, LAYERS]
      simp
      simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      refine ⟨?_, ?_⟩
      · rw [Nat.mod_eq_of_lt (show index.toNat < 18446744073709551616 by omega)]
      · first | exact low _ 5 | exact low _ 20 | simp

#print axioms height_eq
#print axioms layerOffset_eq
#print axioms position_eq

/-- The bytes `WriteBigEndian` writes are `be`. -/
theorem bigEndian_eq (value : BitVec 64) (width : Nat) :
    (bigEndian value width width).map (·.toNat.toUInt8) = be width value.toNat := by
  unfold bigEndian be
  rw [List.range_eq_range', List.reverse_range', List.map_map, List.map_map, ← List.range_eq_range']
  refine List.map_congr_left fun i mem => ?_
  simp only [List.mem_range] at mem
  simp only [Function.comp, bigEndianByte, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  rw [show 0 + width - 1 - i = width - 1 - i by omega, Nat.pow_mul]
  apply UInt8.toNat_inj.mp
  simp

#print axioms bigEndian_eq

private theorem foldl_digits (bs : Bytes) (a : Nat) :
    bs.foldl (fun n byte ↦ 256 * n + byte.toNat) a = a * 256 ^ bs.length + toNat bs := by
  induction bs generalizing a with
  | nil => simp [toNat]
  | cons b bs ih =>
    simp only [List.foldl_cons, toNat, List.length_cons] at ih ⊢
    rw [ih, ih (0 * 256 + b.toNat), Nat.pow_succ]
    simp only [Nat.zero_mul, Nat.zero_add]
    rw [Nat.add_mul, Nat.mul_comm 256 a, Nat.mul_assoc, Nat.mul_comm 256 (256 ^ bs.length), Nat.add_assoc]

private theorem toNat_cons (b : UInt8) (bs : Bytes) : toNat (b :: bs) = b.toNat * 256 ^ bs.length + toNat bs := by
  have := foldl_digits bs b.toNat
  simp only [toNat, List.foldl_cons, Nat.mul_zero, Nat.zero_add] at this ⊢
  exact this

private theorem toNat_lt (bs : Bytes) : toNat bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [toNat]
  | cons b bs ih =>
    rw [toNat_cons, List.length_cons, Nat.pow_succ]
    have small : b.toNat < 256 := b.toNat_lt
    have := Nat.mul_le_mul_right (256 ^ bs.length) (show b.toNat + 1 ≤ 256 by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    rw [Nat.mul_comm (256 ^ bs.length) 256]
    omega

/-- Byte `j` of a big-endian string is its number's base-256 digit at `length - 1 - j`. -/
private theorem toNat_byte (bs : Bytes) (j : Nat) (inside : j < bs.length) :
    toNat bs / 256 ^ (bs.length - 1 - j) % 256 = (bs[j]'inside).toNat := by
  induction bs generalizing j with
  | nil => simp at inside
  | cons b bs ih =>
    rw [toNat_cons]
    have small : b.toNat < 256 := b.toNat_lt
    have rest := toNat_lt bs
    cases j with
    | zero =>
      simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, List.getElem_cons_zero]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt rest, Nat.zero_add, Nat.mod_eq_of_lt small]
    | succ j =>
      simp only [List.length_cons, List.getElem_cons_succ] at inside ⊢
      have lower : j < bs.length := by omega
      rw [show bs.length + 1 - 1 - (j + 1) = bs.length - 1 - j by omega]
      have split : 256 ^ bs.length = 256 ^ (bs.length - 1 - j) * 256 ^ (j + 1) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [split, ← Nat.mul_assoc, Nat.mul_right_comm, Nat.add_comm,
        Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide) : 0 < 256 ^ (bs.length - 1 - j)),
        Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
      exact ih j lower

/-- The digits `Digits` writes from a 32-byte hash are those `digits` takes from its number. -/
theorem digit_eq (bytes : List (BitVec 8)) (long : bytes.length = 32) (i : Nat) (inside : i < 64) :
    (digit bytes i).toNat = toNat (bytes.map (·.toNat.toUInt8)) / 2 ^ (256 - 4 * (i + 1)) % 16 := by
  have lower : i / 2 < (bytes.map (·.toNat.toUInt8)).length := by simp; omega
  have byte := toNat_byte _ (i / 2) lower
  simp only [List.length_map, long, List.getElem_map] at byte
  have exact : ((bytes[i / 2]'(by omega)).toNat.toUInt8).toNat = (bytes[i / 2]'(by omega)).toNat := by
    have := (bytes[i / 2]'(by omega)).isLt
    simp
  rw [exact] at byte
  have fetched : bytes.getD (i / 2) 0 = bytes[i / 2]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i / 2 < bytes.length by omega)]
  have small := (bytes[i / 2]'(by omega)).isLt
  simp only [digit, fetched, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))]
  have shift : 256 - 4 * (i + 1) = 8 * (32 - 1 - i / 2) + 4 * (1 - i % 2) := by omega
  rw [shift, Nat.pow_add, Nat.pow_mul, show (2 : Nat) ^ 8 = 256 by rfl, ← Nat.div_div_eq_div_mul, ← byte]
  rcases Nat.mod_two_eq_zero_or_one i with even | odd
  · rw [even]
    simp only [Nat.mul_zero, Nat.sub_zero, Nat.mul_one, show (2 : Nat) ^ 4 = 16 by rfl]
    rw [← Nat.mod_mul_right_div_self]
    simp
    exact Nat.mod_mul_right_div_self _ 16 16
  · rw [odd]
    simp only [Nat.sub_self, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    exact Nat.mod_mod_of_dvd _ (by decide)

#print axioms digit_eq

/-- The byte the IL reads back from the hash, as the specification's byte. -/
private theorem byte_toUInt8 (byte : BitVec 8) : byte.toNat.toUInt8.toNat = byte.toNat := by
  have := byte.isLt
  simp

/-- The FORS indices `SplitDigest` writes from a 32-byte hash are those `digest` takes from its first 22 bytes. -/
theorem forsIndex_eq (bytes : List (BitVec 8)) (long : bytes.length = 32) (c : Nat) (inside : c < 17) :
    (forsIndex bytes c).toNat =
      toNat ((bytes.map (fun byte : BitVec 8 => byte.toNat.toUInt8)).take 22) / 2 ^ (176 - A * (c + 1)) % 2 ^ A := by
  let prefix22 := (bytes.map (fun byte : BitVec 8 => byte.toNat.toUInt8)).take 22
  have length : prefix22.length = 22 := by simp [prefix22, long]
  have first := toNat_byte prefix22 (10 * c / 8) (by omega)
  have second := toNat_byte prefix22 (10 * c / 8 + 1) (by omega)
  simp only [length, prefix22, List.getElem_take, List.getElem_map, byte_toUInt8] at first second
  have get (i : Nat) (h : i < bytes.length) : bytes.getD i 0 = bytes[i] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  have hi := (bytes[10 * c / 8]'(by omega)).isLt
  have lo := (bytes[10 * c / 8 + 1]'(by omega)).isLt
  simp only [forsIndex, get _ (show 10 * c / 8 < bytes.length by omega),
    get _ (show 10 * c / 8 + 1 < bytes.length by omega), BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))]
  -- The ten bits sit `6 - 10 c % 8` bits above the two bytes' low end.
  have r := Nat.mod_lt (10 * c) (show 0 < 8 by decide)
  have even : 10 * c % 8 ≤ 6 := by omega
  have shift : 176 - A * (c + 1) = 8 * (22 - 1 - (10 * c / 8 + 1)) + (6 - 10 * c % 8) := by
    simp only [A]; omega
  rw [shift, Nat.pow_add, Nat.pow_mul, show (2 : Nat) ^ 8 = 256 from rfl, ← Nat.div_div_eq_div_mul]
  generalize window : toNat prefix22 / 256 ^ (22 - 1 - (10 * c / 8 + 1)) = w at second
  have upper : w / 256 % 256 = (bytes[10 * c / 8]'(by omega)).toNat := by
    rw [← first, ← window, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    congr 3; omega
  have pair : w % 65536 = (bytes[10 * c / 8]'(by omega)).toNat * 256 +
      (bytes[10 * c / 8 + 1]'(by omega)).toNat := by
    rw [← upper, ← second]; omega
  have wide : 2 ^ (6 - 10 * c % 8) * 1024 ∣ 65536 := by
    rw [show (1024 : Nat) = 2 ^ 10 from rfl, ← Nat.pow_add, show (65536 : Nat) = 2 ^ 16 from rfl]
    exact Nat.pow_dvd_pow 2 (by omega)
  simp only [A]
  rw [← pair, show (2 : Nat) ^ 10 = 1024 from rfl, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ wide]
  exact Nat.mod_mul_right_div_self _ _ _

/-- The hypertree index `SplitDigest` returns from a 32-byte hash is the index `digest` takes from bytes 22 to 26. -/
theorem leafIndex_eq (bytes : List (BitVec 8)) (long : bytes.length = 32) :
    (leafIndex bytes).toNat = toNat (((bytes.map (fun byte : BitVec 8 => byte.toNat.toUInt8)).drop 22).take 4) % 2 ^ 25 * 2 ^ 5 +
      ((bytes.map (fun byte : BitVec 8 => byte.toNat.toUInt8)).getD 26 0).toNat % 2 ^ 5 := by
  have get (i : Nat) (h : i < bytes.length) : bytes.getD i 0 = bytes[i] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  have four : ((bytes.map (fun byte : BitVec 8 => byte.toNat.toUInt8)).drop 22).take 4 =
      [bytes[22].toNat.toUInt8, bytes[23].toNat.toUInt8, bytes[24].toNat.toUInt8, bytes[25].toNat.toUInt8] := by
    apply List.ext_getElem
    · simp [long]
    · intro i h₁ h₂
      simp only [List.length_take, List.length_drop, List.length_map, long] at h₁
      match i, h₁ with
      | 0, _ | 1, _ | 2, _ | 3, _ => simp
  have b22 := bytes[22].isLt; have b23 := bytes[23].isLt; have b24 := bytes[24].isLt
  have b25 := bytes[25].isLt; have b26 := bytes[26].isLt
  rw [four, toNat_cons, toNat_cons, toNat_cons, toNat_cons]
  simp only [leafIndex, get 22 (by omega), get 23 (by omega), get 24 (by omega), get 25 (by omega), get 26 (by omega),
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (show 26 < bytes.length by omega),
    Option.map_some, Option.getD_some, byte_toUInt8, BitVec.toNat_ofNat, toNat, List.foldl_nil,
    List.length_cons, List.length_nil]
  rw [Nat.mod_eq_of_lt (by omega)]
  simp
  omega

/-- The 22 bytes `WriteAddress` writes are `adrs` of its arguments. -/
theorem addressBytes_eq (layer : BitVec 32) (tree : BitVec 64) (type keyPair word2 word3 : BitVec 32) :
    (addressBytes layer tree type keyPair word2 word3).map (·.toNat.toUInt8) =
      adrs layer.toNat tree.toNat type.toNat keyPair.toNat word2.toNat word3.toNat := by
  have byte (x : BitVec 32) : (x.setWidth 8).toNat.toUInt8 = (x.toNat / 256 ^ 0).toUInt8 := by
    apply UInt8.toNat.inj
    simp [BitVec.toNat_setWidth]
  have word (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide : 2 ^ 32 < 2 ^ 64))]
  have one (x : BitVec 32) : [(x.setWidth 8).toNat.toUInt8] = be 1 x.toNat := by
    rw [byte]; rfl
  simp only [addressBytes, adrs, List.map_append, List.map_cons, List.map_nil, one]
  erw [bigEndian_eq, bigEndian_eq, bigEndian_eq, bigEndian_eq]
  simp only [word]

/-- The bytes `WriteDigestInput` writes are the input `digest` hashes. -/
theorem digestInputBytes_eq (rs ps os ms : List (BitVec 8)) :
    (digestInputBytes rs ps os ms).map (·.toNat.toUInt8) =
      rs.map (·.toNat.toUInt8) ++ ps.map (·.toNat.toUInt8) ++ os.map (·.toNat.toUInt8) ++ FRAME ++
        ms.map (·.toNat.toUInt8) := by
  have context : contextBytes.map (·.toNat.toUInt8) = CONTEXT := by decide +kernel
  simp only [digestInputBytes, List.map_append, context, FRAME, List.append_assoc]
  rfl

/-- The 20 bytes `Th` writes for the bytes `P ‖ address ‖ x` are `th P address x`. -/
theorem thBytes_eq (bytes : List (BitVec 8)) (P address x : Bytes)
    (input : bytes.map (·.toNat.toUInt8) = P ++ address ++ x) :
    ((keccakBytes bytes).take 20).map (·.toNat.toUInt8) = th P address x := by
  have byte (b : UInt8) : (BitVec.ofNat 8 b.toNat).toNat.toUInt8 = b := by
    apply UInt8.toNat.inj
    simp [Nat.mod_eq_of_lt b.toNat_lt]
  simp only [keccakBytes, List.map_take, List.map_map, Function.comp_def, byte,
    List.map_id', input, th, keccak256, N]
  rfl

/-- The digits `Digits` writes for the hash `bytes` of a WOTS chain input are `digits` of that input.
    Corollary of `digit_eq` contributed by flcl42 in review. -/
theorem digitList_eq_digits (P M counter : Bytes) (layer tree leaf : Nat)
    (bytes : List (BitVec 8)) (long : bytes.length = 32)
    (hashed : keccak256 (P ++ adrs layer tree ENCODING leaf ++ M ++ counter) =
      bytes.map (·.toNat.toUInt8)) :
    (digitList bytes V).map (·.toNat) = digits P layer tree leaf M counter := by
  change _ = (List.range V).map (fun i =>
    toNat (keccak256 (P ++ adrs layer tree ENCODING leaf ++ M ++ counter)) /
      2 ^ (256 - 4 * (i + 1)) % 16)
  rw [hashed, digitList, List.map_map]
  apply List.map_congr_left
  intro i inside
  have bound : i < 64 := by simp only [List.mem_range, V] at inside; omega
  exact digit_eq bytes long i bound

/-- The leaf index and FORS indices `SplitDigest` takes from the hash `bytes` of the input `WriteDigestInput` writes
    are the pair `digest` returns. Corollary of `leafIndex_eq`, `forsIndex_eq` and `digestInputBytes_eq` contributed
    by flcl42 in review. -/
theorem digest_eq_split (rs ps os ms bytes : List (BitVec 8)) (long : bytes.length = 32)
    (hashed : keccak256 ((digestInputBytes rs ps os ms).map (·.toNat.toUInt8)) =
      bytes.map (·.toNat.toUInt8)) :
    ((leafIndex bytes).toNat, (forsIndices bytes K).map (·.toNat)) =
      digest (rs.map (·.toNat.toUInt8)) (ps.map (·.toNat.toUInt8))
        (os.map (·.toNat.toUInt8)) (ms.map (·.toNat.toUInt8)) := by
  rw [digestInputBytes_eq] at hashed
  unfold digest
  change _ = (let d := keccak256 (rs.map (·.toNat.toUInt8) ++ ps.map (·.toNat.toUInt8) ++
    os.map (·.toNat.toUInt8) ++ FRAME ++ ms.map (·.toNat.toUInt8));
    (toNat ((d.drop 22).take 4) % 2 ^ 25 * 2 ^ 5 + (d.getD 26 0).toNat % 2 ^ 5,
      (List.range K).map (fun c => toNat (d.take 22) / 2 ^ (176 - A * (c + 1)) % 2 ^ A)))
  rw [hashed]
  apply Prod.ext
  · exact leafIndex_eq bytes long
  · dsimp only
    rw [forsIndices, List.map_map]
    apply List.map_congr_left
    intro c inside
    exact forsIndex_eq bytes long c (by simpa [K] using inside)

#print axioms forsIndex_eq
#print axioms leafIndex_eq
#print axioms addressBytes_eq
#print axioms digestInputBytes_eq
#print axioms thBytes_eq
#print axioms digitList_eq_digits
#print axioms digest_eq_split

/-- The blocks of `n + 1` elements of a list, the last possibly shorter. -/
private def blocks {α : Type} (n : Nat) : List α → List (List α)
  | [] => []
  | x :: xs => (x :: xs).take (n + 1) :: blocks n (xs.drop n)
termination_by xs => xs.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

private theorem go_eq {α : Type} (n : Nat) : ∀ (xs : List α) (acc₁ : Array α) (acc₂ : Array (List α)),
    0 < acc₁.size → acc₁.size ≤ n + 1 →
    List.toChunks.go (n + 1) xs acc₁ acc₂ =
      acc₂.toList ++ (acc₁.toList ++ xs.take (n + 1 - acc₁.size)) :: blocks n (xs.drop (n + 1 - acc₁.size))
  | [], acc₁, acc₂, _, _ => by
    simp [List.toChunks.go, blocks]
  | x :: xs, acc₁, acc₂, pos, le => by
    rw [List.toChunks.go]
    by_cases full : acc₁.size = n + 1
    · simp only [full, beq_self_eq_true, ite_true]
      rw [go_eq n xs _ _ (by simp) (by simp)]
      all_goals simp [blocks]
    · have notFull : (acc₁.size == n + 1) = false := by simpa using full
      simp only [notFull, Bool.false_eq_true, ite_false]
      rw [go_eq n xs _ _ (by simp) (by simp; omega)]
      have more : n + 1 - acc₁.size = (n - acc₁.size) + 1 := by omega
      simp [more, Array.size_push]

private theorem toChunks_eq_blocks {α : Type} (n : Nat) (xs : List α) : xs.toChunks (n + 1) = blocks n xs := by
  cases xs with
  | nil => simp [List.toChunks, blocks]
  | cons x xs =>
    simp only [List.toChunks]
    rw [go_eq n xs _ _ (by simp) (by simp)]
    simp [blocks]

private theorem blocks_range {α : Type} (n : Nat) :
    ∀ (h : Nat) (xs : List α), xs.length = (n + 1) * h →
      blocks n xs = (List.range h).map fun i => (xs.drop ((n + 1) * i)).take (n + 1)
  | 0, xs, long => by
    have : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using long)
    subst this; simp [blocks]
  | h + 1, [], long => by simp at long
  | h + 1, x :: xs, long => by
    rw [blocks, blocks_range n h (xs.drop n) (by simp at long ⊢; rw [Nat.mul_succ] at long; omega),
      List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.mul_zero, List.drop_zero, List.cons.injEq, true_and]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, List.drop_drop, Nat.succ_eq_add_one]
    have e : (n + 1) * (i + 1) = (n + (n + 1) * i) + 1 := by rw [Nat.mul_succ]; ac_rfl
    have e' : (n + 1) * (i + 1) = ((n + 1) * i + n) + 1 := by rw [Nat.mul_succ]; ac_rfl
    first
      | rw [e, List.drop_succ_cons]
      | rw [e', List.drop_succ_cons]

private theorem bit_iff (position : BitVec 32) (z : Nat) :
    ((position >>> z) &&& 1#32 = 0#32) ↔ position.toNat / 2 ^ z % 2 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp [Nat.and_one_is_mod]

/-- `climbNode` is the specification's `climb` through the tree whose nodes are `th` at
    `(layer, tree, type, keyPair)`, from the node `start`, the leaf at `position` and the siblings of `pathBytes`. -/
theorem climbNode_eq (P : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (type keyPair position : BitVec 32)
    (pathBytes start : List (BitVec 8)) (height : Nat) (short : height ≤ 20) (long : pathBytes.length = 20 * height) :
    (climbNode P layer tree type keyPair position pathBytes height start).map (·.toNat.toUInt8) =
      climb (fun z i x => th (P.map (·.toNat.toUInt8)) (adrs layer.toNat tree.toNat type.toNat keyPair.toNat z i) x)
        (start.map (·.toNat.toUInt8)) position.toNat (chunks (pathBytes.map (·.toNat.toUInt8)) N) := by
  have pieces : chunks (pathBytes.map (·.toNat.toUInt8)) N =
      (List.range height).map fun i => ((pathBytes.map (·.toNat.toUInt8)).drop (20 * i)).take 20 := by
    rw [chunks, N, show (20 : Nat) = 19 + 1 from rfl, toChunks_eq_blocks]
    exact blocks_range 19 height _ (by simp [long])
  rw [pieces, climb]
  suffices step : ∀ h, h ≤ height →
      (climbNode P layer tree type keyPair position pathBytes h start).map (·.toNat.toUInt8) =
        (((List.range h).map fun i => ((pathBytes.map (·.toNat.toUInt8)).drop (20 * i)).take 20).zipIdx.foldlM
          (m := Id) (fun value (sibling, z) =>
            th (P.map (·.toNat.toUInt8))
              (adrs layer.toNat tree.toNat type.toNat keyPair.toNat (z + 1) (position.toNat / 2 ^ (z + 1)))
              (if position.toNat / 2 ^ z % 2 = 0 then value ++ sibling else sibling ++ value))
          (start.map (·.toNat.toUInt8))) from step height (Nat.le_refl _)
  intro h
  induction h with
  | zero => intro _; rfl
  | succ h ih =>
    intro le
    rw [List.range_succ, List.map_append, List.zipIdx_append, List.foldlM_append, ← ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.length_map, List.length_range, List.zipIdx_cons, List.zipIdx_nil,
      Nat.zero_add, List.foldlM_cons, List.foldlM_nil]
    show _ = th _ _ _
    rw [climbNode, climbStep]
    apply thBytes_eq
    have word2 : (BitVec.ofNat 32 (h + 1)).toNat = h + 1 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have word3 : (position >>> (h + 1)).toNat = position.toNat / 2 ^ (h + 1) := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [List.map_append, List.map_append, addressBytes_eq, word2, word3]
    by_cases bit : (position >>> h) &&& 1#32 = 0#32
    · rw [ite_eq_left bit, ite_eq_left ((bit_iff position h).mp bit)]
      simp [List.map_take, List.map_drop]
    · rw [ite_eq_right bit, ite_eq_right (fun e => bit ((bit_iff position h).mpr e))]
      simp [List.map_take, List.map_drop]

/-- `foldlM` over `Id` gives the same result for two step functions that agree on each element. -/
private theorem foldlM_congr {α β : Type} (f g : β → α → Id β) : ∀ (xs : List α) (init : β),
    (∀ x ∈ xs, ∀ b, f b x = g b x) → xs.foldlM f init = xs.foldlM g init
  | [], _, _ => rfl
  | x :: xs, init, same => by
    rw [List.foldlM_cons, List.foldlM_cons, same x (by simp)]
    exact foldlM_congr f g xs _ fun y member => same y (by simp [member])

/-- Shifting tree `c`'s leaf `s` to the position `c * 2 ^ A + s` of all the trees shifts each ancestor by `c` trees'
    worth of nodes at its height. -/
private theorem fors_div (c s k : Nat) (le : k ≤ A) :
    (c * 2 ^ A + s) / 2 ^ k = c * 2 ^ (A - k) + s / 2 ^ k := by
  have split : c * 2 ^ A = c * 2 ^ (A - k) * 2 ^ k := by
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel le]
  rw [split, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
  exact Nat.add_comm _ _

private theorem fors_bit (c s z : Nat) (lt : z < A) : (c * 2 ^ A + s) / 2 ^ z % 2 = s / 2 ^ z % 2 := by
  rw [fors_div c s z (Nat.le_of_lt lt), show A - z = A - z - 1 + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc,
    Nat.add_comm, Nat.add_mul_mod_self_right]

/-- Climbing from position `c * 2 ^ A + s` through the nodes at their positions among all the trees is climbing
    from `s` through tree `c`'s `forsNode`. -/
private theorem climb_fors (P : Bytes) (tree leaf c s : Nat) (value : Bytes) (path : List Bytes)
    (short : path.length ≤ A) :
    climb (fun z i x => th P (adrs 0 tree FORS_TREE leaf z i) x) value (c * 2 ^ A + s) path =
      climb (forsNode P tree leaf c) value s path := by
  unfold climb
  apply foldlM_congr
  rintro ⟨sibling, z⟩ member b
  have bound : z < 0 + path.length := by
    first
      | exact List.snd_lt_add_of_mem_zipIdx member
      | exact (List.mem_zipIdx member).2.1
  dsimp only
  rw [fors_div c s (z + 1) (by omega), fors_bit c s z (by omega)]
  rfl

/-- The root `ForsPublicKey` computes for tree `c` from its part of the opening is the specification's: `climb`
    through `forsNode` of tree `c` from the leaf of the opened secret. -/
private theorem forsRoot_eq (P : List (BitVec 8)) (tree : BitVec 64) (leaf : BitVec 32) (c : Nat)
    (index : BitVec 32) (part : List (BitVec 8)) (small : c < 17) (inside : index.toNat < 2 ^ A)
    (long : part.length = forsPartLen) :
    (forsRoot P tree leaf c index part).map (·.toNat.toUInt8) =
      climb (forsNode (P.map (·.toNat.toUInt8)) tree.toNat leaf.toNat c)
        (forsNode (P.map (·.toNat.toUInt8)) tree.toNat leaf.toNat c 0 index.toNat
          ((part.map (·.toNat.toUInt8)).take N))
        index.toNat (chunks ((part.map (·.toNat.toUInt8)).drop N) N) := by
  have position : (forsPosition c index).toNat = c * 2 ^ A + index.toNat := by
    have cNat : (BitVec.ofNat 32 c).toNat = c := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    simp only [forsPosition, BitVec.toNat_add, BitVec.toNat_shiftLeft, cNat, Nat.shiftLeft_eq, A] at inside ⊢
    omega
  have start : ((keccakBytes (P ++ addressBytes 0#32 tree 3#32 leaf 0#32 (forsPosition c index) ++
      part.take 20)).take 20).map (·.toNat.toUInt8) =
      th (P.map (·.toNat.toUInt8)) (adrs 0 tree.toNat FORS_TREE leaf.toNat 0 (c * 2 ^ (A - 0) + index.toNat))
        ((part.map (·.toNat.toUInt8)).take N) := by
    apply thBytes_eq
    rw [List.map_append, List.map_append, addressBytes_eq, position]
    simp [List.map_take, N, FORS_TREE]
  have count : (chunks ((part.map (·.toNat.toUInt8)).drop N) N).length = 10 := by
    rw [chunks, N, show (20 : Nat) = 19 + 1 from rfl, toChunks_eq_blocks,
      blocks_range 19 10 ((part.map (·.toNat.toUInt8)).drop (19 + 1)) (by simp [long])]
    simp
  rw [forsRoot, climbNode_eq P 0#32 tree 3#32 leaf (forsPosition c index) (part.drop 20) _ 10 (by decide)
      (by simp [long]), start, position,
    show (part.drop 20).map (·.toNat.toUInt8) = (part.map (·.toNat.toUInt8)).drop N by simp [List.map_drop, N]]
  exact climb_fors _ _ _ c index.toNat _ _ (by rw [count]; decide)

/-- The FORS key `ForsPublicKey` writes is `forsPkFromSig` of the indices and the opening. -/
theorem forsKey_eq (P : List (BitVec 8)) (tree : BitVec 64) (leaf : BitVec 32) (indices : List (BitVec 32))
    (opening : List (BitVec 8)) (count : indices.length = 17) (small : ∀ index ∈ indices, index.toNat < 2 ^ A)
    (long : opening.length = forsOpeningLen) :
    (forsKey P tree leaf indices opening).map (·.toNat.toUInt8) =
      forsPkFromSig (P.map (·.toNat.toUInt8)) tree.toNat leaf.toNat (indices.map (·.toNat))
        (opening.map (·.toNat.toUInt8)) := by
  have key := thBytes_eq (P ++ addressBytes 0#32 tree 4#32 leaf 0#32 0#32 ++ forsRoots P tree leaf indices opening 17)
    (P.map (·.toNat.toUInt8)) (adrs 0 tree.toNat FORS_ROOTS leaf.toNat)
    ((forsRoots P tree leaf indices opening 17).map (·.toNat.toUInt8))
    (by rw [List.map_append, List.map_append, addressBytes_eq] <;> simp [FORS_ROOTS])
  have pieces : chunks (opening.map (·.toNat.toUInt8)) ((A + 1) * N) =
      (List.range 17).map fun c => ((opening.map (·.toNat.toUInt8)).drop (220 * c)).take 220 := by
    rw [chunks, show (A + 1) * N = 219 + 1 from rfl, toChunks_eq_blocks]
    exact blocks_range 219 17 _ (by simp [long])
  have spec : forsPkFromSig (P.map (·.toNat.toUInt8)) tree.toNat leaf.toNat (indices.map (·.toNat))
      (opening.map (·.toNat.toUInt8)) = th (P.map (·.toNat.toUInt8)) (adrs 0 tree.toNat FORS_ROOTS leaf.toNat)
        (List.flatten (Id.run (((indices.map (·.toNat)).zip (chunks (opening.map (·.toNat.toUInt8))
          ((A + 1) * N))).zipIdx.mapM fun ((s, opening), c) => do
            let node := forsNode (P.map (·.toNat.toUInt8)) tree.toNat leaf.toNat c
            let leafHash ← node 0 s (opening.take N)
            climb node leafHash s (chunks (opening.drop N) N)))) := rfl
  rw [forsKey, key, spec, List.idRun_mapM, pieces, forsRoots, List.map_flatten, List.map_map]
  congr 2
  apply List.ext_getElem
  · simp [count]
  · intro c inLeft inRight
    have c16 : c < 17 := by simpa using inLeft
    have idx : indices.getD c 0 = indices[c]'(by omega) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show c < indices.length by omega),
        Option.getD_some]
    have partLong : ((opening.drop (220 * c)).take 220).length = 220 := by simp [long]; omega
    simp only [List.getElem_map, List.getElem_range, List.getElem_zipIdx, List.getElem_zip, Function.comp_apply,
      Nat.zero_add]
    rw [idx, forsRoot_eq P tree leaf c (indices[c]'(by omega)) _ c16
      (small _ (List.getElem_mem (show c < indices.length by omega))) partLong]
    simp only [List.map_take, List.map_drop]
    rfl

/-- Chain `i` of `WotsPublicKey` from `value` at position `start` ends where `chain` does. -/
private theorem chainEnd_eq (P : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (leaf : BitVec 32)
    (i start : Nat) (small : i < 40) (value : List (BitVec 8)) :
    (chainEnd P layer tree leaf (BitVec.ofNat 32 i) start value).map (·.toNat.toUInt8) =
      chain (P.map (·.toNat.toUInt8)) layer.toNat tree.toNat leaf.toNat i (value.map (·.toNat.toUInt8)) start
        (W - 1) := by
  have iNat : (BitVec.ofNat 32 i).toNat = i := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have step (j : Nat) (inside : j < 16) (value : List (BitVec 8)) :
      (chainStep P layer tree leaf (BitVec.ofNat 32 i) (BitVec.ofNat 32 j) value).map (·.toNat.toUInt8) =
        th (P.map (·.toNat.toUInt8)) (adrs layer.toNat tree.toNat CHAIN leaf.toNat i j)
          (value.map (·.toNat.toUInt8)) := by
    have jNat : (BitVec.ofNat 32 j).toNat = j := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    unfold chainStep
    apply thBytes_eq
    rw [List.map_append, List.map_append, addressBytes_eq, iNat, jNat]
    try rfl
  have go : ∀ (js : List Nat) (value : List (BitVec 8)), (∀ j ∈ js, j < 16) →
      (js.foldl (fun value j => chainStep P layer tree leaf (BitVec.ofNat 32 i) (BitVec.ofNat 32 j) value)
        value).map (·.toNat.toUInt8) =
      js.foldlM (m := Id) (fun value j => th (P.map (·.toNat.toUInt8))
        (adrs layer.toNat tree.toNat CHAIN leaf.toNat i j) value) (value.map (·.toNat.toUInt8)) := by
    intro js
    induction js with
    | nil => intro value _; rfl
    | cons j js ih =>
      intro value inside
      simp only [List.foldl_cons, List.foldlM_cons]
      rw [ih _ (fun k member => inside k (by simp [member])), step j (inside j (by simp))]
      rfl
  unfold chainEnd chain
  exact go _ value (fun j member => by simp only [List.mem_range'_1] at member; omega)

/-- A sum of 4-bit digits, at most 40 of them, does not wrap at 32 bits. -/
private theorem digitSum_toNat (xs : List (BitVec 32)) (small : ∀ x ∈ xs, x.toNat < 16) (short : xs.length ≤ 40) :
    xs.sum.toNat = (xs.map (·.toNat)).sum ∧ (xs.map (·.toNat)).sum ≤ 15 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have tail : xs.length ≤ 40 := by simp only [List.length_cons] at short; omega
    obtain ⟨eq, le⟩ := ih (fun y member => small y (by simp [member])) tail
    have head := small x (by simp)
    simp only [List.sum_cons, List.map_cons, List.length_cons, BitVec.toNat_add, eq]
    exact ⟨Nat.mod_eq_of_lt (by omega), by omega⟩

/-- `WotsPublicKey` accepts exactly when `wotsPkFromSig` does, and then writes the key `wotsPkFromSig` returns. -/
theorem wotsKey_eq (P : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (leaf : BitVec 32)
    (M signature : List (BitVec 8)) (long : signature.length = layerSigLen) :
    wotsPkFromSig (P.map (·.toNat.toUInt8)) layer.toNat tree.toNat leaf.toNat (M.map (·.toNat.toUInt8))
        (signature.map (·.toNat.toUInt8)) =
      if (digitList (wotsHash P layer tree leaf M (signature.take 4)) 40).sum = 375#32 then
        some ((wotsKey P layer tree leaf (digitList (wotsHash P layer tree leaf M (signature.take 4)) 40)
          signature).map (·.toNat.toUInt8))
      else none := by
  have byte (b : UInt8) : (BitVec.ofNat 8 b.toNat).toNat.toUInt8 = b := by
    apply UInt8.toNat.inj
    simp [Nat.mod_eq_of_lt b.toNat_lt]
  have input : (P ++ addressBytes layer tree 7#32 leaf 0#32 0#32 ++ M ++ signature.take 4).map (·.toNat.toUInt8) =
      P.map (·.toNat.toUInt8) ++ adrs layer.toNat tree.toNat ENCODING leaf.toNat ++ M.map (·.toNat.toUInt8) ++
        (signature.map (·.toNat.toUInt8)).take 4 := by
    rw [List.map_append, List.map_append, List.map_append, addressBytes_eq, List.map_take]
    try rfl
  have hashed : keccak256 (P.map (·.toNat.toUInt8) ++ adrs layer.toNat tree.toNat ENCODING leaf.toNat ++
      M.map (·.toNat.toUInt8) ++ (signature.map (·.toNat.toUInt8)).take 4) =
      (wotsHash P layer tree leaf M (signature.take 4)).map (·.toNat.toUInt8) := by
    simp only [wotsHash, keccakBytes, List.map_map, Function.comp_def, byte, List.map_id', input, keccak256]
    try rfl
  have digitsEq : (digitList (wotsHash P layer tree leaf M (signature.take 4)) 40).map (·.toNat) =
      digits (P.map (·.toNat.toUInt8)) layer.toNat tree.toNat leaf.toNat (M.map (·.toNat.toUInt8))
        ((signature.map (·.toNat.toUInt8)).take 4) :=
    digitList_eq_digits _ _ _ _ _ _ _ (keccak_length _) hashed
  have small : ∀ x ∈ digitList (wotsHash P layer tree leaf M (signature.take 4)) 40, x.toNat < 16 := by
    intro x member
    simp only [digitList, List.mem_map] at member
    obtain ⟨i, -, rfl⟩ := member
    simp only [digit, BitVec.toNat_ofNat]
    omega
  have lenDigits : (digitList (wotsHash P layer tree leaf M (signature.take 4)) 40).length = 40 := by
    simp [digitList]
  obtain ⟨sumEq, -⟩ := digitSum_toNat _ small (Nat.le_of_eq lenDigits)
  have accepts : (digitList (wotsHash P layer tree leaf M (signature.take 4)) 40).sum = 375#32 ↔
      ((digitList (wotsHash P layer tree leaf M (signature.take 4)) 40).map (·.toNat)).sum = T := by
    rw [BitVec.toNat_eq, sumEq]
    try rfl
  have spec : wotsPkFromSig (P.map (·.toNat.toUInt8)) layer.toNat tree.toNat leaf.toNat (M.map (·.toNat.toUInt8))
      (signature.map (·.toNat.toUInt8)) =
      if (digits (P.map (·.toNat.toUInt8)) layer.toNat tree.toNat leaf.toNat (M.map (·.toNat.toUInt8))
          ((signature.map (·.toNat.toUInt8)).take 4)).sum ≠ T then none else
        some (th (P.map (·.toNat.toUInt8)) (adrs layer.toNat tree.toNat WOTS_PK leaf.toNat)
          (List.flatten (Id.run ((chunks ((signature.map (·.toNat.toUInt8)).drop 4) N).zipIdx.mapM
            fun (value, i) => chain (P.map (·.toNat.toUInt8)) layer.toNat tree.toNat leaf.toNat i value
              ((digits (P.map (·.toNat.toUInt8)) layer.toNat tree.toNat leaf.toNat (M.map (·.toNat.toUInt8))
                ((signature.map (·.toNat.toUInt8)).take 4)).getD i 0) (W - 1))))) := rfl
  rw [spec, ← digitsEq]
  by_cases sum : (digitList (wotsHash P layer tree leaf M (signature.take 4)) 40).sum = 375#32
  · rw [if_pos sum, if_neg (fun different => different (accepts.mp sum))]
    refine congrArg some ?_
    have key := thBytes_eq (P ++ addressBytes layer tree 1#32 leaf 0#32 0#32 ++
        wotsEnds P layer tree leaf (digitList (wotsHash P layer tree leaf M (signature.take 4)) 40) signature 40)
      (P.map (·.toNat.toUInt8)) (adrs layer.toNat tree.toNat WOTS_PK leaf.toNat)
      ((wotsEnds P layer tree leaf (digitList (wotsHash P layer tree leaf M (signature.take 4)) 40) signature
        40).map (·.toNat.toUInt8))
      (by rw [List.map_append, List.map_append, addressBytes_eq]; try rfl)
    have pieces : chunks ((signature.map (·.toNat.toUInt8)).drop 4) N =
        (List.range 40).map fun i => (((signature.map (·.toNat.toUInt8)).drop 4).drop (20 * i)).take 20 := by
      rw [chunks, N, show (20 : Nat) = 19 + 1 from rfl, toChunks_eq_blocks]
      exact blocks_range 19 40 _ (by simp [long])
    rw [wotsKey, key, List.idRun_mapM, pieces, wotsEnds, List.map_flatten, List.map_map]
    refine congrArg (th _ _) (congrArg List.flatten ?_)
    apply List.ext_getElem
    · simp
    · intro i inLeft inRight
      have i36 : i < 40 := by simpa using inLeft
      have start : ((digitList (wotsHash P layer tree leaf M (signature.take 4)) 40).map (·.toNat)).getD i 0 =
          ((digitList (wotsHash P layer tree leaf M (signature.take 4)) 40).getD i 0).toNat := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by rw [lenDigits]; exact i36)]
        rfl
      simp only [List.getElem_map, List.getElem_range, List.getElem_zipIdx, Function.comp_apply, Nat.zero_add]
      rw [chainEnd_eq P layer tree leaf i _ i36, start]
      simp only [List.map_take, List.map_drop, List.drop_drop, Nat.add_comm]
      try rfl
  · rw [if_neg sum, if_pos (fun equal => sum (accepts.mpr equal))]

#print axioms forsKey_eq
#print axioms wotsKey_eq

/-- Keccak-256 of bytes, as `keccakBytes` computes it, is the specification's `keccak256`. -/
theorem keccakBytes_map (bytes : List (BitVec 8)) :
    (keccakBytes bytes).map (·.toNat.toUInt8) = keccak256 (bytes.map (·.toNat.toUInt8)) := by
  have byte (b : UInt8) : (BitVec.ofNat 8 b.toNat).toNat.toUInt8 = b := by
    apply UInt8.toNat.inj
    simp [Nat.mod_eq_of_lt b.toNat_lt]
  simp only [keccakBytes, List.map_map, Function.comp_def, byte, List.map_id', keccak256]
  rfl

/-- Bytes compare equal exactly when the specification's bytes do. -/
theorem beq_map (xs ys : List (BitVec 8)) :
    (xs.map (·.toNat.toUInt8) == ys.map (·.toNat.toUInt8)) = (xs == ys) := by
  have back (b : BitVec 8) : BitVec.ofNat 8 b.toNat.toUInt8.toNat = b := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt b.isLt]
  by_cases equal : xs = ys
  · subst equal; simp
  · have differ : xs.map (·.toNat.toUInt8) ≠ ys.map (·.toNat.toUInt8) := fun same => equal (by
      simpa [List.map_map, Function.comp_def, back] using
        congrArg (List.map fun u : UInt8 => BitVec.ofNat 8 u.toNat) same)
    rw [beq_eq_false_iff_ne.mpr differ, beq_eq_false_iff_ne.mpr equal]

private theorem height_small : ∀ layer : Fin 3, (height (BitVec.ofNat 32 layer)).toNat ≤ 20 := by decide

private theorem layer_fits : ∀ layer : Fin 3,
    (layerOffset (BitVec.ofNat 32 layer)).toNat + layerSigLen + 20 * (height (BitVec.ofNat 32 layer)).toNat ≤ sigLen := by
  decide

/-- Layer `layer` of `verifyBytes` is the specification's `verifyLayer` on the layer's part of the signature. -/
theorem verifyLayer_eq (P : List (BitVec 8)) (index : BitVec 32) (layer : Fin 3) (signature node : List (BitVec 8))
    (long : signature.length = sigLen) :
    (verifyLayer P index (BitVec.ofNat 32 layer) signature node).map (·.map (·.toNat.toUInt8)) =
      leanSphincs.Spec.verifyLayer (P.map (·.toNat.toUInt8)) index.toNat layer (node.map (·.toNat.toUInt8))
        (((signature.map (·.toNat.toUInt8)).drop (N + K * (A + 1) * N + layer * (4 + V * N + 5 * N))).take
          (4 + V * N + LAYERS.getD layer 0 * N)) := by
  have layerNat : (BitVec.ofNat 32 layer.val).toNat = layer.val := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have offset : (layerOffset (BitVec.ofNat 32 layer)).toNat = N + K * (A + 1) * N + layer * (4 + V * N + 5 * N) :=
    layerOffset_eq layer
  have tall : (height (BitVec.ofNat 32 layer)).toNat = LAYERS.getD layer 0 := height_eq layer
  have place : ((positionTree index (BitVec.ofNat 32 layer)).toNat, (positionLeaf index (BitVec.ofNat 32 layer)).toNat) =
      position index.toNat layer := position_eq index layer
  generalize partDef : ((signature.drop (layerOffset (BitVec.ofNat 32 layer)).toNat).take
    (804 + 20 * (height (BitVec.ofNat 32 layer)).toNat)) = part
  have short := height_small layer
  have partLength : part.length = 804 + 20 * (height (BitVec.ofNat 32 layer)).toNat := by
    rw [← partDef, List.length_take, List.length_drop, long]
    have := layer_fits layer
    omega
  have partMap : part.map (·.toNat.toUInt8) =
      ((signature.map (·.toNat.toUInt8)).drop (N + K * (A + 1) * N + layer * (4 + V * N + 5 * N))).take
        (4 + V * N + LAYERS.getD layer 0 * N) := by
    rw [← partDef, List.map_take, List.map_drop, offset, tall,
      show 804 + 20 * LAYERS.getD layer 0 = 4 + V * N + LAYERS.getD layer 0 * N by simp only [V, N]; omega]
  rw [← partMap]
  unfold verifyLayer leanSphincs.Spec.verifyLayer
  dsimp only
  rw [partDef]
  have key := wotsKey_eq P (BitVec.ofNat 32 layer) (positionTree index (BitVec.ofNat 32 layer))
    (positionLeaf index (BitVec.ofNat 32 layer)) node (part.take 804) (by simp [partLength])
  rw [layerNat] at key
  have placeNat : position index.toNat layer =
      ((positionTree index (BitVec.ofNat 32 layer)).toNat, (positionLeaf index (BitVec.ofNat 32 layer)).toNat) := by
    exact place.symm
  rw [placeNat]
  dsimp only
  rw [← layerSigLen_eq, ← List.map_take, key]
  have take4 : (part.take 804).take 4 = part.take 4 := by simp [List.take_take]
  rw [take4]
  by_cases accepted : (digitList (wotsHash P (BitVec.ofNat 32 layer) (positionTree index (BitVec.ofNat 32 layer))
      (positionLeaf index (BitVec.ofNat 32 layer)) node (part.take 4)) 40).sum = 375#32
  · simp only [accepted, ↓reduceIte, Option.map_some]
    have climbed := climbNode_eq P (BitVec.ofNat 32 layer) (positionTree index (BitVec.ofNat 32 layer)) 2#32 0#32
      (positionLeaf index (BitVec.ofNat 32 layer)) (part.drop 804)
      (wotsKey P (BitVec.ofNat 32 layer) (positionTree index (BitVec.ofNat 32 layer))
        (positionLeaf index (BitVec.ofNat 32 layer))
        (digitList (wotsHash P (BitVec.ofNat 32 layer) (positionTree index (BitVec.ofNat 32 layer))
          (positionLeaf index (BitVec.ofNat 32 layer)) node (part.take 4)) 40) (part.take 804))
      (height (BitVec.ofNat 32 layer)).toNat short (by simp [partLength])
    rw [climbed, layerNat, List.map_drop]
    rfl
  · simp only [accepted, ↓reduceIte, Option.map_none]
    rfl

private theorem id_bind {α β : Type} (x : Id α) (f : α → Id β) : x >>= f = f x := rfl

private theorem id_map {α β : Type} (x : Id α) (f : α → β) : f <$> x = f x := rfl

/-- `Verify` returns `verify`: what `verifyBytes` computes is the specification's verdict on the same bytes. -/
theorem verify_eq (publicKey message signature : List (BitVec 8)) :
    verifyBytes publicKey message signature =
      verify (publicKey.map (·.toNat.toUInt8)) (message.map (·.toNat.toUInt8)) (signature.map (·.toNat.toUInt8)) := by
  unfold verifyBytes verify
  simp only [List.length_map, ← pkLen_eq, ← msgLen_eq, ← sigLen_eq]
  by_cases lengths : publicKey.length ≠ 40 ∨ message.length ≠ 40 ∨ signature.length ≠ 6772
  · rw [if_pos lengths, if_pos lengths]; rfl
  rw [if_neg lengths, if_neg lengths]
  simp only [not_or, Decidable.not_not] at lengths
  obtain ⟨pkLong, mLong, sigLong⟩ := lengths
  generalize hashDef : keccakBytes (digestInputBytes (signature.take 20) (publicKey.take 20) (publicKey.drop 20)
    message) = hash
  have hashLong : hash.length = 32 := hashDef ▸ keccak_length _
  have split := digest_eq_split (signature.take 20) (publicKey.take 20) (publicKey.drop 20) message hash hashLong
    (by rw [← hashDef, keccakBytes_map])
  simp only [List.map_take, List.map_drop] at split
  try simp only [id_bind, id_map]
  rw [← forsOpeningLen_eq, show N = 20 from rfl, ← split]
  try simp only [id_bind, id_map]
  have place := position_eq (leafIndex hash) 0
  rw [show position (leafIndex hash).toNat 0 = ((positionTree (leafIndex hash) 0#32).toNat,
    (positionLeaf (leafIndex hash) 0#32).toNat) from place.symm]
  try simp only [id_bind, id_map]
  have indicesLong : (forsIndices hash 17).length = 17 := by simp [forsIndices]
  have indicesSmall : ∀ index ∈ forsIndices hash 17, index.toNat < 2 ^ A := by
    intro index member
    simp only [forsIndices, List.mem_map] at member
    obtain ⟨c, -, rfl⟩ := member
    simp only [forsIndex, BitVec.toNat_ofNat]
    rw [show 2 ^ A = 1024 from rfl]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (by decide))
  have fors := forsKey_eq (publicKey.take 20) (positionTree (leafIndex hash) 0#32) (positionLeaf (leafIndex hash) 0#32)
    (forsIndices hash 17) ((signature.drop 20).take 3740) indicesLong indicesSmall (by simp [sigLong])
  simp only [List.map_take, List.map_drop] at fors
  rw [show K = 17 from rfl, ← fors]
  try simp only [id_bind, id_map]
  have layer0 := verifyLayer_eq (publicKey.take 20) (leafIndex hash) 0 signature
  have layer1 := verifyLayer_eq (publicKey.take 20) (leafIndex hash) 1 signature
  have layer2 := verifyLayer_eq (publicKey.take 20) (leafIndex hash) 2 signature
  simp only [show N = 20 from rfl, show K = 17 from rfl, show A = 10 from rfl, show V = 40 from rfl,
    show LAYERS.getD 0 0 = 5 from rfl, show LAYERS.getD 1 0 = 5 from rfl, show LAYERS.getD 2 0 = 20 from rfl,
    List.map_take, List.map_drop, List.drop_drop, Fin.val_zero, Fin.val_one, Fin.val_two] at layer0 layer1 layer2 ⊢
  have rest2 : ((signature.map (·.toNat.toUInt8)).drop 5568).take 1204 = (signature.map (·.toNat.toUInt8)).drop 5568 :=
    List.take_of_length_le (by simp [sigLong])
  simp only [verifyLayers, Option.bind_some]
  generalize keyDef : forsKey (publicKey.take 20) (positionTree (leafIndex hash) 0#32) (positionLeaf (leafIndex hash) 0#32)
    (forsIndices hash 17) ((signature.drop 20).take 3740) = key
  rw [keyDef] at *
  cases first : verifyLayer (publicKey.take 20) (leafIndex hash) 0#32 signature key with
  | none =>
    have spec := layer0 key sigLong
    rw [first] at spec
    simp only [Option.map_none] at spec
    simp only [Option.bind_none, ← spec]
    all_goals rfl
  | some node0 =>
    have spec := layer0 key sigLong
    rw [first] at spec
    simp only [Option.map_some] at spec
    simp only [Option.bind_some, ← spec]
    try simp only [id_bind, id_map]
    cases second : verifyLayer (publicKey.take 20) (leafIndex hash) 1#32 signature node0 with
    | none =>
      have spec1 := layer1 node0 sigLong
      rw [second] at spec1
      simp only [Option.map_none] at spec1
      simp only [Option.bind_none, ← spec1]
      all_goals rfl
    | some node1 =>
      have spec1 := layer1 node0 sigLong
      rw [second] at spec1
      simp only [Option.map_some] at spec1
      simp only [Option.bind_some, ← spec1]
      try simp only [id_bind, id_map]
      cases third : verifyLayer (publicKey.take 20) (leafIndex hash) 2#32 signature node1 with
      | none =>
        have spec2 := layer2 node1 sigLong
        rw [third, rest2] at spec2
        simp only [Option.map_none] at spec2
        simp only [Option.bind_none, ← spec2]
        all_goals rfl
      | some node2 =>
        have spec2 := layer2 node1 sigLong
        rw [third, rest2] at spec2
        simp only [Option.map_some] at spec2
        simp only [Option.bind_some, ← spec2]
        try simp only [id_bind, id_map]
        rw [← List.map_drop, beq_map]
        rfl

#print axioms verifyLayer_eq
#print axioms verify_eq

end LeanSphincsProof
