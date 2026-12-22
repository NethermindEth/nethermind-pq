import Nethermind.PQ.Ethereum.LeanSphincs.Contracts
import CIL.Safety.StaticMemoryBelow
import CIL.Safety.FrameStaticWorld

/-!
# `SplitDigest` and `WriteDigestInput`

`prove_split_digest` and `prove_write_digest_input` prove the two methods `Verify` uses to hash and split the message
digest, for every gate whose extraction links them.
-/

open CIL.Safety
open CIL (W32 W64)
namespace LeanSphincsProof

/-- The leaf index the IL assembles from bytes 22 to 26. -/
theorem splitDigest_leaf_bits (a b c d e : BitVec 8) :
    ((a.setWidth 32 <<< 24 ||| b.setWidth 32 <<< 16 ||| c.setWidth 32 <<< 8 ||| d.setWidth 32) &&& 0x1FFFFFF#32) <<< 5 |||
        e.setWidth 32 &&& 31#32 =
      BitVec.ofNat 32 ((a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat) % 2 ^ 25 * 32 +
        e.toNat % 32) := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt; have he := e.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show a.toNat < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show c.toNat < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show d.toNat < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show e.toNat < 2 ^ 32 by omega),
    show (33554431 : Nat) % 2 ^ 32 = 2 ^ 25 - 1 from rfl, show (31 : Nat) % 2 ^ 32 = 2 ^ 5 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  rw [show a.toNat <<< 24 = a.toNat <<< 8 <<< 8 <<< 8 by simp only [Nat.shiftLeft_eq]; omega,
    show b.toNat <<< 16 = b.toNat <<< 8 <<< 8 from Nat.shiftLeft_add _ 8 8,
    Nat.mod_eq_of_lt (show a.toNat <<< 8 <<< 8 <<< 8 < 2 ^ 32 by simp only [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (show b.toNat <<< 8 <<< 8 < 2 ^ 32 by simp only [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (show c.toNat <<< 8 < 2 ^ 32 by simp only [Nat.shiftLeft_eq]; omega),
    ← Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_or_distrib,
    ← Nat.shiftLeft_add_eq_or_of_lt hb, ← Nat.shiftLeft_add_eq_or_of_lt hc,
    ← Nat.shiftLeft_add_eq_or_of_lt hd]
  have low : ((a.toNat <<< 8 + b.toNat) <<< 8 + c.toNat) <<< 8 + d.toNat =
      a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat := by
    simp only [Nat.shiftLeft_eq]; omega
  rw [low]
  have small := Nat.mod_lt (a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat)
    (show 0 < 2 ^ 25 by decide)
  rw [Nat.mod_eq_of_lt (show ((a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat) % 2 ^ 25) <<< 5 <
      2 ^ 32 by simp only [Nat.shiftLeft_eq]; omega),
    ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 5)), Nat.shiftLeft_eq]
  have := Nat.mod_lt e.toNat (show 0 < 2 ^ 5 by decide)
  rw [Nat.mod_eq_of_lt (show (a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat) % 2 ^ 25 * 32 +
    e.toNat % 32 < 2 ^ 32 by omega)]

/-- A FORS index the IL takes from two bytes. -/
theorem splitDigest_fors_bits (a b : BitVec 8) (s : Nat) :
    (a.setWidth 32 <<< 8 ||| b.setWidth 32).sshiftRight s &&& 1023#32 =
      BitVec.ofNat 32 ((a.toNat * 256 + b.toNat) >>> s % 1024) := by
  have ha := a.isLt; have hb := b.isLt
  have pair : a.setWidth 32 <<< 8 ||| b.setWidth 32 = BitVec.ofNat 32 (a.toNat * 256 + b.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show a.toNat < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show a.toNat <<< 8 < 2 ^ 32 by simp only [Nat.shiftLeft_eq]; omega),
      ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (show a.toNat * 256 + b.toNat < 2 ^ 32 by omega)]
  have positive : (BitVec.ofNat 32 (a.toNat * 256 + b.toNat)).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega
  rw [pair, BitVec.sshiftRight_eq_of_msb_false positive]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show a.toNat * 256 + b.toNat < 2 ^ 32 by omega),
    show (1023 : Nat) % 2 ^ 32 = 2 ^ 10 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (show (a.toNat * 256 + b.toNat) >>> s % 2 ^ 10 < 2 ^ 32 from
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))]

/-- The shift of FORS index `k` within its two bytes. -/
theorem splitDigest_fors_shift (k : BitVec 32) (lower : k.toNat < 17) :
    (6 - (10 * k &&& 7) &&& 31 : BitVec 32).toNat % 32 = 6 - 10 * k.toNat % 8 := by
  have ten : (10 * k).toNat = 10 * k.toNat := by bv_omega
  have low : (10 * k &&& 7).toNat = 10 * k.toNat % 8 := by
    rw [BitVec.toNat_and, ten, show BitVec.toNat (7 : BitVec 32) = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have even : 10 * k.toNat % 8 ≤ 6 := by omega
  have diff : (6 - (10 * k &&& 7) : BitVec 32).toNat = 6 - 10 * k.toNat % 8 := by
    rw [BitVec.toNat_sub, low]; simp; omega
  rw [BitVec.toNat_and, diff, show BitVec.toNat (31 : BitVec 32) = 2 ^ 5 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The first byte of FORS index `k`. -/
theorem splitDigest_at0 (k : BitVec 32) (lower : k.toNat < 17) : ((10 * k).sshiftRight 3).toNat = 10 * k.toNat / 8 := by
  have ten : (10 * k).toNat = 10 * k.toNat := by bv_omega
  have positive : (10 * k).msb = false := by
    rw [BitVec.msb_eq_decide, ten]; simp; omega
  rw [BitVec.sshiftRight_eq_of_msb_false positive, BitVec.toNat_ushiftRight, ten, Nat.shiftRight_eq_div_pow]

/-- The second byte of FORS index `k`. -/
theorem splitDigest_at1 (k : BitVec 32) (lower : k.toNat < 17) :
    ((10 * k).sshiftRight 3 + 1).toNat = 10 * k.toNat / 8 + 1 := by
  rw [BitVec.toNat_add, splitDigest_at0 k lower]; simp; omega

/-- A state of `SplitDigest`'s loop: the count. -/
abbrev SplitDigestState (initial : Memory) (hash indices : SpanView) (base home : Reference) :=
  FrameState [(base, 4 * 17)] initial [.word32, .span 1 false, .span 4 true] CIL.W32
    (fun _ => [.bytes .word32 home, .span 1 false (some hash), .span 4 true (some indices)])
    fun k => [some (.i32 k), none, none]

def splitDigestInvariant (initial : Memory) (hash indices : SpanView) (base home : Reference)
    (bytes : List (BitVec 8)) (state : SplitDigestState initial hash indices base home) : Prop :=
  Filled state.memory base 4 (forsIndices bytes state.values.toNat) (17 - state.values.toNat) ∧
    state.values.toNat ≤ 17

/-- `SplitDigest(hash, indices)`: for a read-only hash of at least 27 bytes and a span of at least 17 ints at `base`
    apart from it, with write authority over them, writes `forsIndices` of the hash to the 17 ints, returns
    `leafIndex` of it and changes no other caller byte. -/
def splitDigestContract : MethodContract (SpanView × SpanView × Reference × List (BitVec 8)) W32 where
  args := fun (hash, indices, _, _) => [.bufferSpan hash, .bufferSpan indices]
  results index := [.scalar (.i32 index)]
  pre := fun (hash, indices, base, bytes) memory => memory.WellFormed ∧ hash.validate memory = .ok () ∧
    hash.writable = false ∧ SpanContents memory hash 1 bytes ∧ 27 ≤ bytes.length ∧
    indices.validate memory = .ok () ∧ indices.width = 4 ∧ indices.writable = true ∧
    indices.reference = .address base ∧ 17 ≤ indices.length ∧ Writable memory base 4 0 17 ∧
    SpanApart hash (base, 4 * 17)
  footprint := fun (_, _, base, _) => [(base, 4 * 17)]
  post := fun (_, _, base, bytes) _ final index => Contents final base 4 (forsIndices bytes 17) ∧
    index = leafIndex bytes

/-- `prove_split_digest holds callee body` proves `holds : splitDigestContract.Holds Extracted.program callee` for
    the gate's extraction, where `callee` and `body` are bound to `SplitDigest`. -/
syntax "prove_split_digest " ident ident ident : command

open Lean Elab Command in
set_option hygiene false in
set_option maxRecDepth 100000 in
elab_rules : command
  | `(prove_split_digest $holds $callee $body) => do
    elabCommand (← `(
      bind_entry splitDigestEntry (initial : Memory) (hash indices : SpanView)
          (formed : initial.WellFormed) (valid : hash.validate initial = .ok ())
          (width : hash.width = 1) (readOnly : hash.writable = false)
          (valid' : indices.validate initial = .ok ())
          (width' : indices.width = 4) (writable : indices.writable = true) := $body
        with [.bufferSpan hash, .bufferSpan indices] from initial
        allocating formed simplifying [valid, width, readOnly, valid', width', writable]))
    elabCommand (← `(
      bind_loop splitDigestLoop := $body))
    elabCommand (← `(
      bind_cutpoint splitDigestHeader (initial : Memory) (hash indices : SpanView) (base home : Reference)
          (state : SplitDigestState initial hash indices base home) :=
        $body at splitDigestLoop.latch matching (· matches .blt _)
        with splitDigestEntry.frame initial hash indices home,
          [.scalar (.i32 17#32), .scalar (.i32 state.values)], state.memory))
    elabCommand (← `(
      theorem split_digest_runs (initial : Memory) (hash indices : SpanView) (bytes : List (BitVec 8))
          (base : Reference) (formed : initial.WellFormed) (valid : hash.validate initial = .ok ())
          (readOnly : hash.writable = false) (contents : SpanContents initial hash 1 bytes)
          (long : 27 ≤ bytes.length)
          (valid' : indices.validate initial = .ok ())
          (width' : indices.width = 4) (writable : indices.writable = true)
          (address : indices.reference = .address base) (fits : 17 ≤ indices.length)
          (room : Writable initial base 4 0 17) (apart : SpanApart hash (base, 4 * 17)) :
          ∃ fuel final, invoke Extracted.program fuel $callee [.bufferSpan hash, .bufferSpan indices] initial =
              .ok (final, [.scalar (.i32 (leafIndex bytes))]) ∧
            Contents final base 4 (forsIndices bytes 17) ∧ Confined [(base, 4 * 17)] initial final := by
          obtain ⟨home, entered, enter⟩ :=
            splitDigestEntry.checked initial hash indices formed valid contents.elementWidth readOnly valid' width' writable
          have old : base.allocation < initial.nextIdentity := by
            obtain ⟨reference, length, w, mode⟩ := indices
            simp only at address
            subst address
            exact formed.form_bound (SpanView.validate_reference_valid valid' (by simp at fits; omega))
          have span : CheckedSpan initial hash 1 false bytes := ⟨valid, readOnly, contents⟩
          refine invoke_loop_induction $(mkIdent (callee.getId ++ `found)) ?_ enter.setup (splitDigestHeader initial hash indices base home)
            (splitDigestInvariant initial hash indices base home bytes) (fun s => 17 - s.values.toNat)
            (fun start => ?_) ?_
          · cil_checked_side [valid, valid']
          · cil_loop_recurse start 0
            case invariant => exact ⟨by simpa [forsIndices] using Filled.start room, by simp⟩
          rintro ⟨k, m, frame⟩ ⟨filled, bounded⟩ recurse
          dsimp only at filled bounded
          have checked := span.within formed frame
          by_cases exit : k.toNat = 17
          · obtain rfl : k = 17#32 := BitVec.eq_of_toNat_eq exit
            have stays : ¬ (17#32 : CIL.W32).toInt < (17#32 : CIL.W32).toInt := Int.lt_irrefl _
            have length := contents.length
            obtain ⟨r22, item22, load22⟩ := checked.contents.load checked.valid (width := 1) (by decide)
              (List.getElem?_eq_getElem (show 22 < bytes.length by omega))
            obtain ⟨r23, item23, load23⟩ := checked.contents.load checked.valid (width := 1) (by decide)
              (List.getElem?_eq_getElem (show 23 < bytes.length by omega))
            obtain ⟨r24, item24, load24⟩ := checked.contents.load checked.valid (width := 1) (by decide)
              (List.getElem?_eq_getElem (show 24 < bytes.length by omega))
            obtain ⟨r25, item25, load25⟩ := checked.contents.load checked.valid (width := 1) (by decide)
              (List.getElem?_eq_getElem (show 25 < bytes.length by omega))
            obtain ⟨r26, item26, load26⟩ := checked.contents.load checked.valid (width := 1) (by decide)
              (List.getElem?_eq_getElem (show 26 < bytes.length by omega))
            cil_loop_finish [stays, item22, load22, item23, load23, item24, load24, item25, load25, item26, load26,
              show 22 < hash.length by omega, show 23 < hash.length by omega, show 24 < hash.length by omega,
              show 25 < hash.length by omega, show 26 < hash.length by omega, contents.elementWidth]
            have get (j : Nat) (inside : j < bytes.length) : bytes.getD j 0 = bytes[j] := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside]
            rw [leafIndex, get 22 (by omega), get 23 (by omega), get 24 (by omega), get 25 (by omega), get 26 (by omega),
              ← splitDigest_leaf_bits]
            rfl
          · have lower : k.toNat < 17 := by omega
            have length := contents.length
            have at0 := splitDigest_at0 k lower
            have at1 := splitDigest_at1 k lower
            obtain ⟨r0, item0, load0⟩ := checked.contents.load checked.valid (width := 1) (by decide)
              (List.getElem?_eq_getElem (show ((10 * k).sshiftRight 3).toNat < bytes.length by omega))
            obtain ⟨r1, item1, load1⟩ := checked.contents.load checked.valid (width := 1) (by decide)
              (List.getElem?_eq_getElem (show ((10 * k).sshiftRight 3 + 1).toNat < bytes.length by omega))
            obtain ⟨m1, target, stored, pushed⟩ := filled.write_next (by omega) (forsIndex bytes k.toNat)
            simp only [forsIndices, List.length_map, List.length_range] at target stored
            have frame1 := frame.write_element stored (List.mem_singleton_self _) lower old
            have get (j : Nat) (inside : j < bytes.length) : bytes.getD j 0 = bytes[j] := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside]
            have value : (BitVec.setWidth 32 (bytes[((10 * k).sshiftRight 3).toNat]'(by omega)) <<< 8 |||
                  BitVec.setWidth 32 (bytes[((10 * k).sshiftRight 3 + 1).toNat]'(by omega))).sshiftRight
                  ((6 - (10 * k &&& 7) &&& 31 : CIL.W32).toNat % 32) &&& 1023#32 = forsIndex bytes k.toNat := by
              rw [splitDigest_fors_bits, splitDigest_fors_shift k lower, forsIndex]
              simp only [at0, at1, get _ (show 10 * k.toNat / 8 < bytes.length by omega),
                get _ (show 10 * k.toNat / 8 + 1 < bytes.length by omega)]
            rw [← value] at stored
            have current := frame.caller_valid formed valid'
            have item : indices.element m k.toNat = .ok (base.element 4 k.toNat) := by
              have made := access_reference_valid _ _ _ _ _ target
              simp only [Reference.element] at made
              simp [SpanView.element, current, address, width', show k.toNat < indices.length by omega,
                Reference.element, made, Nat.mul_comm, Bind.bind, Except.bind]
            have succ : (k + 1).toNat = k.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
            cil_loop_recurse recurse (k + 1) [int_lt (count := 17#32) (by decide) (by simpa using lower), item,
              width', writable, show k.toNat < indices.length by omega, item0, load0, item1, load1,
              show ((10 * k).sshiftRight 3).toNat < hash.length by omega,
              show ((10 * k).sshiftRight 3 + 1).toNat < hash.length by omega, contents.elementWidth,
              step_stind_narrow_of_write .i4 stored]
            all_goals simp only [splitDigestInvariant, succ]
            case invariant =>
              rw [show 17 - (k.toNat + 1) = 17 - k.toNat - 1 by omega]
              refine ⟨?_, by omega⟩
              simpa [forsIndices, List.range_succ] using pushed
            case measure => omega))
    elabCommand (← `(
      theorem $holds : splitDigestContract.Holds Extracted.program $callee := by
        rintro ⟨hash, indices, base, bytes⟩ initial
          ⟨formed, valid, readOnly, contents, long, valid', width', writable, address, fits, room, apart⟩
        obtain ⟨fuel, final, ran, written, framed⟩ := split_digest_runs initial hash indices bytes base formed valid
          readOnly contents long valid' width' writable address fits room apart
        exact MethodContract.Holds.intro final (leafIndex bytes) ⟨fuel, ran⟩ framed ⟨written, rfl⟩))

/-- `localloc` keeps every valid static binding: it only allocates a fresh home and zeroes it. -/
theorem allocateStack_preserves_static_world {descriptors : List CIL.StaticDescriptor} {m result : Memory}
    {frame after : Frame} {size : Nat} {initLocals : Bool} {r : ManagedReference} (formed : m.WellFormed)
    (world : StaticWorldValid descriptors m) (h : allocateStack m frame size initLocals = .ok (r, after, result)) :
    StaticWorldValid descriptors result := by
  unfold allocateStack at h
  repeat' first
    | exact world
    | solve | exact write_preserves_static_world _ _ _ _ _ _
                  (allocateHome_preserves_static_world _ _ _ _ _ _ formed world (by assumption))
                  (checkedAt_ok (by assumption))
    | solve | exact allocateHome_preserves_static_world _ _ _ _ _ _ formed world (by assumption)
    | contradiction
    | cases h
    | split at h
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h

/-- `get_Context`: a read-only span of the 18 bytes of `contextBytes`, without writing caller memory, given the static
    data it reads. -/
def contextContract (descriptors : List CIL.StaticDescriptor) : MethodContract Unit Reference where
  args _ := []
  results r := [.bufferSpan ⟨.address r, 18, 1, false⟩]
  pre _ m := m.WellFormed ∧ StaticWorldValid descriptors m
  footprint _ := []
  post _ _ after r :=
    SpanView.validate ⟨.address r, 18, 1, false⟩ after = .ok () ∧
    CIL.Safety.read after r 18 1 = .ok contextBytes ∧
    StaticWorldValid descriptors after

/-- The arguments of a `WriteDigestInput` call and the bytes its spans hold. -/
structure DigestInputCall where
  input : SpanView
  base : Reference
  r : SpanView
  rAt : Reference
  rs : List (BitVec 8)
  p : SpanView
  pAt : Reference
  ps : List (BitVec 8)
  root : SpanView
  rootAt : Reference
  roots : List (BitVec 8)
  message : SpanView
  messageAt : Reference
  ms : List (BitVec 8)

/-- `WriteDigestInput(input, r, p, root, message)`: for a writable span of at least 120 bytes and read-only spans of
    `r`, `P`, `root` (20 bytes each) and the message (40 bytes) apart from it, writes `digestInputBytes` to its first
    120 bytes and nothing else, given the static data `get_Context` reads. -/
def writeDigestInputContract (descriptors : List CIL.StaticDescriptor) : MethodContract DigestInputCall Unit where
  args c := [.bufferSpan c.input, .bufferSpan c.r, .bufferSpan c.p, .bufferSpan c.root, .bufferSpan c.message]
  results _ := []
  pre c memory := memory.WellFormed ∧ StaticWorldValid descriptors memory ∧
    c.input.validate memory = .ok () ∧ c.input.width = 1 ∧ c.input.writable = true ∧
    c.input.reference = .address c.base ∧ 120 ≤ c.input.length ∧ access memory c.base 120 1 true = .ok () ∧
    Source memory c.r c.rAt 20 c.rs c.base 120 ∧ Source memory c.p c.pAt 20 c.ps c.base 120 ∧
    Source memory c.root c.rootAt 20 c.roots c.base 120 ∧ Source memory c.message c.messageAt 40 c.ms c.base 120
  footprint c := [(c.base, 1 * 120)]
  post c _ final _ := Contents final c.base 1 (digestInputBytes c.rs c.ps c.roots c.ms)

/-- `prove_write_digest_input holds callee body method contextHolds contextCallee fields` proves `holds :
    (writeDigestInputContract _).Holds Extracted.program callee` for the gate's extraction, where `callee` and `body`
    are bound to `WriteDigestInput`, `method` is its `Extracted` method, `contextCallee` is bound to the
    `get_Context` it calls, `fields` is that method's static fields and `contextHolds` names the proof of `get_Context`
    this emits. -/
syntax "prove_write_digest_input " ident ident ident ident ident ident ident : command

open Lean Elab Command in
set_option hygiene false in
set_option maxRecDepth 100000 in
elab_rules : command
  | `(prove_write_digest_input $holds $callee $body $method $contextHolds $contextCallee $fields) => do
    let methodLemma ← `(Lean.Parser.Tactic.simpLemma| $method:ident)
    elabCommand (← `(
      abbrev digestContextDescriptors : List CIL.StaticDescriptor := ($fields).map (·.2.descriptor)))
    elabCommand (← `(
      theorem $contextHolds : (contextContract digestContextDescriptors).Holds Extracted.program $contextCallee := by
          intro _ memory ⟨formed, world⟩
          cil_contract_steps []
          have valid18 := prefix_valid staticSpanValid (k := 18) (by decide)
          cil_contract_steps [valid18]
          refine ⟨Confined.of_memoryBelow (staticReference_preserves_memory_below _ _ _ _ staticResolved)
            (staticReference_nextIdentity_le _ _ _ _ staticResolved), staticRef, rfl, valid18, ?_, staticWorld⟩
          rw [read_slice_bytes_zero staticFormed staticRead 18 (by decide) (by decide)]
          congr 1
          decide +kernel))
    elabCommand (← `(
      bind_entry digestInputEntry (memory : Memory) (input r p root message : SpanView)
          (formed : memory.WellFormed) (valid : input.validate memory = .ok ()) (width : input.width = 1)
          (writable : input.writable = true)
          (rValid : r.validate memory = .ok ()) (rWidth : r.width = 1) (rReadOnly : r.writable = false)
          (pValid : p.validate memory = .ok ()) (pWidth : p.width = 1) (pReadOnly : p.writable = false)
          (oValid : root.validate memory = .ok ()) (oWidth : root.width = 1) (oReadOnly : root.writable = false)
          (mValid : message.validate memory = .ok ()) (mWidth : message.width = 1)
          (mReadOnly : message.writable = false) :=
        $body with [.bufferSpan input, .bufferSpan r, .bufferSpan p, .bufferSpan root, .bufferSpan message]
        from memory allocating formed simplifying [valid, width, writable, rValid, rWidth, rReadOnly, pValid, pWidth,
          pReadOnly, oValid, oWidth, oReadOnly, mValid, mWidth, mReadOnly]))
    elabCommand (← `(
      set_option maxHeartbeats 800000 in
      theorem write_digest_input_runs (memory : Memory) (input r p root message : SpanView)
          (base rb pb ob mb : Reference) (rs ps os ms : List (BitVec 8)) (formed : memory.WellFormed)
          (world : StaticWorldValid digestContextDescriptors memory)
          (valid : input.validate memory = .ok ()) (width : input.width = 1) (writable : input.writable = true)
          (address : input.reference = .address base) (fits : 120 ≤ input.length)
          (room : access memory base 120 1 true = .ok ())
          (rSource : Source memory r rb 20 rs base 120) (pSource : Source memory p pb 20 ps base 120)
          (oSource : Source memory root ob 20 os base 120) (mSource : Source memory message mb 40 ms base 120) :
          ∃ fuel final values, invoke Extracted.program fuel $callee
              [.bufferSpan input, .bufferSpan r, .bufferSpan p, .bufferSpan root, .bufferSpan message] memory =
              .ok (final, values) ∧ values = [] ∧
            Contents final base 1 (digestInputBytes rs ps os ms) ∧ Confined [(base, 1 * 120)] memory final := by
          obtain ⟨entered, enter⟩ := digestInputEntry.checked memory input r p root message formed valid width writable
            rSource.valid rSource.width rSource.readOnly pSource.valid pSource.width pSource.readOnly
            oSource.valid oSource.width oSource.readOnly mSource.valid mSource.width mSource.readOnly
          have setup := enter.setup
          obtain rfl : entered = memory := by
            simp [enterFrame, $methodLemma, makeLocals, makeParameterHomes, makeLocal, storeLocal,
              valid, width, writable, Value.hasUnspecified, checkedAt, Except.mapError, Bind.bind, Except.bind, Pure.pure,
              Except.pure, digestInputEntry.frame, rSource.valid, rSource.width, rSource.readOnly, pSource.valid, pSource.width,
              pSource.readOnly, oSource.valid, oSource.width, oSource.readOnly, mSource.valid, mSource.width,
              mSource.readOnly] at setup
            first | exact setup.2.symm | exact setup.symm
          have old : base.allocation < entered.nextIdentity := by
            obtain ⟨reference, length, w, mode⟩ := input
            simp only at address
            subst address
            exact formed.form_bound (SpanView.validate_reference_valid valid (by simp at fits; omega))
          have b0 : BufferAt 120 entered entered input base [] :=
            ⟨formed, valid, old, Contents.nil, fun _ => by simpa [Reference.element] using room, Confined.refl _ _, by simp⟩
          apply WP.exists_execution
          refine WP.enter (by rfl) (by
            simp [checkedValue, numericValue, valid, rSource.valid, pSource.valid, oSource.valid, mSource.valid, checkedAt,
              Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]) setup ?_
          have rLength : rs.length = 20 := read_length rSource.read
          obtain ⟨m1, w1, b1⟩ := b0.write rs (by omega) (by simp; omega)
          have w1' : write entered base rs 1 = .ok m1 := by simpa [Reference.element] using w1
          have copy1 := step_copy_home (body := $body) (pc := 2) (memory := entered)
            (frame := digestInputEntry.frame entered input r p root message)
            1 false input r 2 false [] rfl (by simp [loadLocal, rSource.valid, rSource.width, rSource.readOnly, checkedAt, Except.mapError, Bind.bind,
              Except.bind, Pure.pure, Except.pure])
          have copy1' : modelStep (some (.memory (.spanCopy 1 false))) $body 2
              (digestInputEntry.frame entered input r p root message) [.bufferSpan input, .spanHome 2] entered =
              .ok (.next 3 [] (digestInputEntry.frame entered input r p root message) m1) := by
            rw [copy1]
            simp [spanCopyInstruction, valid, width, writable, rSource.valid, rSource.width, rSource.readOnly,
              rSource.address, rSource.long, rSource.read, address, writeIndexed_eq, w1', show ¬ input.length < 20 by omega,
              checkedAt, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
          cil_contract_steps [copy1', digestInputEntry.frame, valid, width, writable, rSource.valid, rSource.width, rSource.readOnly]
          -- p at 20
          obtain ⟨pv1, pr1⟩ := pSource.at (by decide) formed b1.framed
          have pLength : ps.length = 20 := read_length pSource.read
          obtain ⟨m2, w2, b2⟩ := b1.write ps (by omega) (by simp; omega)
          obtain ⟨s2, cut2, sv2, sw2, swr2, sa2, sl2⟩ := SpanView.slice_bytes_from b1.valid address width writable 20 (by omega)
          have copy2 := copy_step (body := $body) (pc := 7) (frame := digestInputEntry.frame entered input r p root message)
            (slot := 3) rfl pv1 pSource.width pSource.readOnly pSource.address pSource.long (by decide) sv2 sw2 swr2 sa2
            (by omega) pr1 (by simpa [rLength] using w2)
          cil_contract_steps [copy2, cut2, b1.valid, digestInputEntry.frame, width, writable, show 20 ≤ input.length by omega]
          -- root at 40
          obtain ⟨ov2, or2⟩ := oSource.at (by decide) formed b2.framed
          have oLength : os.length = 20 := read_length oSource.read
          obtain ⟨m3, w3, b3⟩ := b2.write os (by omega) (by simp; omega)
          obtain ⟨s3, cut3, sv3, sw3, swr3, sa3, sl3⟩ := SpanView.slice_bytes_from b2.valid address width writable 40 (by omega)
          have copy3 := copy_step (body := $body) (pc := 12) (frame := digestInputEntry.frame entered input r p root message)
            (slot := 4) rfl ov2 oSource.width oSource.readOnly oSource.address oSource.long (by decide) sv3 sw3 swr3 sa3
            (by omega) or2 (by simpa [rLength, pLength] using w3)
          cil_contract_steps [copy3, cut3, b2.valid, digestInputEntry.frame, width, writable, show 40 ≤ input.length by omega]
          -- the frame bytes 0x00 and 18 at 60 and 61
          have item (m : Memory) (k : Nat) (inside : k < 120) (valid : input.validate m = .ok ())
              (target : access m (base.element 1 k) 1 1 true = .ok ()) : input.element m k = .ok (base.element 1 k) := by
            have made := access_reference_valid _ _ _ _ _ target
            simp [Reference.element] at made
            simp [SpanView.element, valid, address, width, show k < input.length by omega, Reference.element, made,
              Bind.bind, Except.bind]
          have at60 := b3.room (by simp; omega)
          obtain ⟨m4, w4, b4⟩ := b3.write [0#8] (by decide) (by simp; omega)
          simp only [List.length_append, rLength, pLength, oLength] at at60 w4
          have stored4 : write m3 (base.element 1 60) (numberBytes (0#32 : W32).toNat 1) 1 = .ok m4 := by
            simpa [numberBytes] using w4
          have acc60 : access m3 (base.element 1 60) 1 1 true = .ok () :=
            access_slice_zero b3.formed at60 1 (by decide) (by decide)
          cil_contract_steps [item m3 60 (by omega) b3.valid acc60, b3.valid, width, writable,
            show 60 < input.length by omega, step_stind_narrow_of_write .i1 stored4]
          have at61 := b4.room (by simp; omega)
          simp only [List.length_append, rLength, pLength, oLength] at at61
          have acc61 : access m4 (base.element 1 61) 1 1 true = .ok () :=
            access_slice_zero b4.formed at61 1 (by decide) (by decide)
          cil_contract_steps [item m4 61 (by omega) b4.valid acc61, b4.valid, width, writable,
            show 61 < input.length by omega]
          have world4 : StaticWorldValid digestContextDescriptors m4 :=
            world_after_write w4 (world_after_write w3 (world_after_write w2 (world_after_write w1 world)))
          cil_contract_call $contextHolds () [b4.formed, world4] with mc outc callc
          obtain ⟨cValid, cRead, cWorld⟩ := callc.post
          have bc := b4.across address (callc.wellFormed b4.formed) callc.framed
          obtain ⟨m5, w5, b5⟩ := bc.write [18#8] (by decide) (by simp; omega)
          simp only [List.length_append, rLength, pLength, oLength, List.length_singleton] at w5
          have stored5 : write mc (base.element 1 61) (numberBytes ((18#32 : W32).setWidth 8 |>.setWidth 32 : W32).toNat 1) 1
              = .ok m5 := by simpa [numberBytes] using w5
          cil_contract_steps [contextContract, cValid, step_stind_narrow_of_write .i1 stored5]
          have world5 : StaticWorldValid digestContextDescriptors m5 := world_after_write w5 cWorld
          cil_contract_call $contextHolds () [b5.formed, world5] with mc2 outc2 callc2
          obtain ⟨cValid2, cRead2, cWorld2⟩ := callc2.post
          have bc2 := b5.across address (callc2.wellFormed b5.formed) callc2.framed
          have contextLength : contextBytes.length = 18 := read_length cRead2
          obtain ⟨m6, w6, b6⟩ := bc2.write contextBytes (by omega) (by simp; omega)
          obtain ⟨s6, cut6, sv6, sw6, swr6, sa6, sl6⟩ := SpanView.slice_bytes_from bc2.valid address width writable 62 (by omega)
          let frame6 : Frame := { digestInputEntry.frame entered input r p root message with
            locals := [.span 1 false (some ⟨.address outc2, 18, 1, false⟩), .span 1 true (some input), .span 1 false (some r),
              .span 1 false (some p), .span 1 false (some root), .span 1 false (some message)] }
          have copy6 := copy_step (body := $body) (pc := 33) (frame := frame6) (slot := 0) rfl cValid2 rfl rfl rfl
            rfl (by simp) sv6 sw6 swr6 sa6 (by simp [sl6]; omega) cRead2 (by simpa [rLength, pLength, oLength] using w6)
          dsimp only [frame6, digestInputEntry.frame] at copy6
          cil_contract_steps [contextContract, cValid2, cut6, bc2.valid, width, writable, show 62 ≤ input.length by omega,
            copy6]
          -- message at 80
          obtain ⟨mv6, mr6⟩ := mSource.at (by decide) formed b6.framed
          have mLength : ms.length = 40 := read_length mSource.read
          obtain ⟨m7, w7, b7⟩ := b6.write ms (by omega) (by simp; omega)
          obtain ⟨s7, cut7, sv7, sw7, swr7, sa7, sl7⟩ := SpanView.slice_bytes_from b6.valid address width writable 80 (by omega)
          have copy7 := copy_step (body := $body) (pc := 38) (frame := frame6) (slot := 5) rfl mv6 mSource.width
            mSource.readOnly mSource.address mSource.long (by decide) sv7 sw7 swr7 sa7 (by simp [sl7]; omega) mr6
            (by simpa [rLength, pLength, oLength, contextLength] using w7)
          dsimp only [frame6, digestInputEntry.frame] at copy7
          cil_contract_steps [cut7, b6.valid, width, writable, show 80 ≤ input.length by omega, copy7]
          refine ⟨rfl, ?_, b7.framed⟩
          simpa [digestInputBytes, List.append_assoc] using b7.contents))
    elabCommand (← `(
      theorem $holds : (writeDigestInputContract digestContextDescriptors).Holds Extracted.program $callee := by
        rintro ⟨input, base, r, rb, rs, p, pb, ps, root, ob, os, message, mb, ms⟩ memory
          ⟨formed, world, valid, width, writable, address, fits, room, rSource, pSource, oSource, mSource⟩
        obtain ⟨fuel, final, values, ran, rfl, written, framed⟩ := write_digest_input_runs memory input r p root
          message base rb pb ob mb rs ps os ms formed world valid width writable address fits room rSource pSource
          oSource mSource
        exact MethodContract.Holds.intro final () ⟨fuel, ran⟩ framed written))

end LeanSphincsProof
