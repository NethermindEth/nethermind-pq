import CIL.Verification
import CIL.MethodIdentity
import CIL.StructuralLabels
import CIL.Safety.LoopScaffold
import CIL.Safety.LoopFrames
import CIL.Safety.SpanWrites
import CIL.Safety.LoopCallerFacts
import CIL.Safety.SpanViewLemmas
import CIL.Safety.SpanContents
import CIL.Safety.IndexedWriteLemmas
import CIL.Safety.StackAllocationLemmas
import Nethermind.PQ.Ethereum.LeanSphincs.Model

/-!
# Contracts of the helpers other methods call

A gate extracts its method together with the methods it calls, so a callee's proof is checked again in each gate that
calls it. The callee's contract is stated once here, and a command proves it against the gate's own extraction.
-/

open CIL.Safety
open CIL (W32 W64)
namespace LeanSphincsProof

/-- The arguments of a `Verify` call and the bytes its spans hold. -/
structure Verify.VerifyCall where
  publicKey : SpanView
  publicKeyAt : Reference
  pk : List (BitVec 8)
  message : SpanView
  messageAt : Reference
  m : List (BitVec 8)
  signature : SpanView
  signatureAt : Reference
  sig : List (BitVec 8)

/-- `WriteBigEndian(target, value, width)`: for a writable byte span at `base` with write authority over its first
    `width ≤ 8` bytes, writes `bigEndian value width width` there and changes no other caller byte. -/
def writeBigEndianContract : MethodContract (SpanView × Reference × W64 × W32) Unit where
  args := fun (view, _, v, n) => [.bufferSpan view, .scalar (.i64 v), .scalar (.i32 n)]
  results _ := []
  pre := fun (view, base, _, n) memory => memory.WellFormed ∧ view.validate memory = .ok () ∧
    view.width = 1 ∧ view.writable = true ∧ view.reference = .address base ∧ n.toNat ≤ 8 ∧
    n.toNat ≤ view.length ∧ Writable memory base 1 0 n.toNat
  footprint := fun (_, base, _, n) => [(base, 1 * n.toNat)]
  post := fun (_, base, v, n) _ final _ => Contents final base 1 (bigEndian v n.toNat n.toNat)

/-- The shift that selects byte `k` of a `width`-byte big-endian word, as the IL masks it. -/
theorem writeBigEndian_shift (n k : W32) (small : n.toNat ≤ 8) (lower : k.toNat < n.toNat) :
    (8 * (n - 1 - k) &&& 63#32).toNat % 64 = 8 * (n.toNat - 1 - k.toNat) := by
  have scaled : (8 * (n - 1 - k)).toNat = 8 * (n.toNat - 1 - k.toNat) := by bv_omega
  rw [BitVec.toNat_and, scaled, show (63#32).toNat = 2 ^ 6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- `prove_write_big_endian holds callee body` proves `holds : writeBigEndianContract.Holds Extracted.program callee`
    for the gate's extraction, where `bind_method` or `bind_callee` bound `callee` and `body` to `WriteBigEndian`. -/
syntax "prove_write_big_endian " ident ident ident : command

open Lean Elab Command in
set_option hygiene false in
elab_rules : command
  | `(prove_write_big_endian $holds $callee $body) => do
    elabCommand (← `(
      bind_entry wbeEntry (initial : Memory) (view : SpanView) (v : CIL.W64) (n : CIL.W32)
          (formed : initial.WellFormed) (valid : view.validate initial = .ok ())
          (width : view.width = 1) (writable : view.writable = true) := $body
        with [.bufferSpan view, .scalar (.i64 v), .scalar (.i32 n)] from initial
        allocating formed simplifying [valid, width, writable]))
    elabCommand (← `(bind_loop wbeLoop := $body))
    elabCommand (← `(
      private abbrev WbeState (initial : Memory) (view : SpanView) (base home : Reference) (n : CIL.W32) :=
        FrameState [(base, 1 * n.toNat)] initial [.word32, .span 1 true] CIL.W32
          (fun _ => [.bytes .word32 home, .span 1 true (some view)]) fun k => [some (.i32 k), none]))
    elabCommand (← `(
      bind_cutpoint wbeHeader (initial : Memory) (view : SpanView) (base home : Reference) (n : CIL.W32)
          (state : WbeState initial view base home n) :=
        $body at wbeLoop.latch matching (· matches .blt _)
        with wbeEntry.frame initial view home, [.scalar (.i32 n), .scalar (.i32 state.values)], state.memory))
    elabCommand (← `(
      private def wbeInvariant (initial : Memory) (view : SpanView) (base home : Reference) (v : CIL.W64) (n : CIL.W32)
          (state : WbeState initial view base home n) : Prop :=
        Filled state.memory base 1 (bigEndian v n.toNat state.values.toNat) (n.toNat - state.values.toNat) ∧
          state.values.toNat ≤ n.toNat))
    elabCommand (← `(
      private theorem wbeCorrect (initial : Memory) (view : SpanView) (base : Reference) (v : CIL.W64) (n : CIL.W32)
          (formed : initial.WellFormed) (valid : view.validate initial = .ok ())
          (width : view.width = 1) (writable : view.writable = true) (address : view.reference = .address base)
          (small : n.toNat ≤ 8) (fits : n.toNat ≤ view.length) (room : Writable initial base 1 0 n.toNat) :
          ∃ fuel final, invoke Extracted.program fuel $callee
              [.bufferSpan view, .scalar (.i64 v), .scalar (.i32 n)] initial = .ok (final, []) ∧
            Contents final base 1 (bigEndian v n.toNat n.toNat) ∧
            Confined [(base, 1 * n.toNat)] initial final := by
        obtain ⟨home, entered, enter⟩ := wbeEntry.checked initial view v n formed valid width writable
        have old : 0 < n.toNat → base.allocation < initial.nextIdentity := fun positive => by
          obtain ⟨reference, length, w, mode⟩ := view
          simp only at address
          subst address
          exact formed.form_bound (SpanView.validate_reference_valid valid (by simp at fits; omega))
        refine invoke_loop_induction $(mkIdent (callee.getId ++ `found)) ?_ enter.setup
          (wbeHeader initial view base home n) (wbeInvariant initial view base home v n)
          (fun s => n.toNat - s.values.toNat) (fun start => ?_) ?_
        · cil_checked_side [valid]
        · cil_loop_recurse start 0
          case invariant => exact ⟨by simpa [bigEndian] using Filled.start room, by simp⟩
        rintro ⟨k, m, frame⟩ ⟨filled, bounded⟩ recurse
        dsimp only at filled bounded
        by_cases exit : k.toNat = n.toNat
        · obtain rfl : k = n := BitVec.eq_of_toNat_eq exit
          have stays : ¬ k.toInt < k.toInt := Int.lt_irrefl _
          cil_loop_finish [stays]
          by_cases empty : k.toNat = 0
          · simp only [bigEndian, empty, List.range_zero, List.map_nil]; exact Contents.nil
          · exact filled.1.after_below exitBelow (old (by omega))
        · have lower : k.toNat < n.toNat := by omega
          obtain ⟨m1, target, stored, pushed⟩ := filled.write_next (by omega) (bigEndianByte v n.toNat k.toNat)
          simp only [bigEndian, List.length_map, List.length_range] at target stored
          have frame1 := frame.write_element stored (List.mem_singleton_self _) lower (old (by omega))
          have current := frame.caller_valid formed valid
          have item : view.element m k.toNat = .ok (base.element 1 k.toNat) := by
            have made := access_reference_valid _ _ _ _ _ target
            simp only [Reference.element, Nat.one_mul] at made
            simp [SpanView.element, current, address, width, show k.toNat < view.length by omega,
              Reference.element, made, Bind.bind, Except.bind]
          have stored' : write m (base.element 1 k.toNat) (numberBytes (BitVec.setWidth 32
              (BitVec.setWidth 8 (v >>> ((8 * (n - 1 - k) &&& 63#32).toNat % 64)))).toNat 1) 1 = .ok m1 := by
            rw [writeBigEndian_shift n k small lower]
            have narrow : ∀ x : Nat, x % 256 % 4294967296 = x % 256 := fun x => Nat.mod_eq_of_lt (by omega)
            simpa [bigEndianByte, BitVec.toNat_setWidth, narrow] using stored
          cil_loop_recurse recurse (k + 1) [int_lt (by omega) lower, item, width, writable,
            show k.toNat < view.length by omega, step_stind_narrow_of_write .i1 stored']
          all_goals simp only [wbeInvariant, toNat_succ lower]
          case invariant =>
            rw [show n.toNat - (k.toNat + 1) = n.toNat - k.toNat - 1 by omega]
            refine ⟨?_, by omega⟩
            simpa [bigEndian, List.range_succ] using pushed.after_below storedBelow (old (by omega))
          case measure => omega))
    elabCommand (← `(
      theorem $holds : writeBigEndianContract.Holds Extracted.program $callee := by
        rintro ⟨view, base, v, n⟩ initial ⟨formed, valid, width, writable, address, small, fits, room⟩
        obtain ⟨fuel, final, ran, contents, framed⟩ :=
          wbeCorrect initial view base v n formed valid width writable address small fits room
        exact MethodContract.Holds.intro final () ⟨fuel, ran⟩ framed contents))

/-- A callee that fills the next `ys.length` elements, confined to them, extends the prefix. -/
theorem Filled.call_bytes {m after : Memory} {base : Reference} {xs ys : List (BitVec 8)} {room : Nat}
    (filled : Filled m base 1 xs (ys.length + room)) (formed : m.WellFormed)
    (framed : Confined [(base.element 1 xs.length, 1 * ys.length)] m after)
    (written : Contents after (base.element 1 xs.length) 1 ys) :
    Filled after base 1 (xs ++ ys) room := by
  have apart : ∀ entry ∈ [(base.element 1 xs.length, 1 * ys.length)], Apart base (1 * xs.length) entry := by
    intro entry found
    simp only [List.mem_singleton] at found
    subst found
    simpa using base.element_run_apart 1 (first := 0) (left := xs.length) (second := xs.length)
      (right := ys.length) (Or.inl (by omega))
  refine ⟨Contents.append.mpr ⟨filled.1.after_confined framed formed apart, written⟩, ?_⟩
  have := (Writable.append.mp (filled.2.after_confined framed formed)).2
  simpa using this

/-- The next `count` elements of a buffer with that much room are writable from their own base. -/
theorem Filled.writable_next {m : Memory} {base : Reference} {xs : List (BitVec 8)} {count room : Nat}
    (filled : Filled m base 1 xs (count + room)) : Writable m (base.element 1 xs.length) 1 0 count := by
  intro i bound
  have := (Writable.append.mp filled.2).1 i bound
  simpa [Reference.element_element] using this

/-- Slicing a writable byte span at an address from `s` to its end. -/
theorem SpanView.slice_bytes_from {m : Memory} {view : SpanView} {base : Reference} (valid : view.validate m = .ok ())
    (address : view.reference = .address base) (width : view.width = 1) (writable : view.writable = true)
    (s : Nat) (inside : s ≤ view.length) :
    ∃ result, view.slice m s (view.length - s) = .ok result ∧ result.validate m = .ok () ∧ result.width = 1 ∧
      result.writable = true ∧ result.reference = .address (base.element 1 s) ∧ result.length = view.length - s := by
  obtain ⟨result, cut, length, w, wr⟩ := SpanView.slice_succeeds view m s (view.length - s) valid (by omega)
  refine ⟨result, cut, SpanView.slice_valid _ _ _ _ _ cut, by rw [w, width], by rw [wr, writable], ?_, length⟩
  rw [SpanView.slice_reference _ _ _ _ _ _ address cut, width]
  simp [Reference.element]

/-- A byte store of `(byte)x` writes the low byte of `x`. -/
theorem write_narrowed {m after : Memory} {target : Reference} (x : CIL.W32)
    (stored : write m target (numberBytes (x.setWidth 8 : BitVec (8 * 1)).toNat 1) 1 = .ok after) :
    write m target (numberBytes ((x.setWidth 8).setWidth 32 : CIL.W32).toNat 1) 1 = .ok after := by
  have narrow : ∀ y : Nat, y % 256 % 4294967296 = y % 256 := fun y => Nat.mod_eq_of_lt (by omega)
  simpa [BitVec.toNat_setWidth, narrow] using stored

/-- Where `WriteAddress` stands after writing `xs`: the address span is still valid and its first
    `xs.length` bytes hold `xs`, the rest writable, with only the 22 bytes changed. -/
structure AddressAt (entered m : Memory) (view : SpanView) (base : Reference) (xs : List (BitVec 8)) : Prop where
  formed : m.WellFormed
  valid : view.validate m = .ok ()
  old : base.allocation < m.nextIdentity
  filled : Filled m base 1 xs (22 - xs.length)
  framed : Confined [(base, 1 * 22)] entered m
  short : xs.length ≤ 22

theorem within_address {base : Reference} {s k : Nat} (fits : s + k ≤ 22) :
    ∀ entry ∈ [(base.element 1 s, 1 * k)], ∃ outer ∈ [(base, 1 * 22)], Within entry outer := by
  intro entry found
  simp only [List.mem_singleton] at found
  subst found
  exact ⟨_, List.mem_singleton_self _, by simp [Within, Reference.element]; omega⟩

theorem AddressAt.start {m : Memory} {view : SpanView} {base : Reference} (formed : m.WellFormed)
    (valid : view.validate m = .ok ()) (old : base.allocation < m.nextIdentity) (room : Writable m base 1 0 22) :
    AddressAt m m view base [] :=
  ⟨formed, valid, old, Filled.start room, Confined.refl _ _, by simp⟩

/-- Storing the next byte through the span's element reference. -/
theorem AddressAt.write {entered m : Memory} {view : SpanView} {base : Reference} {xs : List (BitVec 8)}
    (at_ : AddressAt entered m view base xs) (address : view.reference = .address base) (width : view.width = 1)
    (fits : 22 ≤ view.length) (more : xs.length < 22) (x : BitVec 8) :
    ∃ after, view.element m xs.length = .ok (base.element 1 xs.length) ∧
      write m (base.element 1 xs.length) (numberBytes x.toNat 1) 1 = .ok after ∧
      AddressAt entered after view base (xs ++ [x]) := by
  obtain ⟨after, target, stored, pushed⟩ := at_.filled.write_next (by omega) x
  refine ⟨after, ?_, stored, ⟨write_preserves_wellFormed _ _ _ _ _ at_.formed stored, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have made := access_reference_valid _ _ _ _ _ target
    simp [Reference.element] at made
    simp [SpanView.element, at_.valid, address, width, show xs.length < view.length by omega,
      Reference.element, made, Bind.bind, Except.bind]
  · rw [SpanView.validate_congr view after m (write_allocations _ _ _ _ _ stored)]; exact at_.valid
  · rw [(write_views_nextIdentity stored).2]; exact at_.old
  · simpa [Nat.sub_sub] using pushed
  · exact at_.framed.trans ((Confined.write stored (List.mem_singleton_self _)).widen_within
      (by simpa using within_address (base := base) (s := xs.length) (k := 1) (by omega)))
  · simp; omega

/-- A call that fills the next `ys.length` bytes, confined to them. -/
theorem AddressAt.call {entered m after : Memory} {view : SpanView} {base : Reference} {xs ys : List (BitVec 8)}
    (at_ : AddressAt entered m view base xs) (address : view.reference = .address base)
    (fits : xs.length + ys.length ≤ 22) (formed : after.WellFormed)
    (framed : Confined [(base.element 1 xs.length, 1 * ys.length)] m after)
    (written : Contents after (base.element 1 xs.length) 1 ys) :
    AddressAt entered after view base (xs ++ ys) := by
  refine ⟨formed, ?_, Nat.lt_of_lt_of_le at_.old framed.grows, ?_,
    at_.framed.trans (framed.widen_within (within_address fits)), by simp; omega⟩
  · simpa only [SpanView.validate, liveAllocation, address, framed.allocations _ at_.old] using at_.valid
  · have filled : Filled m base 1 xs (ys.length + (22 - xs.length - ys.length)) := by
      have := at_.filled; rwa [show 22 - xs.length = ys.length + (22 - xs.length - ys.length) by omega] at this
    simpa [Nat.sub_sub] using Filled.call_bytes filled at_.formed framed written

/-- `WriteBigEndian`'s precondition on the suffix slice from the next byte. -/
theorem AddressAt.pre {entered m : Memory} {view sliced : SpanView} {base : Reference} {xs : List (BitVec 8)}
    (at_ : AddressAt entered m view base xs) (v : CIL.W64) (n : CIL.W32) (small : n.toNat ≤ 8) (fits : xs.length + n.toNat ≤ 22)
    (valid : sliced.validate m = .ok ()) (width : sliced.width = 1) (writable : sliced.writable = true)
    (address : sliced.reference = .address (base.element 1 xs.length)) (long : n.toNat ≤ sliced.length) :
    writeBigEndianContract.pre (sliced, base.element 1 xs.length, v, n) m := by
  refine ⟨at_.formed, valid, width, writable, address, small, long, Filled.writable_next (room := 22 - xs.length - n.toNat) ?_⟩
  have := at_.filled; rwa [show 22 - xs.length = n.toNat + (22 - xs.length - n.toNat) by omega] at this

/-- `WriteAddress(address, layer, tree, type, keyPair, word2, word3)`: for a writable byte span at `base` with write
    authority over its first 22 bytes, writes `addressBytes` there and changes no other caller byte. -/
def writeAddressContract : MethodContract (SpanView × Reference × CIL.W32 × CIL.W64 × CIL.W32 × CIL.W32 × CIL.W32 × CIL.W32) Unit where
  args := fun (view, _, layer, tree, type, keyPair, word2, word3) =>
    [.bufferSpan view, .scalar (.i32 layer), .scalar (.i64 tree), .scalar (.i32 type), .scalar (.i32 keyPair),
      .scalar (.i32 word2), .scalar (.i32 word3)]
  results _ := []
  pre := fun (view, base, _) memory => memory.WellFormed ∧ view.validate memory = .ok () ∧
    view.width = 1 ∧ view.writable = true ∧ view.reference = .address base ∧ 22 ≤ view.length ∧
    Writable memory base 1 0 22
  footprint := fun (_, base, _) => [(base, 1 * 22)]
  post := fun (_, base, layer, tree, type, keyPair, word2, word3) _ final _ =>
    Contents final base 1 (addressBytes layer tree type keyPair word2 word3)

/-- `prove_write_address holds callee body wbeHolds method` proves
    `holds : writeAddressContract.Holds Extracted.program callee` for the gate's extraction, where `callee` and `body`
    are bound to `WriteAddress`, `method` is its `Extracted` method and `wbeHolds` proves `writeBigEndianContract`
    for the `WriteBigEndian` it calls. -/
syntax "prove_write_address " ident ident ident ident ident : command

open Lean Elab Command in
set_option hygiene false in
elab_rules : command
  | `(prove_write_address $holds $callee $body $wbeHolds $method) => do
    let methodLemma ← `(Lean.Parser.Tactic.simpLemma| $method:ident)
    elabCommand (← `(
      bind_entry waEntry (memory : Memory) (view : SpanView) (layer : CIL.W32) (tree : CIL.W64) (type keyPair word2 word3 : CIL.W32)
          (formed : memory.WellFormed) (valid : view.validate memory = .ok ())
          (width : view.width = 1) (writable : view.writable = true) :=
        $body with [.bufferSpan view, .scalar (.i32 layer), .scalar (.i64 tree), .scalar (.i32 type),
          .scalar (.i32 keyPair), .scalar (.i32 word2), .scalar (.i32 word3)] from memory
        allocating formed simplifying [valid, width, writable]))
    elabCommand (← `(
      theorem $holds : writeAddressContract.Holds Extracted.program $callee := by
        rintro ⟨view, base, layer, tree, type, keyPair, word2, word3⟩ memory
          ⟨formed, valid, width, writable, address, fits, room⟩
        obtain ⟨entered, enter⟩ := waEntry.checked memory view layer tree type keyPair word2 word3 formed valid width writable
        have old : base.allocation < memory.nextIdentity := by
          obtain ⟨reference, length, w, mode⟩ := view
          simp only at address
          subst address
          exact formed.form_bound (SpanView.validate_reference_valid valid (by simp at fits; omega))
        have setup := enter.setup
        obtain rfl : entered = memory := by
          simp [enterFrame, $methodLemma, makeLocals, makeParameterHomes, makeLocal, storeLocal,
            valid, width, writable, Value.hasUnspecified, checkedAt, Except.mapError, Bind.bind, Except.bind, Pure.pure,
            Except.pure, waEntry.frame] at setup
          first | exact setup.2.symm | exact setup.symm
        refine WP.enter (by rfl) (by
          simp [writeAddressContract, checkedValue, numericValue, valid, checkedAt, Except.mapError,
            Bind.bind, Except.bind, Pure.pure, Except.pure]) setup ?_
        have found := $(mkIdent (callee.getId ++ `found))
        have a0 := AddressAt.start formed valid old room
        obtain ⟨m1, item1, stored1, a1⟩ := a0.write address width fits (by simp) (layer.setWidth 8)
        simp only [List.nil_append, List.length_nil] at item1 stored1 a1
        cil_contract_steps [found, waEntry.frame, show 0 < view.length by omega, valid, width, writable, item1,
          step_stind_narrow_of_write .i1 (write_narrowed _ stored1)]
        obtain ⟨s1, cut1, sv1, sw1, swr1, sa1, sl1⟩ := SpanView.slice_bytes_from a1.valid address width writable 1 (by omega)
        cil_contract_steps [found, show 1 ≤ view.length by omega, a1.valid, width, writable, cut1]
        have pre1 : writeBigEndianContract.pre (s1, base.element 1 1, tree, 8#32) m1 := by
          simpa using a1.pre tree 8#32 (by decide) (by simp) sv1 sw1 swr1 (by simpa using sa1) (by simp [sl1]; omega)
        cil_contract_call $wbeHolds (s1, base.element 1 1, tree, 8#32) [pre1, sv1] with m2 out2 call2
        have a2 := a1.call address (ys := bigEndian tree 8 8) (by simp [bigEndian]) (call2.wellFormed a1.formed)
          (by simpa [writeBigEndianContract, bigEndian] using call2.framed) (by simpa [writeBigEndianContract] using call2.post)
        have len2 : ([layer.setWidth 8] ++ bigEndian tree 8 8).length = 9 := by simp [bigEndian]
        obtain ⟨m3, item3, stored3, a3⟩ := a2.write address width fits (by omega) (type.setWidth 8)
        rw [len2] at item3 stored3
        cil_contract_steps [found, writeBigEndianContract, show 9 < view.length by omega, a2.valid, width, writable, item3,
          step_stind_narrow_of_write .i1 (write_narrowed _ stored3)]
        obtain ⟨s4, cut4, sv4, sw4, swr4, sa4, sl4⟩ := SpanView.slice_bytes_from a3.valid address width writable 10 (by omega)
        cil_contract_steps [found, show 10 ≤ view.length by omega, a3.valid, width, writable, cut4]
        have pre4 : writeBigEndianContract.pre (s4, base.element 1 10, BitVec.setWidth 64 keyPair, 4#32) m3 := by
          have := a3.pre (BitVec.setWidth 64 keyPair) 4#32 (by decide) (by simp [bigEndian]) sv4 sw4 swr4
            (by simpa [bigEndian] using sa4) (by simp [sl4]; omega)
          simpa [bigEndian] using this
        cil_contract_call $wbeHolds (s4, base.element 1 10, BitVec.setWidth 64 keyPair, 4#32) [pre4, sv4]
          with m5 out5 call5
        have a5 := a3.call address (ys := bigEndian (BitVec.setWidth 64 keyPair) 4 4) (by simp [bigEndian])
          (call5.wellFormed a3.formed) (by simpa [writeBigEndianContract, bigEndian] using call5.framed)
          (by simpa [writeBigEndianContract, bigEndian] using call5.post)
        obtain ⟨s6, cut6, sv6, sw6, swr6, sa6, sl6⟩ :=
          SpanView.slice_bytes_from a5.valid address width writable 14 (by omega)
        cil_contract_steps [found, writeBigEndianContract, show 14 ≤ view.length by omega, a5.valid, width, writable, cut6]
        have pre6 : writeBigEndianContract.pre (s6, base.element 1 14, BitVec.setWidth 64 word2, 4#32) m5 := by
          have := a5.pre (BitVec.setWidth 64 word2) 4#32 (by decide) (by simp [bigEndian]) sv6 sw6 swr6
            (by simpa [bigEndian] using sa6) (by simp [sl6]; omega)
          simpa [bigEndian] using this
        cil_contract_call $wbeHolds (s6, base.element 1 14, BitVec.setWidth 64 word2, 4#32) [pre6, sv6]
          with m7 out7 call7
        have a7 := a5.call address (ys := bigEndian (BitVec.setWidth 64 word2) 4 4) (by simp [bigEndian])
          (call7.wellFormed a5.formed) (by simpa [writeBigEndianContract, bigEndian] using call7.framed)
          (by simpa [writeBigEndianContract, bigEndian] using call7.post)
        obtain ⟨s8, cut8, sv8, sw8, swr8, sa8, sl8⟩ :=
          SpanView.slice_bytes_from a7.valid address width writable 18 (by omega)
        cil_contract_steps [found, writeBigEndianContract, show 18 ≤ view.length by omega, a7.valid, width, writable, cut8]
        have pre8 : writeBigEndianContract.pre (s8, base.element 1 18, BitVec.setWidth 64 word3, 4#32) m7 := by
          have := a7.pre (BitVec.setWidth 64 word3) 4#32 (by decide) (by simp [bigEndian]) sv8 sw8 swr8
            (by simpa [bigEndian] using sa8) (by simp [sl8]; omega)
          simpa [bigEndian] using this
        cil_contract_call $wbeHolds (s8, base.element 1 18, BitVec.setWidth 64 word3, 4#32) [pre8, sv8]
          with m9 out9 call9
        have a9 := a7.call address (ys := bigEndian (BitVec.setWidth 64 word3) 4 4) (by simp [bigEndian])
          (call9.wellFormed a7.formed) (by simpa [writeBigEndianContract, bigEndian] using call9.framed)
          (by simpa [writeBigEndianContract, bigEndian] using call9.post)
        cil_contract_steps [found, writeBigEndianContract]
        refine ⟨a9.framed, (), rfl, ?_⟩
        simpa [writeAddressContract, addressBytes, List.append_assoc] using a9.filled.1))

/-- Bytes are their own one-byte elements. -/
theorem elementBytes_one (ys : List (BitVec 8)) : elementBytes 1 (ys : List (BitVec (8 * 1))) = ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [elementBytes_cons, ih]
    simp [numberBytes]

/-- A byte buffer of `size` bytes at `base` whose first `xs.length` bytes hold `xs`, the rest writable. -/
structure BufferAt (size : Nat) (entered m : Memory) (view : SpanView) (base : Reference) (xs : List (BitVec 8)) :
    Prop where
  formed : m.WellFormed
  valid : view.validate m = .ok ()
  old : base.allocation < m.nextIdentity
  contents : Contents m base 1 xs
  room : xs.length < size → access m (base.element 1 xs.length) (size - xs.length) 1 true = .ok ()
  framed : Confined [(base, 1 * size)] entered m
  short : xs.length ≤ size

/-- Writing the next bytes of a buffer extends what it holds. -/
theorem BufferAt.write {size : Nat} {entered m : Memory} {view : SpanView} {base : Reference}
    {xs : List (BitVec 8)} (buffer : BufferAt size entered m view base xs)
    (ys : List (BitVec 8)) (nonempty : 0 < ys.length) (fits : xs.length + ys.length ≤ size) :
    ∃ after, write m (base.element 1 xs.length) ys 1 = .ok after ∧ BufferAt size entered after view base (xs ++ ys) := by
  have whole := buffer.room (by omega)
  have ready := access_slice_zero buffer.formed whole ys.length nonempty (by omega)
  obtain ⟨after, written⟩ := write_succeeds ready
  have formed := write_preserves_wellFormed _ _ _ _ _ buffer.formed written
  refine ⟨after, written, formed, ?_, ?_, ?_, ?_, ?_, by simp; omega⟩
  · rw [SpanView.validate_congr view after m (write_allocations _ _ _ _ _ written)]; exact buffer.valid
  · rw [(write_views_nextIdentity written).2]; exact buffer.old
  · refine Contents.append.mpr ⟨buffer.contents.after_write_apart written ?_, ?_⟩
    · simpa using base.element_run_apart 1 (first := 0) (left := xs.length) (second := xs.length)
        (right := ys.length) (Or.inl (by omega))
    · exact Contents.of_read formed (by decide) (by simpa [elementBytes_one] using write_readback _ _ _ _ _ written)
  · intro more
    have rest := access_slice buffer.formed whole ys.length (size - xs.length - ys.length) (by simp at more; omega)
      (by omega)
    obtain ⟨_, ready'⟩ := access_requirements rest
    simpa [Reference.element, Nat.add_assoc, Nat.sub_sub] using (ready'.after_write written).access
  · exact buffer.framed.trans ((Confined.write written (List.mem_singleton_self _)).widen_within (by
      intro entry found
      simp only [List.mem_singleton] at found
      subst found
      exact ⟨_, List.mem_singleton_self _, by simp [Within, Reference.element]; omega⟩))

/-- `CopyTo` from a span held in a local slot, as the copy of the span the slot holds. -/
theorem step_copy_home {body : CIL.Method} {pc : Nat} {frame : Frame} {memory : Memory} (width : Nat) (tryCopy : Bool)
    (dst src : SpanView) (slot : Nat) (writable : Bool) (rest : List Value)
    (found : frame.locals[slot]? = some (.span width writable (some src)))
    (load : loadLocal memory (.span width writable (some src)) = .ok (.bufferSpan src)) :
    modelStep (some (.memory (.spanCopy width tryCopy))) body pc frame (.bufferSpan dst :: .spanHome slot :: rest)
      memory = (do
        let (result, values) ← spanCopyInstruction width tryCopy (.bufferSpan dst :: .bufferSpan src :: rest) memory
        return .next (pc + 1) values frame result) := by
  rw [modelStep_memory]
  simp [unspecifiedOperands, viewOperandCount, viewOperands, spanView, found, load, CIL.MemoryOp.argumentCount,
    Value.hasUnspecified, staticInstruction, memoryInstruction, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- Each byte of a range apart from a footprint lies outside it. -/
theorem Apart.outside {src base : Reference} {n w : Nat} (apart : Apart src n (base, w)) :
    ∀ i < n, Outside [(base, w)] src.allocation (src.offset + i) := by
  intro i bound entry found
  simp only [List.mem_singleton] at found
  subst found
  simp only [Apart] at apart
  rcases apart with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (by simp; omega))
  · exact Or.inr (Or.inr (by simp; omega))

/-- A read-only byte span of `length` bytes at `src` holding `bytes`, apart from the `size` output bytes at `out`. -/
structure Source (memory : Memory) (view : SpanView) (src : Reference) (length : Nat) (bytes : List (BitVec 8))
    (out : Reference) (size : Nat) : Prop where
  valid : view.validate memory = .ok ()
  width : view.width = 1
  readOnly : view.writable = false
  address : view.reference = .address src
  long : view.length = length
  read : read memory src length 1 = .ok bytes
  apart : Apart src length (out, 1 * size)

/-- A read returns as many bytes as it reads. -/
theorem read_length {m : Memory} {r : Reference} {n a : Nat} {bytes : List (BitVec 8)}
    (h : CIL.Safety.read m r n a = .ok bytes) : bytes.length = n := by
  unfold CIL.Safety.read at h
  cases hacc : access m r n a false <;> simp only [hacc, Bind.bind, Except.bind] at h
  · cases h
  · split at h
    · simp only [Pure.pure, Except.pure, Except.ok.injEq] at h; subst h; simp
    · cases h

/-- A write keeps the static world valid. -/
theorem world_after_write {descriptors : List CIL.StaticDescriptor} {m result : Memory} {r : Reference}
    {bytes : List (BitVec 8)} (written : write m r bytes 1 = .ok result) (world : StaticWorldValid descriptors m) :
    StaticWorldValid descriptors result :=
  (write_preserves_immutable _ _ _ _ _ written).world descriptors world (write_staticBindings written)

/-- A call that changes no memory older than it keeps the buffer. -/
theorem BufferAt.across {size : Nat} {entered m after : Memory} {view : SpanView} {base : Reference}
    {xs : List (BitVec 8)} (buffer : BufferAt size entered m view base xs) (address : view.reference = .address base)
    (formed : after.WellFormed) (framed : Confined [] m after) : BufferAt size entered after view base xs := by
  refine ⟨formed, ?_, Nat.lt_of_lt_of_le buffer.old framed.grows,
    buffer.contents.after_confined framed buffer.formed (by simp), fun more => ?_,
    buffer.framed.trans (framed.widen (by simp)), buffer.short⟩
  · have valid := buffer.valid
    simpa only [SpanView.validate, liveAllocation, address, framed.allocations _ buffer.old] using valid
  · rw [framed.access_write _ (by simpa [Reference.element] using buffer.old)]; exact buffer.room more

/-- `CopyTo` of a byte span held in a local slot into a writable byte span writes the source bytes. -/
theorem copy_step {body : CIL.Method} {pc : Nat} {frame : Frame} {m after : Memory} {dst src : SpanView} {slot : Nat}
    {target s : Reference} {n : Nat} {bytes : List (BitVec 8)} {mode : Bool}
    (found : frame.locals[slot]? = some (.span 1 mode (some src)))
    (srcValid : src.validate m = .ok ()) (srcWidth : src.width = 1) (srcReadOnly : src.writable = mode)
    (srcAddress : src.reference = .address s) (length : src.length = n) (positive : 0 < n)
    (dstValid : dst.validate m = .ok ()) (dstWidth : dst.width = 1) (dstWritable : dst.writable = true)
    (dstAddress : dst.reference = .address target) (room : n ≤ dst.length)
    (loaded : read m s n 1 = .ok bytes) (written : write m target bytes 1 = .ok after) :
    modelStep (some (.memory (.spanCopy 1 false))) body pc frame [.bufferSpan dst, .spanHome slot] m =
      .ok (.next (pc + 1) [] frame after) := by
  rw [step_copy_home 1 false dst src slot mode [] found (by
    simp [loadLocal, srcValid, srcWidth, srcReadOnly, checkedAt, Except.mapError, Bind.bind, Except.bind, Pure.pure,
      Except.pure])]
  simp [spanCopyInstruction, srcValid, srcWidth, srcAddress, length, dstValid, dstWidth, dstWritable,
    dstAddress, loaded, writeIndexed_eq, written, show ¬ dst.length < n by omega, show n ≠ 0 by omega,
    checkedAt, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- A source is still valid and holds its bytes after writes confined to the output. -/
theorem Source.at {entered m : Memory} {view : SpanView} {src base : Reference} {n size : Nat}
    {bytes : List (BitVec 8)} (source : Source entered view src n bytes base size) (positive : 0 < n)
    (formed : entered.WellFormed) (framed : Confined [(base, 1 * size)] entered m) :
    view.validate m = .ok () ∧ CIL.Safety.read m src n 1 = .ok bytes := by
  have old : src.allocation < entered.nextIdentity := by
    have valid := source.valid
    obtain ⟨reference, length, w, mode⟩ := view
    have address := source.address
    have long := source.long
    simp only at address long
    subst address
    exact formed.form_bound (SpanView.validate_reference_valid valid (by omega))
  constructor
  · have valid := source.valid
    simpa only [SpanView.validate, liveAllocation, source.address, framed.allocations _ old] using valid
  · rw [framed.read_eq src old n 1 (Apart.outside source.apart)]; exact source.read

/-- A prefix of a valid read-only byte span is valid. -/
theorem prefix_valid {m : Memory} {ref : Reference} {n k : Nat}
    (valid : (⟨.address ref, n, 1, false⟩ : SpanView).validate m = .ok ()) (le : k ≤ n) :
    (⟨.address ref, k, 1, false⟩ : SpanView).validate m = .ok () := by
  obtain ⟨result, cut, len, w, wr⟩ := SpanView.slice_succeeds _ m 0 k valid (by simp; omega)
  have v := SpanView.slice_valid _ _ _ _ _ cut
  have reference := SpanView.slice_reference _ _ _ _ _ ref rfl cut
  obtain ⟨r, l, w', wr'⟩ := result
  simp only at len w wr reference
  subst len w wr reference
  simpa using v

/-- `localloc` of `size` bytes succeeds within the stack limit, giving a fresh zeroed allocation the method may
    write. -/
theorem allocate_stack {m : Memory} {frame : Frame} {size : Nat} (formed : m.WellFormed) (positive : 0 < size)
    (small : size ≤ 4096) (stack : frame.stackBytes + stackReservation size ≤ m.stackLimit)
    (max : m.stackLimit ≤ maxDynamicStack) :
    ∃ r result, allocateStack m frame size true = .ok (.address r,
      { frame with owned := r.allocation :: frame.owned, stackBytes := frame.stackBytes + stackReservation size },
      result) ∧ result.WellFormed ∧ r.allocation = m.nextIdentity ∧ r.offset = 0 ∧
      MemoryBelow m.nextIdentity m result ∧ r.allocation < result.nextIdentity ∧
      access result r size 1 true = .ok () := by
  obtain ⟨r, a, home⟩ := allocateHome_succeeds m frame.activation size formed
    (by simp [nativeLimit]; omega) (by decide : 0 < stackAlignment)
  have ready := allocateHome_write_access _ _ _ _ _ home
  have offset : r.offset = 0 := by
    unfold allocateHome at home
    cases ha : allocate m ⟨.frame frame.activation, ⟨size, stackAlignment, []⟩, true, [size]⟩ <;>
      simp only [ha, checkedAt, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure] at home
    · cases home
    · cases home; rfl
  have aligned : AccessRequirements a r (List.replicate size (0 : BitVec 8)).length stackAlignment true
      ⟨.frame frame.activation, ⟨size, stackAlignment, []⟩, true, [size]⟩ := by
    simpa using { ready with aligned := ⟨by decide, by simp, by simp [offset]⟩ }
  obtain ⟨result, written⟩ := write_succeeds aligned.access
  have fresh := allocateHome_fresh _ _ _ _ _ home
  refine ⟨r, result, ?_, write_preserves_wellFormed _ _ _ _ _ (allocateHome_preserves_wellFormed _ _ _ _ _ formed home)
    written, fresh.2.1, offset, (allocateHome_preserves_caller_memory _ _ _ _ _ home).trans
    (write_preserves_memory_below _ _ _ _ _ _ (Nat.le_of_eq fresh.2.1.symm) written), ?_, write_preserves_access written ready.access⟩
  · unfold allocateStack
    simp [home, checkedAt, Except.mapError, show ¬ size ≥ nativeLimit by simp [nativeLimit]; omega,
      show ¬ m.stackLimit > maxDynamicStack by omega, show size ≠ 0 by omega, Bind.bind, Except.bind, Pure.pure,
      Except.pure]
    simp only [show ¬ (m.stackLimit < frame.stackBytes ∨ m.stackLimit - frame.stackBytes < stackReservation size)
      by omega, ↓reduceIte, show List.replicate size 0#8 = List.replicate size (0 : BitVec 8) from rfl, written]
  · rw [(write_views_nextIdentity written).2]; exact fresh.2.2

/-- `Th(buffer, payload, output)`: for a read-only byte span whose first `thHeaderLen + payload` bytes are `bytes` and a
    writable byte span of at least 20 bytes, with room for its 32-byte `stackalloc`, writes the first 20 bytes of
    `keccak256Bytes bytes` to `output` and no other caller memory. -/
def thContract (descriptors : List CIL.StaticDescriptor) :
    MethodContract (SpanView × Reference × CIL.W32 × List (BitVec 8) × SpanView × Reference) Unit where
  args := fun (buffer, _, payload, _, output, _) => [.bufferSpan buffer, .scalar (.i32 payload), .bufferSpan output]
  results _ := []
  pre := fun (buffer, source, payload, bytes, output, target) memory =>
    StaticWorldValid descriptors memory ∧ memory.WellFormed ∧
    buffer.validate memory = .ok () ∧ buffer.width = 1 ∧ buffer.writable = false ∧
    buffer.reference = .address source ∧ bytes.length = thHeaderLen + payload.toNat ∧ bytes.length ≤ buffer.length ∧
    read memory source bytes.length 1 = .ok bytes ∧
    output.validate memory = .ok () ∧ output.width = 1 ∧ output.writable = true ∧
    output.reference = .address target ∧ 20 ≤ output.length ∧ access memory target 20 1 true = .ok () ∧
    stackReservation 200 ≤ memory.stackLimit ∧ memory.stackLimit ≤ maxDynamicStack
  footprint := fun (_, _, _, _, _, target) => [(target, 1 * 20)]
  post := fun (_, _, _, bytes, _, target) _ final _ =>
    read final target 20 1 = .ok ((keccakBytes bytes).take 20)

/-- The arguments of a `Climb` call and the bytes its spans hold. -/
structure ClimbCall where
  buffer : SpanView
  base : Reference
  layer : CIL.W32
  tree : CIL.W64
  type : CIL.W32
  keyPair : CIL.W32
  position : CIL.W32
  path : SpanView
  pathAt : Reference
  height : CIL.W32
  node : SpanView
  nodeAt : Reference
  P : List (BitVec 8)
  pathBytes : List (BitVec 8)
  start : List (BitVec 8)

/-- `Climb(buffer, layer, tree, type, keyPair, position, path, height, node)`: for a `climbBufLen`-byte buffer whose first 20
    bytes are `P`, a path of `height ≤ 20` siblings and a 20-byte node apart from both, replaces the node by
    `climbNode` of it, writing nothing but the node and bytes 20 to 81 of the buffer. -/
def climbContract : MethodContract ClimbCall Unit where
  args c := [.bufferSpan c.buffer, .scalar (.i32 c.layer), .scalar (.i64 c.tree), .scalar (.i32 c.type),
    .scalar (.i32 c.keyPair), .scalar (.i32 c.position), .bufferSpan c.path, .scalar (.i32 c.height),
    .bufferSpan c.node]
  results _ := []
  pre c memory := memory.WellFormed ∧
    c.buffer.validate memory = .ok () ∧ c.buffer.width = 1 ∧ c.buffer.writable = true ∧
    c.buffer.reference = .address c.base ∧ climbBufLen ≤ c.buffer.length ∧ read memory c.base 20 1 = .ok c.P ∧
    access memory (c.base.element 1 20) 62 1 true = .ok () ∧
    c.path.validate memory = .ok () ∧ c.path.width = 1 ∧ c.path.writable = false ∧
    c.path.reference = .address c.pathAt ∧ 20 * c.height.toNat ≤ c.path.length ∧
    read memory c.pathAt (20 * c.height.toNat) 1 = .ok c.pathBytes ∧
    c.node.validate memory = .ok () ∧ c.node.width = 1 ∧ c.node.writable = true ∧
    c.node.reference = .address c.nodeAt ∧ c.node.length = 20 ∧ read memory c.nodeAt 20 1 = .ok c.start ∧
    access memory c.nodeAt 20 1 true = .ok () ∧
    c.height.toNat ≤ 20 ∧ Apart c.nodeAt 20 (c.base, climbBufLen) ∧ Apart c.pathAt (20 * c.height.toNat) (c.base, climbBufLen) ∧
    Apart c.pathAt (20 * c.height.toNat) (c.nodeAt, 20) ∧
    stackReservation 200 ≤ memory.stackLimit ∧ memory.stackLimit ≤ maxDynamicStack
  footprint c := [(c.base.element 1 20, 1 * 62), (c.nodeAt, 1 * 20)]
  post c _ final _ := read final c.nodeAt 20 1 =
    .ok (climbNode c.P c.layer c.tree c.type c.keyPair c.position c.pathBytes c.height.toNat c.start)

/-- The arguments of a `ForsPublicKey` call and the bytes and ints its spans hold. -/
structure ForsCall where
  buffer : SpanView
  base : Reference
  tree : CIL.W64
  leaf : CIL.W32
  indices : SpanView
  opening : SpanView
  openingAt : Reference
  key : SpanView
  keyAt : Reference
  P : List (BitVec 8)
  idx : List (BitVec 32)
  openingBytes : List (BitVec 8)

/-- `ForsPublicKey(buffer, tree, leaf, indices, opening, key)`: for a buffer of at least `forsBufLen` bytes whose
    first 20 are `P`, 17 indices, a `forsOpeningLen`-byte opening and a 20-byte key, apart from each other, writes `forsKey` to the key,
    writing nothing but the key and bytes 20 to 381 of the buffer. -/
def forsContract : MethodContract ForsCall Unit where
  args c := [.bufferSpan c.buffer, .scalar (.i64 c.tree), .scalar (.i32 c.leaf), .bufferSpan c.indices,
    .bufferSpan c.opening, .bufferSpan c.key]
  results _ := []
  pre c memory := memory.WellFormed ∧
    c.buffer.validate memory = .ok () ∧ c.buffer.width = 1 ∧ c.buffer.writable = true ∧
    c.buffer.reference = .address c.base ∧ forsBufLen ≤ c.buffer.length ∧ read memory c.base 20 1 = .ok c.P ∧
    access memory (c.base.element 1 20) 362 1 true = .ok () ∧
    c.indices.validate memory = .ok () ∧ c.indices.writable = false ∧ SpanContents memory c.indices 4 c.idx ∧
    c.idx.length = 17 ∧
    c.opening.validate memory = .ok () ∧ c.opening.width = 1 ∧ c.opening.writable = false ∧
    c.opening.reference = .address c.openingAt ∧ forsOpeningLen ≤ c.opening.length ∧
    read memory c.openingAt forsOpeningLen 1 = .ok c.openingBytes ∧
    c.key.validate memory = .ok () ∧ c.key.width = 1 ∧ c.key.writable = true ∧
    c.key.reference = .address c.keyAt ∧ c.key.length = 20 ∧ access memory c.keyAt 20 1 true = .ok () ∧
    Apart c.keyAt 20 (c.base, forsBufLen) ∧ Apart c.openingAt forsOpeningLen (c.base, forsBufLen) ∧
    Apart c.openingAt forsOpeningLen (c.keyAt, 20) ∧
    (∀ entry ∈ [(c.base.element 1 20, 1 * 362), (c.keyAt, 1 * 20)], SpanApart c.indices entry) ∧
    stackReservation 340 ≤ memory.stackLimit ∧ memory.stackLimit ≤ maxDynamicStack
  footprint c := [(c.base.element 1 20, 1 * 362), (c.keyAt, 1 * 20)]
  post c _ final _ := read final c.keyAt 20 1 = .ok (forsKey c.P c.tree c.leaf c.idx c.openingBytes)

/-- The arguments of a `WotsPublicKey` call and the bytes its spans hold. -/
structure WotsCall where
  buffer : SpanView
  base : Reference
  layer : CIL.W32
  tree : CIL.W64
  leaf : CIL.W32
  message : SpanView
  messageAt : Reference
  signature : SpanView
  signatureAt : Reference
  key : SpanView
  keyAt : Reference
  P : List (BitVec 8)
  M : List (BitVec 8)
  signatureBytes : List (BitVec 8)

/-- The digits of a `WotsPublicKey` call: of the hash of its message and its signature's counter. -/
def WotsCall.digits (c : WotsCall) : List (BitVec 32) :=
  digitList (wotsHash c.P c.layer c.tree c.leaf c.M (c.signatureBytes.take 4)) 40

/-- `WotsPublicKey(buffer, layer, tree, leaf, m, signature, key)`: for a buffer of at least `verifyBufLen` bytes
    whose first 20 are `P`, a 20-byte message, a `layerSigLen`-byte signature and a 20-byte key, the buffer apart from the others and the
    signature apart from the key, returns whether the digits sum to 375 and, if they do, writes `wotsKey` to the key,
    writing nothing but the key and bytes 20 to 841 of the buffer. The message may be the key. -/
def wotsContract : MethodContract WotsCall Bool where
  args c := [.bufferSpan c.buffer, .scalar (.i32 c.layer), .scalar (.i64 c.tree), .scalar (.i32 c.leaf),
    .bufferSpan c.message, .bufferSpan c.signature, .bufferSpan c.key]
  results ok := [.scalar (.i32 (if ok then 1#32 else 0#32))]
  pre c memory := memory.WellFormed ∧
    c.buffer.validate memory = .ok () ∧ c.buffer.width = 1 ∧ c.buffer.writable = true ∧
    c.buffer.reference = .address c.base ∧ verifyBufLen ≤ c.buffer.length ∧ read memory c.base 20 1 = .ok c.P ∧
    access memory (c.base.element 1 20) 822 1 true = .ok () ∧
    c.message.validate memory = .ok () ∧ c.message.width = 1 ∧ c.message.writable = false ∧
    c.message.reference = .address c.messageAt ∧ c.message.length = 20 ∧ read memory c.messageAt 20 1 = .ok c.M ∧
    c.signature.validate memory = .ok () ∧ c.signature.width = 1 ∧ c.signature.writable = false ∧
    c.signature.reference = .address c.signatureAt ∧ c.signature.length = layerSigLen ∧
    read memory c.signatureAt layerSigLen 1 = .ok c.signatureBytes ∧
    c.key.validate memory = .ok () ∧ c.key.width = 1 ∧ c.key.writable = true ∧
    c.key.reference = .address c.keyAt ∧ c.key.length = 20 ∧ access memory c.keyAt 20 1 true = .ok () ∧
    Apart c.keyAt 20 (c.base, verifyBufLen) ∧ Apart c.messageAt 20 (c.base, verifyBufLen) ∧
    Apart c.signatureAt layerSigLen (c.base, verifyBufLen) ∧ Apart c.signatureAt layerSigLen (c.keyAt, 20) ∧
    stackReservation 32 + stackReservation 160 + stackReservation 800 ≤ memory.stackLimit ∧
    memory.stackLimit ≤ maxDynamicStack
  footprint c := [(c.base.element 1 20, 1 * 822), (c.keyAt, 1 * 20)]
  post c _ final ok := ok = decide (c.digits.sum = 375#32) ∧
    (ok = true → read final c.keyAt 20 1 = .ok (wotsKey c.P c.layer c.tree c.leaf c.digits c.signatureBytes))

/-- A call confined to the frame's footprint and to storage the loop's frame allocated, above the caller's watermark
    and in no byte home of the frame, keeps the frame facts. -/
theorem _root_.CIL.Safety.LoopFrame.after_owned {footprint called fresh : List (Reference × Nat)} {caller current after : Memory}
    {kinds : List CIL.LocalKind} {slots : List LocalSlot} {known : Nat → Option CIL.Value}
    (frame : LoopFrame footprint caller current kinds slots known)
    (framed : Confined called current after) (formed : after.WellFormed)
    (covered : ∀ entry ∈ called, ∃ outer ∈ fresh ++ footprint, Within entry outer)
    (young : ∀ entry ∈ fresh, caller.nextIdentity ≤ entry.1.allocation)
    (apart : ∀ (index : Nat) (kind : CIL.LocalKind) (home : Reference), slots[index]? = some (.bytes kind home) →
      ∀ entry ∈ called, home.allocation ≠ entry.1.allocation) :
    LoopFrame footprint caller after kinds slots known :=
  ⟨((frame.confined.widen (large := fresh ++ footprint) fun _ member => List.mem_append_right _ member).trans
      (framed.widen_within covered)).forget_fresh young,
    formed, frame.homes.after_confined framed frame.wellFormed,
    frame.snapshots.after_confined framed frame.wellFormed fun index _ kind home _ slot entry member =>
      Or.inl (apart index kind home slot entry member)⟩

/-- A write inside storage the loop's frame allocated, above the caller's watermark and in no byte home of the frame,
    keeps the frame facts. -/
theorem _root_.CIL.Safety.LoopFrame.write_owned {footprint : List (Reference × Nat)} {caller current after : Memory}
    {kinds : List CIL.LocalKind} {slots : List LocalSlot} {known : Nat → Option CIL.Value}
    {target owner : Reference} {size : Nat} {bytes : List (BitVec 8)}
    (frame : LoopFrame footprint caller current kinds slots known)
    (written : write current target bytes 1 = .ok after)
    (within : Within (target, bytes.length) (owner, size))
    (young : caller.nextIdentity ≤ owner.allocation)
    (apart : ∀ (index : Nat) (kind : CIL.LocalKind) (home : Reference), slots[index]? = some (.bytes kind home) →
      home.allocation ≠ owner.allocation) :
    LoopFrame footprint caller after kinds slots known :=
  frame.after_owned (called := [(owner, size)]) (fresh := [(owner, size)])
    (Confined.write_within written ⟨(owner, size), List.mem_singleton_self _, within⟩)
    (write_preserves_wellFormed _ _ _ _ _ frame.wellFormed written)
    (fun entry member => ⟨entry, List.mem_append_left _ member, by
      simp only [List.mem_singleton] at member; subst member; exact ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩⟩)
    (fun entry member => by simp only [List.mem_singleton] at member; subst member; exact young)
    (fun index kind home slot entry member => by
      simp only [List.mem_singleton] at member; subst member; exact apart index kind home slot)

/-- Storing a number to a byte home keeps the reads of storage in another allocation. -/
theorem storeLocal_bytes_read {m result : Memory} {kind : CIL.LocalKind} {home : Reference} {v : CIL.Value}
    {final : LocalSlot} (stored : storeLocal m (.bytes kind home) (.scalar v) = .ok (final, result))
    {r : Reference} (apart : r.allocation ≠ home.allocation) {n : Nat} {bytes : List (BitVec 8)}
    (readable : read m r n 1 = .ok bytes)
    (numeric : ∀ shape snapshot, v ≠ .snapshot shape snapshot := by intro _ _ same; cases same) :
    read result r n 1 = .ok bytes := by
  unfold storeLocal at stored
  repeat' first
    | exact readable
    | exact absurd rfl (numeric _ _)
    | solve | exact write_preserves_disjoint_read (checkedAt_ok (by assumption)) readable (Or.inl apart)
    | contradiction
    | cases ‹LocalSlot.bytes kind home = LocalSlot.bytes _ _›
    | cases ‹Value.scalar v = Value.scalar _›
    | cases stored
    | split at stored
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at stored

/-- Storing a number to a byte home keeps every write access. -/
theorem storeLocal_bytes_access {m result : Memory} {kind : CIL.LocalKind} {home : Reference} {v : CIL.Value}
    {final : LocalSlot} (stored : storeLocal m (.bytes kind home) (.scalar v) = .ok (final, result))
    {r : Reference} {w : Nat} (ready : access m r w 1 true = .ok ())
    (numeric : ∀ shape bytes, v ≠ .snapshot shape bytes := by intro _ _ same; cases same) :
    access result r w 1 true = .ok () := by
  unfold storeLocal at stored
  repeat' first
    | exact ready
    | exact absurd rfl (numeric _ _)
    | solve | exact write_preserves_access (checkedAt_ok (by assumption)) ready
    | contradiction
    | cases ‹LocalSlot.bytes kind home = LocalSlot.bytes _ _›
    | cases ‹Value.scalar v = Value.scalar _›
    | cases stored
    | split at stored
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at stored

/-- `localloc` keeps the stack limit. -/
theorem allocateStack_stackLimit {m result : Memory} {frame after : Frame} {size : Nat} {initLocals : Bool}
    {r : ManagedReference} (h : allocateStack m frame size initLocals = .ok (r, after, result)) :
    result.stackLimit = m.stackLimit := by
  unfold allocateStack at h
  repeat' first
    | rfl
    | solve | exact (write_stackLimit (checkedAt_ok (by assumption))).trans (allocateHome_stackLimit (by assumption))
    | solve | exact allocateHome_stackLimit (by assumption)
    | contradiction
    | cases h
    | split at h
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h

/-- The digit the loop body computes is `digit`. -/
theorem digitsStep_eq (bytes : List (BitVec 8)) (k : BitVec 32)
    (half : (k.sshiftRight 1).toNat < bytes.length) (halved : (k.sshiftRight 1).toNat = k.toNat / 2) :
    ((BitVec.setWidth 32 (bytes[(BitVec.sshiftRight k 1).toNat]'half)).sshiftRight
        (BitVec.toNat (4 - 4 * (k &&& 1) &&& 31 : BitVec 32) % 32) &&& 15) = digit bytes k.toNat := by
  have amount : BitVec.toNat (4 - 4 * (k &&& 1) &&& 31 : BitVec 32) % 32 = 4 - 4 * (k.toNat % 2) := by
    have one : (k &&& 1).toNat = k.toNat % 2 := by
      rw [BitVec.toNat_and, show BitVec.toNat (1 : BitVec 32) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have scaled : (4 - 4 * (k &&& 1) : BitVec 32).toNat = 4 - 4 * (k.toNat % 2) := by
      have := Nat.mod_lt k.toNat (show 0 < 2 by decide)
      bv_omega
    rw [BitVec.toNat_and, scaled, show BitVec.toNat (31 : BitVec 32) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have := Nat.mod_lt k.toNat (show 0 < 2 by decide)
    omega
  have positive : (BitVec.setWidth 32 (bytes[(BitVec.sshiftRight k 1).toNat]'half)).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega
  rw [amount, BitVec.sshiftRight_eq_of_msb_false positive]
  apply BitVec.eq_of_toNat_eq
  have fetched : bytes[(BitVec.sshiftRight k 1).toNat]'half = bytes.getD (k.toNat / 2) 0 := by
    simp [List.getD_eq_getElem?_getD, ← halved, List.getElem?_eq_getElem half]
  rw [fetched]
  rw [BitVec.toNat_and, show BitVec.toNat (15 : BitVec 32) = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  simp only [digit, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have small := (bytes.getD (k.toNat / 2) 0).isLt
  rw [Nat.mod_eq_of_lt (show (bytes.getD (k.toNat / 2) 0).toNat < 2 ^ 32 by omega)]
  have bounded : (bytes.getD (k.toNat / 2) 0).toNat >>> (4 - 4 * (k.toNat % 2)) % 2 ^ 4 < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  rw [Nat.mod_eq_of_lt bounded]

abbrev DigitsState (initial : Memory) (hash digits : SpanView) (base home0 home1 home2 : Reference) :=
  FrameState [(base, 4 * 40)] initial
    [.word32, .word32, .word32, .span 1 false, .span 4 true] (CIL.W32 × CIL.W32 × CIL.W32)
    (fun _ => [.bytes .word32 home0, .bytes .word32 home1, .bytes .word32 home2,
      .span 1 false (some hash), .span 4 true (some digits)])
    fun s => [some (.i32 s.1), some (.i32 s.2.1), some (.i32 s.2.2), none, none]

def digitsInvariant (initial : Memory) (hash digits : SpanView) (base home0 home1 home2 : Reference)
    (bytes : List (BitVec 8)) (state : DigitsState initial hash digits base home0 home1 home2) : Prop :=
  Filled state.memory base 4 (digitList bytes state.values.2.1.toNat) (40 - state.values.2.1.toNat) ∧
    state.values.1 = (digitList bytes state.values.2.1.toNat).sum ∧ state.values.2.1.toNat ≤ 40

/-- `Digits(hash, digits)`: for a read-only hash of at least 20 bytes and a span of at least 40 ints at `base` apart
    from it, with write authority over them, writes `digitList` of the hash to the 40 ints, returns their sum and
    changes no other caller byte. -/
def digitsContract : MethodContract (SpanView × SpanView × Reference × List (BitVec 8)) W32 where
  args := fun (hash, digits, _, _) => [.bufferSpan hash, .bufferSpan digits]
  results sum := [.scalar (.i32 sum)]
  pre := fun (hash, digits, base, bytes) memory => memory.WellFormed ∧ hash.validate memory = .ok () ∧
    hash.writable = false ∧ SpanContents memory hash 1 bytes ∧ 20 ≤ bytes.length ∧
    digits.validate memory = .ok () ∧ digits.width = 4 ∧ digits.writable = true ∧
    digits.reference = .address base ∧ 40 ≤ digits.length ∧ Writable memory base 4 0 40 ∧
    SpanApart hash (base, 4 * 40)
  footprint := fun (_, _, base, _) => [(base, 4 * 40)]
  post := fun (_, _, base, bytes) _ final sum => Contents final base 4 (digitList bytes 40) ∧
    sum = (digitList bytes 40).sum

/-- `prove_digits holds callee body` proves `holds : digitsContract.Holds Extracted.program callee` for the gate's
    extraction, where `callee` and `body` are bound to `Digits`. `callee` must not be named `digits`. -/
syntax "prove_digits " ident ident ident : command

open Lean Elab Command in
set_option hygiene false in
elab_rules : command
  | `(prove_digits $holds $callee $body) => do
    elabCommand (← `(
      bind_entry digitsEntry (initial : Memory) (hash digits : SpanView)
          (formed : initial.WellFormed) (valid : hash.validate initial = .ok ())
          (width : hash.width = 1) (readOnly : hash.writable = false)
          (valid' : digits.validate initial = .ok ())
          (width' : digits.width = 4) (writable : digits.writable = true) := $body
        with [.bufferSpan hash, .bufferSpan digits] from initial
        allocating formed simplifying [valid, width, readOnly, valid', width', writable]))
    elabCommand (← `(
      bind_loop digitsLoop := $body))
    elabCommand (← `(
      bind_cutpoint digitsHeader (initial : Memory) (hash digits : SpanView) (base home0 home1 home2 : Reference)
          (state : DigitsState initial hash digits base home0 home1 home2) :=
        $body at digitsLoop.latch matching (· matches .blt _)
        with digitsEntry.frame initial hash digits home0 home1 home2,
          [.scalar (.i32 40#32), .scalar (.i32 state.values.2.1)], state.memory))
    elabCommand (← `(
      theorem digits_runs (initial : Memory) (hash digits : SpanView) (bytes : List (BitVec 8)) (base : Reference)
          (formed : initial.WellFormed) (valid : hash.validate initial = .ok ())
          (readOnly : hash.writable = false) (contents : SpanContents initial hash 1 bytes)
          (long : 20 ≤ bytes.length)
          (valid' : digits.validate initial = .ok ()) (width' : digits.width = 4) (writable : digits.writable = true)
          (address : digits.reference = .address base) (fits : 40 ≤ digits.length)
          (room : Writable initial base 4 0 40) (apart : SpanApart hash (base, 4 * 40)) :
          ∃ fuel final, invoke Extracted.program fuel $callee [.bufferSpan hash, .bufferSpan digits] initial =
              .ok (final, [.scalar (.i32 (digitList bytes 40).sum)]) ∧
            Contents final base 4 (digitList bytes 40) ∧ Confined [(base, 4 * 40)] initial final := by
        obtain ⟨home0, home1, home2, entered, enter⟩ :=
          digitsEntry.checked initial hash digits formed valid contents.elementWidth readOnly valid' width' writable
        have old : base.allocation < initial.nextIdentity := by
          obtain ⟨reference, length, w, mode⟩ := digits
          simp only at address
          subst address
          exact formed.form_bound (SpanView.validate_reference_valid valid' (by simp at fits; omega))
        have span : CheckedSpan initial hash 1 false bytes := ⟨valid, readOnly, contents⟩
        refine invoke_loop_induction $(mkIdent (callee.getId ++ `found)) ?_ enter.setup (digitsHeader initial hash digits base home0 home1 home2)
          (digitsInvariant initial hash digits base home0 home1 home2 bytes) (fun s => 40 - s.values.2.1.toNat)
          (fun start => ?_) ?_
        · cil_checked_side [valid, valid']
        · cil_loop_recurse start (0, 0, 0)
          case invariant => exact ⟨by simpa [digitList] using Filled.start room, by simp [digitList], by simp⟩
        rintro ⟨⟨s, k, d⟩, m, frame⟩ ⟨filled, summed, bounded⟩ recurse
        dsimp only at filled summed bounded
        by_cases exit : k.toNat = 40
        · obtain rfl : k = 40#32 := BitVec.eq_of_toNat_eq exit
          have stays : ¬ (40#32 : CIL.W32).toInt < (40#32 : CIL.W32).toInt := Int.lt_irrefl _
          cil_loop_finish [stays, summed]
        · have lower : k.toNat < 40 := by omega
          have checked := span.within formed frame
          have halved : (k.sshiftRight 1).toNat = k.toNat / 2 := by
            have positive : k.msb = false := by
              rw [BitVec.msb_eq_decide]; simp; omega
            simp [BitVec.sshiftRight_eq_of_msb_false positive, BitVec.toNat_ushiftRight,
              Nat.shiftRight_eq_div_pow]
          have half : (k.sshiftRight 1).toNat < bytes.length := by omega
          have inHash : (k.sshiftRight 1).toNat < hash.length := contents.length ▸ half
          obtain ⟨read, readItem, loaded⟩ := checked.contents.load checked.valid (width := 1) (by decide)
            (List.getElem?_eq_getElem half)
          have stores := fun v : CIL.W32 => frame.store 2 (.i32 v) rfl
          obtain ⟨upd, hstore, hframe, hbelow⟩ : ∃ upd : CIL.W32 → Memory,
              (∀ v, storeLocal m (.bytes .word32 home2) (.scalar (.i32 v)) = .ok (.bytes .word32 home2, upd v)) ∧
              (∀ v, LoopFrame [(base, 4 * 40)] initial (upd v)
                [.word32, .word32, .word32, .span 1 false, .span 4 true]
                [.bytes .word32 home0, .bytes .word32 home1, .bytes .word32 home2,
                  .span 1 false (some hash), .span 4 true (some digits)]
                (knownLocals [some (.i32 s), some (.i32 k), some (.i32 v), none, none])) ∧
              ∀ v, MemoryBelow initial.nextIdentity m (upd v) :=
            ⟨fun v => (stores v).choose, fun v => (stores v).choose_spec.1,
              fun v => (stores v).choose_spec.2.1, fun v => (stores v).choose_spec.2.2⟩
          have frame2 := hframe ((BitVec.setWidth 32 (bytes[(BitVec.sshiftRight k 1).toNat]'half)).sshiftRight
              (BitVec.toNat (4 - 4 * (k &&& 1) &&& 31 : CIL.W32) % 32) &&& 15)
          have filled2 := filled.after_below (hbelow ((BitVec.setWidth 32 (bytes[(BitVec.sshiftRight k 1).toNat]'half)).sshiftRight
              (BitVec.toNat (4 - 4 * (k &&& 1) &&& 31 : CIL.W32) % 32) &&& 15)) old
          obtain ⟨m1, target, stored, pushed⟩ := filled2.write_next (by omega) ((BitVec.setWidth 32 (bytes[(BitVec.sshiftRight k 1).toNat]'half)).sshiftRight
              (BitVec.toNat (4 - 4 * (k &&& 1) &&& 31 : CIL.W32) % 32) &&& 15)
          simp only [digitList, List.length_map, List.length_range] at target stored
          have frame1 := frame2.write_element stored (List.mem_singleton_self _) lower old
          have itemGen : ∀ M : Memory, digits.validate M = .ok () →
              form M (base.element 4 k.toNat) = .ok (base.element 4 k.toNat) →
              digits.element M k.toNat = .ok (base.element 4 k.toNat) := fun M ok made => by
            simp only [Reference.element] at made
            simp [SpanView.element, ok, address, width', show k.toNat < digits.length by omega,
              Reference.element, made, Nat.mul_comm, Bind.bind, Except.bind]
          have itemAt := itemGen _ (frame2.caller_valid formed valid') (access_reference_valid _ _ _ _ _ target)
          have succ : (k + 1).toNat = k.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
          cil_loop_recurse recurse (s + ((BitVec.setWidth 32 (bytes[(BitVec.sshiftRight k 1).toNat]'half)).sshiftRight
              (BitVec.toNat (4 - 4 * (k &&& 1) &&& 31 : CIL.W32) % 32) &&& 15), k + 1, ((BitVec.setWidth 32 (bytes[(BitVec.sshiftRight k 1).toNat]'half)).sshiftRight
              (BitVec.toNat (4 - 4 * (k &&& 1) &&& 31 : CIL.W32) % 32) &&& 15))
            [hstore, frame2, itemAt, int_lt (count := 40#32) (by decide) (by simpa using lower), readItem,
              inHash, contents.elementWidth, loaded, width', writable, checked.valid,
              show k.toNat < digits.length by omega, step_stind_narrow_of_write .i4 stored]
          all_goals simp only [digitsInvariant, digitsStep_eq bytes k half halved, succ]
          case invariant =>
            rw [show 40 - (k.toNat + 1) = 40 - k.toNat - 1 by omega]
            refine ⟨?_, ?_, by omega⟩
            · rw [digitsStep_eq bytes k half halved] at pushed
              simpa [digitList, List.range_succ] using pushed
            · simp [digitList, List.range_succ, summed]
          case measure => omega))
    elabCommand (← `(
      theorem $holds : digitsContract.Holds Extracted.program $callee := by
        rintro ⟨hash, digits, base, bytes⟩ initial
          ⟨formed, valid, readOnly, contents, long, valid', width', writable, address, fits, room, apart⟩
        obtain ⟨fuel, final, ran, written, framed⟩ := digits_runs initial hash digits bytes base formed valid readOnly
          contents long valid' width' writable address fits room apart
        exact MethodContract.Holds.intro final (digitList bytes 40).sum ⟨fuel, ran⟩ framed ⟨written, rfl⟩))

end LeanSphincsProof
