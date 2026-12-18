import Nethermind.PQ.Ethereum.LeanSphincs.Hashing

/-!
# `WotsPublicKey`, given `Keccak256`

`prove_wots` proves `WotsPublicKey`, which hashes the message to its digits through `Keccak256` and `Digits`, climbs
each of the 40 WOTS chains from the signature through `Th`, and hashes the chain ends through `Th`, for every gate
whose extraction links it.
-/

open CIL.Safety
open CIL (W32 W64)
namespace LeanSphincsProof

/-- The frame at a loop test: the hash, digits and ends buffers, the last signature slice, `i`'s home, the chain value,
    `j`'s home and the three span arguments. -/
def wotsFrame (memory : Memory) (buffer message signature : SpanView) (hashAt digitsAt endsAt home4 home6 : Reference)
    (tmp value : SpanView) : Frame :=
  { activation := memory.nextIdentity,
    locals := [.span 1 true (some ⟨.address hashAt, 32, 1, true⟩), .span 4 true (some ⟨.address digitsAt, 40, 4, true⟩),
      .span 1 true (some ⟨.address endsAt, 800, 1, true⟩), .span 1 false (some tmp), .bytes .word32 home4,
      .span 1 true (some value), .bytes .word32 home6, .span 1 true (some buffer), .span 1 false (some message),
      .span 1 false (some signature)],
    owned := [endsAt.allocation, digitsAt.allocation, hashAt.allocation, home4.allocation, home6.allocation],
    stackBytes := 0 + stackReservation 32 + stackReservation 160 + stackReservation 800 }

/-- The frame before the loops: the hash and digits buffers, the last signature slice and the span arguments. -/
def wotsEntryFrame (memory : Memory) (buffer message signature : SpanView) (hashAt digitsAt home4 home6 : Reference)
    (tmp : SpanView) : Frame :=
  { activation := memory.nextIdentity,
    locals := [.span 1 true (some ⟨.address hashAt, 32, 1, true⟩), .span 4 true (some ⟨.address digitsAt, 40, 4, true⟩),
      .span 1 true (some ⟨.null, 0, 1, true⟩), .span 1 false (some tmp), .bytes .word32 home4,
      .span 1 true (some ⟨.null, 0, 1, true⟩), .bytes .word32 home6, .span 1 true (some buffer),
      .span 1 false (some message), .span 1 false (some signature)],
    owned := [digitsAt.allocation, hashAt.allocation, home4.allocation, home6.allocation],
    stackBytes := 0 + stackReservation 32 + stackReservation 160 }

/-- A state at a loop test of `WotsPublicKey`: `i`, the last signature slice, the chain value and `j`. -/
abbrev WotsState (memory : Memory) (buffer message signature : SpanView) (base keyAt hashAt digitsAt endsAt home4 home6 : Reference) :=
  FrameState [(base.element 1 20, 1 * 822), (keyAt, 1 * 20)] memory
    [.span 1 true, .span 4 true, .span 1 true, .span 1 false, .word32, .span 1 true, .word32, .span 1 true,
      .span 1 false, .span 1 false] (W32 × SpanView × SpanView × W32)
    (fun s => [.span 1 true (some ⟨.address hashAt, 32, 1, true⟩), .span 4 true (some ⟨.address digitsAt, 40, 4, true⟩),
      .span 1 true (some ⟨.address endsAt, 800, 1, true⟩), .span 1 false (some s.2.1), .bytes .word32 home4,
      .span 1 true (some s.2.2.1), .bytes .word32 home6, .span 1 true (some buffer), .span 1 false (some message),
      .span 1 false (some signature)])
    fun s => [none, none, none, none, some (.i32 s.1), none, some (.i32 s.2.2.2), none, none, none]

theorem wotsEnds_succ (P : List (BitVec 8)) (layer : W32) (tree : W64) (leaf : W32) (digits : List (BitVec 32))
    (signature : List (BitVec 8)) (n : Nat) :
    wotsEnds P layer tree leaf digits signature (n + 1) = wotsEnds P layer tree leaf digits signature n ++
      chainEnd P layer tree leaf (BitVec.ofNat 32 n) (digits.getD n 0).toNat ((signature.drop (4 + 20 * n)).take 20) := by
  simp [wotsEnds, List.range_succ, List.map_append, List.flatten_append]

/-- `prove_wots holds callee body th writeAddress digits thHolds waHolds digitsHolds keccak` proves `holds`, that
    `WotsPublicKey` meets `wotsContract` in every program linking the gate's extraction whose `Keccak256` import, the
    method at index `keccak`, meets `keccak256Contract`, where `callee` and `body` are bound to `WotsPublicKey`, the next
    three idents to its callees and the three proofs are their contracts'. -/
syntax "prove_wots " ident ident ident ident ident ident ident ident ident num : command

open Lean Elab Command in
set_option hygiene false in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
elab_rules : command
  | `(prove_wots $holds $callee $body $thCallee $waCallee $digitsCallee $thGiven $waHolds $digitsHolds $keccak) => do
    let waTag := mkIdent (`precondition ++ waCallee.getId)
    elabCommand (← `(
      bind_call wotsAddressSite := $waCallee from $body [0]))
    elabCommand (← `(
      bind_call wotsDigitsSite := $digitsCallee from $body))
    elabCommand (← `(
      bind_call wotsChainAddressSite := $waCallee from $body [1]))
    elabCommand (← `(
      bind_call wotsChainThSite := $thCallee from $body [0]))
    elabCommand (← `(
      bind_call wotsKeyAddressSite := $waCallee from $body [2]))
    elabCommand (← `(
      bind_call wotsKeyThSite := $thCallee from $body [1]))
    elabCommand (← `(
      bind_entry wotsEntry (memory : Memory) (buffer : SpanView) (layer : W32) (tree : W64) (leaf : W32)
          (message signature key : SpanView)
          (formed : memory.WellFormed) (valid : buffer.validate memory = .ok ()) (width : buffer.width = 1)
          (writable : buffer.writable = true) (mValid : message.validate memory = .ok ()) (mWidth : message.width = 1)
          (mReadOnly : message.writable = false) (sValid : signature.validate memory = .ok ())
          (sWidth : signature.width = 1) (sReadOnly : signature.writable = false)
          (kValid : key.validate memory = .ok ()) (kWidth : key.width = 1) (kWritable : key.writable = true) :=
        $body with [.bufferSpan buffer, .scalar (.i32 layer), .scalar (.i64 tree), .scalar (.i32 leaf),
          .bufferSpan message, .bufferSpan signature, .bufferSpan key]
        from memory allocating formed simplifying [valid, width, writable, mValid, mWidth, mReadOnly, sValid, sWidth,
          sReadOnly, kValid, kWidth, kWritable]))
    elabCommand (← `(
      bind_loop outerLoop := $body [0]))
    elabCommand (← `(
      bind_loop innerLoop := $body [1]))
    elabCommand (← `(
      bind_call wotsKeccakSite := $keccak from $body))
    elabCommand (← `(
      bind_cutpoint outerHeader (memory : Memory) (buffer message signature : SpanView)
          (base keyAt hashAt digitsAt endsAt home4 home6 : Reference)
          (state : WotsState memory buffer message signature base keyAt hashAt digitsAt endsAt home4 home6) :=
        $body at outerLoop.latch matching (· matches .blt _)
        with wotsFrame memory buffer message signature hashAt digitsAt endsAt home4 home6 state.values.2.1
            state.values.2.2.1,
          [.scalar (.i32 40), .scalar (.i32 state.values.1)], state.memory))
    elabCommand (← `(
      bind_cutpoint innerHeader (memory : Memory) (buffer message signature : SpanView)
          (base keyAt hashAt digitsAt endsAt home4 home6 : Reference)
          (state : WotsState memory buffer message signature base keyAt hashAt digitsAt endsAt home4 home6) :=
        $body at innerLoop.latch matching (· matches .blt _)
        with wotsFrame memory buffer message signature hashAt digitsAt endsAt home4 home6 state.values.2.1
            state.values.2.2.1,
          [.scalar (.i32 15), .scalar (.i32 state.values.2.2.2)], state.memory))
    elabCommand (← `(
      set_option maxHeartbeats 1600000 in
      theorem wots_runs (c : WotsCall) (memory : Memory) (permitted : wotsContract.pre c memory) (rest : CIL.Program)
          (found : (Extracted.program ++ rest)[$callee]? = some $body)
          (world : StaticWorldValid (hashDescriptors (Extracted.program ++ rest)) memory)
          (thHolds : (thContract (hashDescriptors (Extracted.program ++ rest))).Holds (Extracted.program ++ rest) $thCallee)
          (waHolds : writeAddressContract.Holds (Extracted.program ++ rest) $waCallee)
          (digitsHolds : digitsContract.Holds (Extracted.program ++ rest) $digitsCallee)
          (keccakHolds : Nethermind.PQ.Hashing.keccak256Contract.Holds (Extracted.program ++ rest) $keccak) :
          ∃ fuel final values, invoke (Extracted.program ++ rest) fuel $callee (wotsContract.args c) memory =
            .ok (final, values) ∧ (Confined (wotsContract.footprint c) memory final ∧
              wotsContract.Returns c memory final values) := by
        obtain ⟨buffer, base, layer, tree, leaf, message, messageAt, signature, signatureAt, key, keyAt, P, M, sigBytes⟩ := c
        obtain ⟨formed, valid, width, writable, address, long, prefixRead, room, mValid, mWidth, mReadOnly, mAddress, mLength,
          mRead, sValid, sWidth, sReadOnly, sAddress, sLength, sRead, kValid, kWidth, kWritable, kAddress, kLength, kAccess,
          keyApart, messageApart, signatureApart, signatureKeyApart, stack, stackMax⟩ := permitted
        dsimp only [withHashStatics, wotsContract] at *
        obtain ⟨home4, home6, entered, enter⟩ := wotsEntry.checked memory buffer layer tree leaf message signature key formed
          valid width writable mValid mWidth mReadOnly sValid sWidth sReadOnly kValid kWidth kWritable
        have frameSetup := enterFrame_setup _ _ _ _ _ enter.setup
        have enteredFormed := enter.wellFormed
        obtain ⟨hashAt, m1, allocated1, formed1, fresh1, offset1, below1, live1, hashRoom⟩ :=
          allocate_stack (frame := wotsEntry.frame memory buffer message signature home4 home6) (size := 32) enteredFormed
            (by decide) (by decide) (by simp only [wotsEntry.frame, frameSetup.stackLimit]; omega)
            (by rw [frameSetup.stackLimit]; exact stackMax)
        have hashValid : SpanView.validate ⟨.address hashAt, 32, 1, true⟩ m1 = .ok () :=
          SpanView.validate_of_access formed1 (by simpa using hashRoom) (by decide) (by decide)
        have hashStore := storeLocal_span m1 (some ⟨.null, 0, 1, true⟩) ⟨.address hashAt, 32, 1, true⟩ 1 true hashValid
          rfl rfl
        obtain ⟨digitsAt, m2, allocated2, formed2, fresh2, offset2, below2, live2, digitsRoom⟩ :=
          allocate_stack (frame := { wotsEntry.frame memory buffer message signature home4 home6 with
              locals := (wotsEntry.frame memory buffer message signature home4 home6).locals.set 0
                (.span 1 true (some ⟨.address hashAt, 32, 1, true⟩)),
              owned := hashAt.allocation :: (wotsEntry.frame memory buffer message signature home4 home6).owned,
              stackBytes := (wotsEntry.frame memory buffer message signature home4 home6).stackBytes + stackReservation 32 })
            (size := 160) formed1 (by decide) (by decide)
            (by simp only [wotsEntry.frame, allocateStack_stackLimit allocated1, frameSetup.stackLimit]; omega)
            (by rw [allocateStack_stackLimit allocated1, frameSetup.stackLimit]; exact stackMax)
        refine invoke_loop_satisfies (α := Empty) found ?_ enter.setup (fun e => e.elim) (fun _ => True) (fun _ => 0)
          (fun _ => ?_) (fun e => e.elim)
        · cil_checked_side [valid, mValid, sValid, kValid]
        have initTrue : ($body).declared.initLocals = true := by first | rfl | decide
        simp only [wotsEntry.frame, List.set] at allocated1 allocated2
        have digitsValid : SpanView.validate ⟨.address digitsAt, 40, 4, true⟩ m2 = .ok () :=
          SpanView.validate_of_access formed2 (by simpa using digitsRoom) (by decide) (by decide)
        have digitsStore := storeLocal_span m2 (some ⟨.null, 0, 4, true⟩) ⟨.address digitsAt, 40, 4, true⟩ 4 true
          digitsValid rfl rfl
        obtain ⟨s18, cut18, sv18, sw18, swr18, sa18, sl18⟩ := SpanView.slice_bytes_from valid address width writable 20
          (by omega)
        have frame1 := (enter.frame [(base.element 1 20, 1 * 822)]).after_confined (called := [])
          (Confined.ofMemoryBelow below1 (Nat.le_refl _) (by rw [← fresh1]; exact Nat.le_of_lt live1)) formed1 (by simp)
          (by simp)
        have frame2 := frame1.after_confined (called := [])
          (Confined.ofMemoryBelow below2 (Nat.le_refl _) (by rw [← fresh2]; exact Nat.le_of_lt live2)) formed2 (by simp)
          (by simp)
        have cut18S := frame2.caller_slice formed cut18
        have bv2 := frame2.caller_valid formed valid
        have baseOld : base.allocation < memory.nextIdentity := by
          obtain ⟨reference, length, w, mode⟩ := buffer
          simp only at address
          subst address
          exact formed.form_bound (SpanView.validate_reference_valid valid (by simp at long; omega))
        have room2 : access m2 (base.element 1 20) 822 1 true = .ok () :=
          (frame2.confined.access_write _ (by simpa [Reference.element] using baseOld) 822 1).trans room
        cil_loop_advance [initTrue, allocated1, hashValid, hashStore, allocated2, digitsValid, digitsStore, cut18S, bv2,
          width, writable, show 20 ≤ buffer.length by omega]
        cil_loop_call waHolds (s18, base.element 1 20, layer, tree, (7 : W32), leaf, (0 : W32), (0 : W32))
          at wotsAddressSite [sw18, swr18, sa18]
        case $waTag:ident =>
          refine ⟨frame2.wellFormed, frame2.caller_valid formed sv18, sw18, swr18, sa18, by omega, fun i bound => ?_⟩
          simpa [Reference.element, Nat.add_assoc] using access_slice frame2.wellFormed room2 i 1 (by omega) (by omega)
        have roomC : access called (base.element 1 20) 822 1 true = .ok () :=
          (calledFrame.confined.access_write _ (by simpa [Reference.element] using baseOld) 822 1).trans room
        obtain ⟨s40, cut40, sv40, sw40, swr40, sa40, sl40⟩ := SpanView.slice_bytes_from valid address width writable 42
          (by omega)
        have mReadC : read called messageAt 20 1 = .ok M :=
          calledFrame.confined.read_apart formed mRead (fun entry member => by
            simp only [List.mem_singleton] at member; subst member
            exact apart_inside messageApart (by omega))
        have mLen : M.length = 20 := read_length mRead
        have acc40 : access called (base.element 1 42) M.length 1 true = .ok () := by
          rw [mLen]
          simpa [Reference.element, Nat.add_assoc] using access_slice calledFrame.wellFormed roomC 22 20 (by omega) (by omega)
        obtain ⟨mw1, ww1⟩ := write_succeeds acc40
        have frameW1 := calledFrame.write ww1 ⟨(base.element 1 20, 1 * 822), by simp, by
          simp [Within, Reference.element, mLen] <;> omega⟩ (by simpa [Reference.element] using baseOld)
        have copy1 := copy_step (body := $body) (pc := 26)
          (frame := wotsEntryFrame memory buffer message signature hashAt digitsAt home4 home6 ⟨.null, 0, 1, false⟩)
          (slot := 8) rfl (calledFrame.caller_valid formed mValid) mWidth mReadOnly mAddress mLength (by decide)
          (calledFrame.caller_valid formed sv40) sw40 swr40 sa40 (by omega) mReadC ww1
        simp only [wotsEntryFrame] at copy1
        obtain ⟨t4, t4Cut, t4Length, t4Width, t4Writable⟩ := SpanView.slice_succeeds signature mw1 0 4
          (frameW1.caller_valid formed sValid) (by omega)
        have t4Valid := SpanView.slice_valid _ _ _ _ _ t4Cut
        have t4Store := storeLocal_span mw1 (some ⟨.null, 0, 1, false⟩) t4 1 false t4Valid (by rw [t4Width, sWidth])
          (by rw [t4Writable, sReadOnly])
        obtain ⟨s58, cut58, sv58, sw58, swr58, sa58, sl58⟩ := SpanView.slice_bytes_from valid address width writable 62
          (by omega)
        have t4Address : t4.reference = .address signatureAt := by
          rw [SpanView.slice_reference _ _ _ _ _ signatureAt sAddress t4Cut]; simp
        have counterRead : read mw1 signatureAt 4 1 = .ok (sigBytes.take 4) := by
          have r0 := read_slice_bytes formed sRead 0 4 (by decide) (by decide)
          simp only [Nat.add_zero, List.drop_zero] at r0
          have rc := calledFrame.confined.read_apart formed r0 (fun entry member => by
            simp only [List.mem_singleton] at member; subst member
            exact (apart_inside signatureApart (s := 20) (n := 1 * 822) (by omega)).sub (start := 0) (count := 4) (by omega))
          refine write_preserves_disjoint_read ww1 rc ?_
          rcases signatureApart with h | h | h
          · exact Or.inl (by simpa [Reference.element] using h)
          · exact Or.inr (Or.inl (by dsimp only at h ⊢; simp only [Reference.element]; omega))
          · exact Or.inr (Or.inr (by dsimp only at h ⊢; simp only [Reference.element]; omega))
        have roomW1 : access mw1 (base.element 1 20) 822 1 true = .ok () :=
          (frameW1.confined.access_write _ (by simpa [Reference.element] using baseOld) 822 1).trans room
        have cLen : (sigBytes.take 4).length = 4 := read_length counterRead
        have acc58 : access mw1 (base.element 1 62) (sigBytes.take 4).length 1 true = .ok () := by
          rw [cLen]
          simpa [Reference.element, Nat.add_assoc] using access_slice frameW1.wellFormed roomW1 42 4 (by omega) (by omega)
        obtain ⟨mw2, ww2⟩ := write_succeeds acc58
        have frameW2 := frameW1.write ww2 ⟨(base.element 1 20, 1 * 822), by simp, by
          simp [Within, Reference.element, cLen] <;> omega⟩ (by simpa [Reference.element] using baseOld)
        have copy2 := copy_step (body := $body) (pc := 36)
          (frame := wotsEntryFrame memory buffer message signature hashAt digitsAt home4 home6 t4)
          (slot := 3) rfl t4Valid (by rw [t4Width, sWidth]) (by rw [t4Writable, sReadOnly]) t4Address t4Length
          (by decide) (frameW1.caller_valid formed sv58) sw58 swr58 sa58 (by omega) counterRead ww2
        simp only [wotsEntryFrame] at copy2
        obtain ⟨s62, cut62, s62Length, s62Width, s62Writable⟩ := SpanView.slice_succeeds buffer mw2 0 66
          (frameW2.caller_valid formed valid) (by omega)
        have s62Valid := SpanView.slice_valid _ _ _ _ _ cut62
        have readOnlyStep : modelStep (some (.memory .spanReadOnly)) $body 41
            (wotsEntryFrame memory buffer message signature hashAt digitsAt home4 home6 t4) [.bufferSpan s62] mw2 =
            .ok (.next 42 [.bufferSpan s62.asReadOnly] (wotsEntryFrame memory buffer message signature hashAt digitsAt home4
              home6 t4) mw2) := by
          rw [modelStep_memory]
          simp [unspecifiedOperands, viewOperandCount, viewOperands, spanView, CIL.MemoryOp.argumentCount,
            Value.hasUnspecified, staticInstruction, memoryInstruction, otherMemoryInstruction, s62Valid, checkedAt,
            Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
        simp only [wotsEntryFrame] at readOnlyStep
        have hashAcc2 : access m2 hashAt 32 1 true = .ok () := by
          rw [below2.access hashAt live1]; exact hashRoom
        have hashAccW2 : access mw2 hashAt 32 1 true = .ok () :=
          write_preserves_access ww2 (write_preserves_access ww1
            ((confined.access_write hashAt (formed2.access_bound hashAcc2) 32 1).trans hashAcc2))
        have hashValid2 : SpanView.validate ⟨.address hashAt, 32, 1, true⟩ mw2 = .ok () :=
          SpanView.validate_of_access frameW2.wellFormed (by simpa using hashAccW2) (by decide) (by decide)
        cil_loop_advance [hashValid2, calledFrame.caller_valid formed valid, frameW1.caller_valid formed valid,
          frameW2.caller_valid formed valid, frameW1.caller_valid formed sValid, frameW1.caller_slice formed cut58,
          calledFrame.caller_slice formed cut40, width, writable, sWidth, sReadOnly, copy1, t4Cut, t4Store, copy2, cut62,
          readOnlyStep, show 42 ≤ buffer.length by omega, show 62 ≤ buffer.length by omega,
          show 0 ≤ signature.length by omega, show 4 ≤ signature.length - 0 by omega,
          show 0 ≤ buffer.length by omega, show 66 ≤ buffer.length - 0 by omega]
        have roomW2 : access mw2 (base.element 1 20) 822 1 true = .ok () :=
          (frameW2.confined.access_write _ (by simpa [Reference.element] using baseOld) 822 1).trans room
        have rP2 : read mw2 base 20 1 = .ok P :=
          frameW2.confined.read_apart formed prefixRead (fun entry member => by
            simp only [List.mem_singleton] at member; subst member
            exact Or.inr (Or.inl (by simp [Reference.element])))
        have addrW := (returned.after_write_apart ww1 (Or.inr (Or.inl (by
          dsimp only; simp only [Reference.element, addressBytes_length]; omega)))).after_write_apart ww2
          (Or.inr (Or.inl (by dsimp only; simp only [Reference.element, addressBytes_length]; omega)))
        have rAddr : read mw2 { base with offset := base.offset + 20 } 22 1 = .ok (addressBytes layer tree 7 leaf 0 0) := by
          have r := addrW.read frameW2.wellFormed (by decide)
            (access_slice_zero frameW2.wellFormed roomW2 _ (by rw [addressBytes_length]; decide)
              (by rw [addressBytes_length]; decide))
          rw [addressBytes_length] at r
          simpa [elementBytes_one, Reference.element] using r
        have rMsg : read mw2 { base with offset := base.offset + (20 + 22) } 20 1 = .ok M := by
          have r := write_readback _ _ _ _ _ ww1
          rw [mLen] at r
          have r2 := write_preserves_disjoint_read ww2 r (Or.inr (Or.inl (by simp [Reference.element])))
          simpa [Reference.element] using r2
        have rCnt : read mw2 { base with offset := base.offset + (20 + 22 + 20) } 4 1 = .ok (sigBytes.take 4) := by
          have r := write_readback _ _ _ _ _ ww2
          rw [cLen] at r
          simpa [Reference.element] using r
        have whole := read_append_of_wellFormed frameW2.wellFormed (read_append_of_wellFormed frameW2.wellFormed
          (read_append_of_wellFormed frameW2.wellFormed rP2 rAddr) rMsg) rCnt
        have s62Address : s62.reference = .address base := by
          rw [SpanView.slice_reference _ _ _ _ _ base address cut62]; simp
        have roEq : s62.asReadOnly = (⟨.address base, 66, 1, false⟩ : SpanView) := by
          obtain ⟨r, l, w, wr⟩ := s62
          simp only at s62Address s62Length s62Width
          subst s62Address s62Length s62Width
          rw [width]; rfl
        have roValid : (⟨.address base, 66, 1, false⟩ : SpanView).validate mw2 = .ok () := by
          rw [← roEq]; first | exact s62Valid | simpa [SpanView.validate, SpanView.asReadOnly] using s62Valid
        rw [roEq]
        have worldE := enterFrame_preserves_static_world _ _ _ _ _ _ formed world enter.setup
        have world1 := allocateStack_preserves_static_world enteredFormed worldE allocated1
        have world2 := allocateStack_preserves_static_world formed1 world1 allocated2
        have worldW2 := world_after_write ww2 (world_after_write ww1
          (hash_world_invoke frame2.wellFormed world2 invoked))
        refine CIL.Safety.loop_terminates_call keccakHolds
          (⟨⟨.address base, 66, 1, false⟩, ⟨.address hashAt, 32, 1, true⟩, base, hashAt,
            P ++ addressBytes layer tree 7 leaf 0 0 ++ M ++ sigBytes.take 4⟩ : Nethermind.PQ.Hashing.Keccak256Call)
          (by cil_lookup [wotsEntryFrame]) wotsKeccakSite.call
          (by cil_checked_step_normalized [CIL.truth, roValid, hashValid2]) (by rfl) ?_ ?_
        · have bytesLength := read_length whole
          have limitW2 : mw2.stackLimit = memory.stackLimit := by
            rw [write_stackLimit ww2, write_stackLimit ww1, invoke_preserves_stackLimit _ _ _ _ _ _ _ invoked,
              allocateStack_stackLimit allocated2, allocateStack_stackLimit allocated1, frameSetup.stackLimit]
          refine ⟨frameW2.wellFormed, rounds_world worldW2, roValid, rfl, rfl, rfl, ?_, ?_, hashValid2, rfl, rfl, rfl, Nat.le_refl _, hashAccW2,
            by rw [limitW2]; exact Nat.le_trans (by decide) stack, by rw [limitW2]; exact stackMax⟩
          · rw [bytesLength]
          · rw [bytesLength]; exact whole
        intro mk outK callK
        obtain ⟨_, invokedK⟩ := callK.invoked
        have confinedK := callK.framed
        have hashedK := callK.post
        clear callK
        dsimp only [Nethermind.PQ.Hashing.keccak256Contract] at hashedK confinedK ⊢
        rw [keccak256Bytes_eq] at hashedK
        have formedK := invoke_preserves_wellFormed _ _ _ _ _ _ _ frameW2.wellFormed invokedK
        have homeBounds : ∀ id ∈ [home4.allocation, home6.allocation],
            memory.nextIdentity ≤ id ∧ id < entered.nextIdentity := fun id member =>
          frameSetup.fresh.2 id (by simpa [wotsEntry.frame] using member)
        have h4 := homeBounds home4.allocation (by simp)
        have h6 := homeBounds home6.allocation (by simp)
        have enteredGrows : memory.nextIdentity ≤ entered.nextIdentity := Nat.le_of_lt (Nat.lt_of_le_of_lt h4.1 h4.2)
        have hashNe4 : hashAt.allocation ≠ home4.allocation := Nat.ne_of_gt (fresh1 ▸ h4.2)
        have hashNe6 : hashAt.allocation ≠ home6.allocation := Nat.ne_of_gt (fresh1 ▸ h6.2)
        have frameK := frameW2.after_owned confinedK formedK (fresh := [(hashAt, 32)])
          (fun entry member => ⟨entry, List.mem_append_left _ member, by simp [Within]⟩)
          (fun entry member => by
            simp only [List.mem_singleton] at member; subst member; dsimp only; rw [fresh1]; exact enteredGrows)
          (fun index kind home slot entry member => by
            simp only [List.mem_singleton] at member; subst member
            rcases index with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | index <;> simp [wotsEntry.frame] at slot
            all_goals (obtain ⟨-, rfl⟩ := slot; dsimp only; first | exact hashNe4.symm | exact hashNe6.symm))
        have digitsAccW2 : access mw2 digitsAt 160 1 true = .ok () :=
          write_preserves_access ww2 (write_preserves_access ww1
            ((confined.access_write digitsAt (formed2.access_bound digitsRoom) 160 1).trans digitsRoom))
        have digitsAccK : access mk digitsAt 160 1 true = .ok () :=
          (confinedK.access_write digitsAt (frameW2.wellFormed.access_bound digitsAccW2) 160 1).trans digitsAccW2
        have digitsValidK : SpanView.validate ⟨.address digitsAt, 40, 4, true⟩ mk = .ok () :=
          SpanView.validate_of_access formedK (by simpa using digitsAccK) (by decide) (by decide)
        have hashValidK : SpanView.validate ⟨.address hashAt, 32, 1, true⟩ mk = .ok () :=
          SpanView.validate_of_access formedK (by simpa using read_access hashedK) (by decide) (by decide)
        have hashROValidK : SpanView.validate ⟨.address hashAt, 32, 1, false⟩ mk = .ok () :=
          SpanView.validate_of_access formedK (by simpa using read_access hashedK) (by decide) (by decide)
        have readOnlyK : modelStep (some (.memory .spanReadOnly)) $body 45
            (wotsEntryFrame memory buffer message signature hashAt digitsAt home4 home6 t4)
            [.bufferSpan ⟨.address hashAt, 32, 1, true⟩] mk =
            .ok (.next 46 [.bufferSpan ⟨.address hashAt, 32, 1, false⟩] (wotsEntryFrame memory buffer message signature
              hashAt digitsAt home4 home6 t4) mk) := by
          rw [modelStep_memory]
          simp [unspecifiedOperands, viewOperandCount, viewOperands, spanView, CIL.MemoryOp.argumentCount,
            Value.hasUnspecified, staticInstruction, memoryInstruction, otherMemoryInstruction, hashValidK, checkedAt,
            Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure, SpanView.asReadOnly]
        simp only [wotsEntryFrame] at readOnlyK
        cil_loop_advance [hashValidK, hashROValidK, digitsValidK, readOnlyK]
        refine CIL.Safety.loop_terminates_call digitsHolds
          ((⟨.address hashAt, 32, 1, false⟩, ⟨.address digitsAt, 40, 4, true⟩, digitsAt,
            keccakBytes (P ++ addressBytes layer tree 7 leaf 0 0 ++ M ++ sigBytes.take 4)) :
            SpanView × SpanView × Reference × List (BitVec 8))
          (by cil_lookup [wotsEntryFrame]) wotsDigitsSite.call
          (by cil_checked_step_normalized [CIL.truth, hashROValidK, digitsValidK]) (by rfl) ?_ ?_
        · refine ⟨formedK, hashROValidK, rfl, ⟨rfl, by simp [keccak_length], ?_⟩, by simp [keccak_length], digitsValidK, rfl,
            rfl, rfl, Nat.le_refl _, fun i bound => ?_, fun _ eq => ?_⟩
          · exact Contents.of_read formedK (by decide) (alignment := 1) (by simpa [elementBytes_one, keccak_length] using hashedK)
          · simpa [Reference.element] using access_slice formedK digitsAccK (4 * (0 + i)) 4 (by decide) (by omega)
          · cases eq
            exact Or.inl (Nat.ne_of_lt (by rw [fresh2]; exact live1))
        intro mD sumD callD
        obtain ⟨_, invokedD⟩ := callD.invoked
        have confinedD := callD.framed
        have digitsD := callD.post
        clear callD
        dsimp only [digitsContract] at digitsD confinedD ⊢
        obtain ⟨digitsContents, sumEq⟩ := digitsD
        subst sumEq
        have formedD := invoke_preserves_wellFormed _ _ _ _ _ _ _ formedK invokedD
        have hashBelow : entered.nextIdentity < m1.nextIdentity := by rw [← fresh1]; exact live1
        have digitsNe4 : digitsAt.allocation ≠ home4.allocation :=
          Nat.ne_of_gt (by rw [fresh2]; exact Nat.lt_trans h4.2 hashBelow)
        have digitsNe6 : digitsAt.allocation ≠ home6.allocation :=
          Nat.ne_of_gt (by rw [fresh2]; exact Nat.lt_trans h6.2 hashBelow)
        have frameD := frameK.after_owned confinedD formedD (fresh := [(digitsAt, 4 * 40)])
          (fun entry member => ⟨entry, List.mem_append_left _ member, by simp [Within]⟩)
          (fun entry member => by
            simp only [List.mem_singleton] at member; subst member; dsimp only; rw [fresh2]
            exact Nat.le_trans enteredGrows (Nat.le_of_lt hashBelow))
          (fun index kind home slot entry member => by
            simp only [List.mem_singleton] at member; subst member
            rcases index with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | index <;> simp [wotsEntry.frame] at slot
            all_goals (obtain ⟨-, rfl⟩ := slot; dsimp only; first | exact digitsNe4.symm | exact digitsNe6.symm))
        generalize totalDef : (digitList (keccakBytes (P ++ addressBytes layer tree 7 leaf 0 0 ++ M ++ sigBytes.take 4))
          40).sum = total
        by_cases ok : total = 375#32
        · have worldK := hash_world_invoke frameW2.wellFormed worldW2 invokedK
          have worldD := hash_world_invoke formedK worldK invokedD
          have limitD : mD.stackLimit = memory.stackLimit := by
            rw [invoke_preserves_stackLimit _ _ _ _ _ _ _ invokedD, invoke_preserves_stackLimit _ _ _ _ _ _ _ invokedK,
              write_stackLimit ww2, write_stackLimit ww1, invoke_preserves_stackLimit _ _ _ _ _ _ _ invoked,
              allocateStack_stackLimit allocated2, allocateStack_stackLimit allocated1, frameSetup.stackLimit]
          have digitsAccD : access mD digitsAt 160 1 true = .ok () :=
            (confinedD.access_write digitsAt (formedK.access_bound digitsAccK) 160 1).trans digitsAccK
          obtain ⟨endsAt, m3, allocated3, formed3, fresh3, offset3, below3, live3, endsRoom⟩ :=
            allocate_stack (frame := wotsEntryFrame memory buffer message signature hashAt digitsAt home4 home6 t4)
              (size := 800) formedD (by decide) (by decide) (by simp only [wotsEntryFrame, limitD]; omega)
              (by rw [limitD]; exact stackMax)
          simp only [wotsEntryFrame] at allocated3
          have endsValid : SpanView.validate ⟨.address endsAt, 800, 1, true⟩ m3 = .ok () :=
            SpanView.validate_of_access formed3 (by simpa using endsRoom) (by decide) (by decide)
          have endsStore := storeLocal_span m3 (some ⟨.null, 0, 1, true⟩) ⟨.address endsAt, 800, 1, true⟩ 1 true
            endsValid rfl rfl
          have frameE := (CIL.Safety.LoopFrame.mk (frameD.confined.widen
              (large := [(base.element 1 20, 1 * 822), (keyAt, 1 * 20)]) (by simp)) frameD.wellFormed frameD.homes
              frameD.snapshots).after_confined (called := [])
            (Confined.ofMemoryBelow below3 (Nat.le_refl _) (by rw [← fresh3]; exact Nat.le_of_lt live3)) formed3
            (by simp) (by simp)
          have digitsYoung : memory.nextIdentity ≤ digitsAt.allocation := by
            rw [fresh2]; exact Nat.le_trans enteredGrows (Nat.le_of_lt hashBelow)
          have endsAfterDigits : digitsAt.allocation < endsAt.allocation := by
            rw [fresh3]; exact formedD.access_bound digitsAccD
          have endsYoung : memory.nextIdentity ≤ endsAt.allocation := Nat.le_trans digitsYoung (Nat.le_of_lt endsAfterDigits)
          have endsNe4 : home4.allocation ≠ endsAt.allocation :=
            Nat.ne_of_lt (Nat.lt_trans (by rw [fresh2]; exact Nat.lt_trans h4.2 hashBelow) endsAfterDigits)
          have endsNe6 : home6.allocation ≠ endsAt.allocation :=
            Nat.ne_of_lt (Nat.lt_trans (by rw [fresh2]; exact Nat.lt_trans h6.2 hashBelow) endsAfterDigits)
          refine loop_terminates_then
            (outerHeader memory buffer message signature base keyAt hashAt digitsAt endsAt home4 home6)
            (fun s => s.values.1.toNat ≤ 40 ∧ s.memory.stackLimit = memory.stackLimit ∧
              StaticWorldValid (hashDescriptors (Extracted.program ++ rest)) s.memory ∧
              (s.values.1.toNat = 0 ∨ read s.memory endsAt (20 * s.values.1.toNat) 1 =
                .ok (wotsEnds P layer tree leaf (digitList (wotsHash P layer tree leaf M (sigBytes.take 4)) 40) sigBytes
                  s.values.1.toNat)) ∧
              access s.memory endsAt 800 1 true = .ok () ∧ access s.memory digitsAt 160 1 true = .ok () ∧
              Contents s.memory digitsAt 4 (digitList (wotsHash P layer tree leaf M (sigBytes.take 4)) 40))
            (fun s => 40 - s.values.1.toNat) (fun outer => ?_) (fun s inv recurse => ?_)
          · cil_loop_recurse outer ((0 : W32), t4, (⟨.null, 0, 1, true⟩ : SpanView), (0 : W32))
              [initTrue, allocated3, endsValid, endsStore, ok]
            case invariant =>
              dsimp only
              refine ⟨by decide, (storeLocal_stackLimit storing).trans ((allocateStack_stackLimit allocated3).trans limitD),
                storeLocal_preserves_static_world _ _ _ _ _ _
                  (allocateStack_preserves_static_world formedD worldD allocated3) storing,
                Or.inl rfl, storeLocal_bytes_access storing endsRoom, storeLocal_bytes_access storing
                  (by rw [below3.access digitsAt (formedD.access_bound digitsAccD)]; exact digitsAccD), fun index x found => ?_⟩
              have loaded := digitsContents index x found
              have old := formedD.access_bound (read_access loaded)
              exact storeLocal_bytes_read (r := digitsAt.element 4 index) storing digitsNe4
                (by rw [below3.read _ old]; exact loaded)
          · obtain ⟨⟨i, tmp, value, j⟩, sm, frame⟩ := s
            obtain ⟨bounded, limit, worldM, endsRead, endsAccess, digitsAccess, digitsC⟩ := inv
            dsimp only at bounded limit worldM endsRead endsAccess digitsAccess digitsC recurse ⊢
            have small : (40 : W32).toNat < 2 ^ 31 := by decide
            by_cases go : i.toNat < 40
            · have endsStart : (i * 20).toNat = 20 * i.toNat := by
                simp only [BitVec.toNat_mul]
                rw [show (20 : W32).toNat = 20 from rfl, Nat.mod_eq_of_lt (by omega : i.toNat * 20 < 2 ^ 32)]
                omega
              have sigStart : (4 + i * 20).toNat = 4 + 20 * i.toNat := by
                simp only [BitVec.toNat_add, BitVec.toNat_mul]
                rw [show (20 : W32).toNat = 20 from rfl, show (4 : W32).toNat = 4 from rfl,
                  Nat.mod_eq_of_lt (by omega : i.toNat * 20 < 2 ^ 32),
                  Nat.mod_eq_of_lt (by omega : 4 + i.toNat * 20 < 2 ^ 32)]
                omega
              have endsValidS : SpanView.validate ⟨.address endsAt, 800, 1, true⟩ sm = .ok () :=
                SpanView.validate_of_access frame.wellFormed (by simpa using endsAccess) (by decide) (by decide)
              obtain ⟨value', valueCut, valueLength, valueWidth, valueWritable⟩ :=
                SpanView.slice_succeeds ⟨.address endsAt, 800, 1, true⟩ sm (i * 20).toNat 20 endsValidS
                  (by rw [endsStart]; dsimp only; omega)
              have valueValid := SpanView.slice_valid _ _ _ _ _ valueCut
              have valueAddress : value'.reference = .address { endsAt with offset := endsAt.offset + 20 * i.toNat } := by
                have r := SpanView.slice_reference _ _ _ _ _ endsAt rfl valueCut
                rw [endsStart] at r
                simpa using r
              have valueValidAt : ∀ m' : Memory, m'.WellFormed → access m' endsAt 800 1 true = .ok () →
                  value'.validate m' = .ok () := by
                intro m' formed' acc'
                have e : value' = ⟨.address { endsAt with offset := endsAt.offset + 20 * i.toNat }, value'.length,
                    value'.width, value'.writable⟩ := by rw [← valueAddress]
                rw [e]
                exact SpanView.validate_of_access formed' (by
                    simp only [valueLength, valueWidth, valueWritable]
                    exact access_slice formed' acc' (20 * i.toNat) 20 (by decide) (by omega))
                  (by simp [valueWidth]) (by rw [valueLength]; decide)
              obtain ⟨tmp', tmpCut, tmpLength, tmpWidth, tmpWritable⟩ :=
                SpanView.slice_succeeds signature memory (4 + i * 20).toNat 20 sValid (by rw [sigStart, sLength]; omega)
              have tmpCutS := frame.caller_slice formed tmpCut
              have tmpValidS := frame.caller_valid formed (SpanView.slice_valid _ _ _ _ _ tmpCut)
              have tmpAddress : tmp'.reference =
                  .address { signatureAt with offset := signatureAt.offset + (4 + 20 * i.toNat) } := by
                have r := SpanView.slice_reference _ _ _ _ _ signatureAt sAddress tmpCut
                rw [sigStart, sWidth] at r
                simpa using r
              have chunkRead : read sm { signatureAt with offset := signatureAt.offset + (4 + 20 * i.toNat) } 20 1 =
                  .ok ((sigBytes.drop (4 + 20 * i.toNat)).take 20) := by
                have r0 := read_slice_bytes formed sRead (4 + 20 * i.toNat) 20 (by decide) (by omega)
                exact frame.confined.read_apart formed r0 (fun entry member => by
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
                  rcases member with rfl | rfl
                  · exact (apart_inside signatureApart (s := 20) (n := 1 * 822) (by omega)).sub
                      (start := 4 + 20 * i.toNat) (count := 20) (by omega)
                  · exact signatureKeyApart.sub (start := 4 + 20 * i.toNat) (count := 20) (by omega))
              have chunkLen : ((sigBytes.drop (4 + 20 * i.toNat)).take 20).length = 20 := read_length chunkRead
              have accC : access sm { endsAt with offset := endsAt.offset + 20 * i.toNat }
                  ((sigBytes.drop (4 + 20 * i.toNat)).take 20).length 1 true = .ok () := by
                rw [chunkLen]; exact access_slice frame.wellFormed endsAccess (20 * i.toNat) 20 (by decide) (by omega)
              obtain ⟨mc, wc⟩ := write_succeeds accC
              have copy := copy_step (body := $body) (pc := 79)
                (frame := wotsFrame memory buffer message signature hashAt digitsAt endsAt home4 home6 tmp' value')
                (slot := 3) rfl tmpValidS (by rw [tmpWidth, sWidth]) (by rw [tmpWritable, sReadOnly]) tmpAddress
                tmpLength (by decide) valueValid (by rw [valueWidth]) (by rw [valueWritable]) valueAddress
                (by rw [valueLength]; try exact Nat.le_refl _) chunkRead wc
              simp only [wotsFrame] at copy
              have frameC := frame.write_owned wc (owner := endsAt) (size := 800)
                ⟨rfl, Nat.le_add_right _ _, by dsimp only; rw [chunkLen]; omega⟩ endsYoung
                (fun index kind home slot => by
                  rcases index with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | index <;> simp at slot
                  all_goals (obtain ⟨-, rfl⟩ := slot; first | exact endsNe4 | exact endsNe6))
              have digitsCC : Contents mc digitsAt 4 (digitList (wotsHash P layer tree leaf M (sigBytes.take 4)) 40) :=
                fun index x found => write_preserves_disjoint_read wc (digitsC index x found)
                  (Or.inl (Nat.ne_of_lt endsAfterDigits))
              have digitsAccC := write_preserves_access wc digitsAccess
              have digitsValidC : SpanView.validate ⟨.address digitsAt, 40, 4, true⟩ mc = .ok () :=
                SpanView.validate_of_access frameC.wellFormed (by simpa using digitsAccC) (by decide) (by decide)
              obtain ⟨d, dFound⟩ : ∃ d, (digitList (wotsHash P layer tree leaf M (sigBytes.take 4)) 40)[i.toNat]? = some d :=
                ⟨_, List.getElem?_eq_getElem (by simp [digitList]; exact go)⟩
              have digitsSpan : SpanContents mc ⟨.address digitsAt, 40, 4, true⟩ 4
                  (digitList (wotsHash P layer tree leaf M (sigBytes.take 4)) 40) := ⟨rfl, by simp [digitList], digitsCC⟩
              obtain ⟨element, elementAt, loaded⟩ := digitsSpan.load digitsValidC (by decide) dFound
              have loadedW : loadValue mc (.address element) 4 = .ok (.i32 d) := by
                simpa [numericOfWidth] using loaded
              clear loaded
              obtain ⟨ms, storing6, frameS, belowS⟩ := frameC.store 6 (.i32 d) rfl
              have dSmall : d.toNat < 16 := by
                have member := List.mem_of_getElem? dFound
                simp only [digitList, List.mem_map] at member
                obtain ⟨k, -, rfl⟩ := member
                simp only [digit, BitVec.toNat_ofNat]
                omega
              have chunkW : read mc { endsAt with offset := endsAt.offset + 20 * i.toNat } 20 1 =
                  .ok ((sigBytes.drop (4 + 20 * i.toNat)).take 20) := by
                have r := write_readback _ _ _ _ _ wc
                rw [chunkLen] at r
                exact r
              have load4 := frame.load 4
              have load4C := frameC.load 4
              refine loop_terminates_then
                (innerHeader memory buffer message signature base keyAt hashAt digitsAt endsAt home4 home6)
                (fun t => t.values.1 = i ∧ t.values.2.1 = tmp' ∧ t.values.2.2.1 = value' ∧
                  d.toNat ≤ t.values.2.2.2.toNat ∧ t.values.2.2.2.toNat ≤ 15 ∧ t.memory.stackLimit = memory.stackLimit ∧
                  StaticWorldValid (hashDescriptors (Extracted.program ++ rest)) t.memory ∧
                  (i.toNat = 0 ∨ read t.memory endsAt (20 * i.toNat) 1 =
                    .ok (wotsEnds P layer tree leaf (digitList (wotsHash P layer tree leaf M (sigBytes.take 4)) 40) sigBytes
                      i.toNat)) ∧
                  read t.memory { endsAt with offset := endsAt.offset + 20 * i.toNat } 20 1 =
                    .ok ((List.range' d.toNat (t.values.2.2.2.toNat - d.toNat)).foldl
                      (fun v k => chainStep P layer tree leaf i (BitVec.ofNat 32 k) v)
                      ((sigBytes.drop (4 + 20 * i.toNat)).take 20)) ∧
                  access t.memory endsAt 800 1 true = .ok () ∧ access t.memory digitsAt 160 1 true = .ok () ∧
                  Contents t.memory digitsAt 4 (digitList (wotsHash P layer tree leaf M (sigBytes.take 4)) 40))
                (fun t => 15 - t.values.2.2.2.toNat) (fun inner => ?_) (fun t tinv innerRecurse => ?_)
              · cil_loop_recurse inner (i, tmp', value', d)
                  [wotsFrame, int_lt (index := i) small (by simpa using go), load4, load4C, endsValidS, valueCut, tmpCutS, copy,
                    elementAt, loadedW, digitsValidC, storing6, frame.caller_valid formed sValid, sWidth, sReadOnly,
                    show (i * 20).toNat ≤ 800 by rw [endsStart]; omega, show 20 ≤ 800 - (i * 20).toNat by rw [endsStart]; omega,
                    show (4 + i * 20).toNat ≤ signature.length by rw [sigStart, sLength]; omega,
                    show 20 ≤ signature.length - (4 + i * 20).toNat by rw [sigStart, sLength]; omega,
                    show i.toNat < 40 from go]
                case invariant =>
                  dsimp only
                  refine ⟨rfl, rfl, rfl, Nat.le_refl _, by omega,
                    (storeLocal_stackLimit storing6).trans ((write_stackLimit wc).trans limit),
                    storeLocal_preserves_static_world _ _ _ _ _ _ (world_after_write wc worldM) storing6, ?_, ?_,
                    storeLocal_bytes_access storing6 (write_preserves_access wc endsAccess),
                    storeLocal_bytes_access storing6 digitsAccC, fun index x found => ?_⟩
                  · rcases endsRead with zero | prefixEnds
                    · exact Or.inl zero
                    · exact Or.inr (storeLocal_bytes_read storing6 endsNe6.symm
                        (write_preserves_disjoint_read wc prefixEnds (Or.inr (Or.inl (Nat.le_refl _)))))
                  · simpa using storeLocal_bytes_read (r := { endsAt with offset := endsAt.offset + 20 * i.toNat })
                      storing6 endsNe6.symm chunkW
                  · exact storeLocal_bytes_read (r := digitsAt.element 4 index) storing6 digitsNe6
                      (digitsCC index x found)
              · obtain ⟨⟨ti, ttmp, tvalue, tj⟩, tm, tframe⟩ := t
                obtain ⟨tiEq, tmpEq, valueEq, dLe, jLe, tlimit, worldT, tprefix, tchain, tends, tdigitsAcc, tdigits⟩ := tinv
                dsimp only at tiEq tmpEq valueEq dLe jLe tlimit worldT tprefix tchain tends tdigitsAcc tdigits
                subst ti ttmp tvalue
                dsimp only [innerHeader] at innerRecurse ⊢
                have small15 : (15 : W32).toNat < 2 ^ 31 := by decide
                have digitsNeBase : digitsAt.allocation ≠ base.allocation :=
                  Nat.ne_of_gt (Nat.lt_of_lt_of_le baseOld digitsYoung)
                have endsNeBase : endsAt.allocation ≠ base.allocation := Nat.ne_of_gt (Nat.lt_of_lt_of_le baseOld endsYoung)
                obtain ⟨chainV, chainVDef⟩ : ∃ v, v = (List.range' d.toNat (tj.toNat - d.toNat)).foldl
                    (fun v k => chainStep P layer tree leaf i (BitVec.ofNat 32 k) v)
                    ((sigBytes.drop (4 + 20 * i.toNat)).take 20) := ⟨_, rfl⟩
                rw [← chainVDef] at tchain
                by_cases more : tj.toNat < 15
                · have load4T := tframe.load 4
                  have load6T := tframe.load 6
                  have cut18T := tframe.caller_slice formed cut18
                  have bvT := tframe.caller_valid formed valid
                  have sv18T := tframe.caller_valid formed sv18
                  cil_loop_advance [wotsFrame, int_lt (index := tj) small15 (by simpa using more), load4T, load6T, cut18T, bvT,
                    width, writable, show 20 ≤ buffer.length by omega]
                  have roomT : access tm (base.element 1 20) 822 1 true = .ok () :=
                    (tframe.confined.access_write _ (by simpa [Reference.element] using baseOld) 822 1).trans room
                  refine CIL.Safety.loop_terminates_call waHolds (s18, base.element 1 20, layer, tree, (0 : W32), leaf, i, tj)
                    (by cil_lookup [wotsFrame]) wotsChainAddressSite.call
                    (by cil_checked_step_normalized [CIL.truth, wotsFrame, sv18T, sw18, swr18, sa18]) (by rfl) ?_ ?_
                  · refine ⟨tframe.wellFormed, sv18T, sw18, swr18, sa18, by omega, fun k bound => ?_⟩
                    simpa [Reference.element, Nat.add_assoc] using
                      access_slice tframe.wellFormed roomT k 1 (by omega) (by omega)
                  intro mA outA callA
                  obtain ⟨_, invokedA⟩ := callA.invoked
                  have confinedA := callA.framed
                  have returnedA := callA.post
                  clear callA
                  dsimp only [writeAddressContract] at returnedA confinedA ⊢
                  have formedA := invoke_preserves_wellFormed _ _ _ _ _ _ _ tframe.wellFormed invokedA
                  have frameA := tframe.after_confined confinedA formedA
                    (fun entry member => by
                      simp only [List.mem_singleton] at member; subst member
                      exact ⟨(base.element 1 20, 1 * 822), by simp, by simp [Within]⟩)
                    (fun entry member => by
                      simp only [List.mem_singleton] at member; subst member; simpa [Reference.element] using baseOld)
                  have worldA := hash_world_invoke tframe.wellFormed worldT invokedA
                  have stackA : mA.stackLimit = memory.stackLimit :=
                    (invoke_preserves_stackLimit _ _ _ _ _ _ _ invokedA).trans tlimit
                  have chainA := confinedA.read_apart tframe.wellFormed tchain (fun entry member => by
                    simp only [List.mem_singleton] at member; subst member
                    exact Or.inl (by simpa [Reference.element] using endsNeBase))
                  have endsA := (confinedA.access_write endsAt (tframe.wellFormed.access_bound tends) 800 1).trans tends
                  have digitsAccA :=
                    (confinedA.access_write digitsAt (tframe.wellFormed.access_bound tdigitsAcc) 160 1).trans tdigitsAcc
                  have chainVLen : chainV.length = 20 := read_length chainA
                  have roomA : access mA (base.element 1 20) 822 1 true = .ok () :=
                    (frameA.confined.access_write _ (by simpa [Reference.element] using baseOld) 822 1).trans room
                  have acc40 : access mA (base.element 1 42) chainV.length 1 true = .ok () := by
                    rw [chainVLen]
                    simpa [Reference.element, Nat.add_assoc] using
                      access_slice frameA.wellFormed roomA 22 20 (by omega) (by omega)
                  obtain ⟨mw, ww⟩ := write_succeeds acc40
                  have frameW := frameA.write ww ⟨(base.element 1 20, 1 * 822), by simp, by
                    simp [Within, Reference.element, chainVLen] <;> omega⟩ (by simpa [Reference.element] using baseOld)
                  have valueValidA := valueValidAt mA formedA endsA
                  have copy := copy_step (body := $body) (pc := 100)
                    (frame := wotsFrame memory buffer message signature hashAt digitsAt endsAt home4 home6 tmp' value')
                    (slot := 5) rfl valueValidA (by rw [valueWidth]) (by rw [valueWritable]) valueAddress valueLength
                    (by decide) (frameA.caller_valid formed sv40) sw40 swr40 sa40 (by omega) chainA ww
                  have bvW := frameW.caller_valid formed valid
                  have readOnlyStep : modelStep (some (.memory .spanReadOnly)) $body 102
                      (wotsFrame memory buffer message signature hashAt digitsAt endsAt home4 home6 tmp' value')
                      [.bufferSpan buffer] mw =
                      .ok (.next 103 [.bufferSpan buffer.asReadOnly]
                        (wotsFrame memory buffer message signature hashAt digitsAt endsAt home4 home6 tmp' value') mw) := by
                    rw [modelStep_memory]
                    simp [unspecifiedOperands, viewOperandCount, viewOperands, spanView, CIL.MemoryOp.argumentCount,
                      Value.hasUnspecified, staticInstruction, memoryInstruction, otherMemoryInstruction, bvW, checkedAt,
                      Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
                  have endsW := write_preserves_access ww endsA
                  have valueValidW := valueValidAt mw frameW.wellFormed endsW
                  cil_loop_advance [wotsFrame, valueValidA, valueValidW, frameA.caller_slice formed cut40,
                    frameA.caller_valid formed valid, width, writable, copy, readOnlyStep, show 42 ≤ buffer.length by omega]
                  have rP : read mw base 20 1 = .ok P :=
                    frameW.confined.read_apart formed prefixRead (fun entry member => by
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
                      rcases member with rfl | rfl
                      · exact Or.inr (Or.inl (by simp [Reference.element]))
                      · rcases keyApart with h | h | h
                        · exact Or.inl (Ne.symm h)
                        · exact Or.inr (Or.inr (by dsimp only at h ⊢; omega))
                        · exact Or.inr (Or.inl (by dsimp only at h ⊢; omega)))
                  have roomW : access mw (base.element 1 20) 822 1 true = .ok () :=
                    (frameW.confined.access_write _ (by simpa [Reference.element] using baseOld) 822 1).trans room
                  have addrW := returnedA.after_write_apart ww (Or.inr (Or.inl (by
                    dsimp only; simp only [Reference.element, addressBytes_length]; omega)))
                  have rAddr : read mw { base with offset := base.offset + 20 } 22 1 =
                      .ok (addressBytes layer tree 0 leaf i tj) := by
                    have r := addrW.read frameW.wellFormed (by decide)
                      (access_slice_zero frameW.wellFormed roomW _ (by rw [addressBytes_length]; decide)
                        (by rw [addressBytes_length]; decide))
                    rw [addressBytes_length] at r
                    simpa [elementBytes_one, Reference.element] using r
                  have rVal : read mw { base with offset := base.offset + (20 + 22) } 20 1 = .ok chainV := by
                    have r := write_readback _ _ _ _ _ ww
                    rw [chainVLen] at r
                    simpa [Reference.element] using r
                  have whole := read_append_of_wellFormed frameW.wellFormed
                    (read_append_of_wellFormed frameW.wellFormed rP rAddr) rVal
                  rw [show buffer.asReadOnly = (⟨buffer.reference, buffer.length, buffer.width, false⟩ : SpanView) from rfl]
                  have roValid' : (⟨.address base, buffer.length, 1, false⟩ : SpanView).validate mw = .ok () := by
                    rw [← address, ← width]; first | exact bvW | simpa [SpanView.validate] using bvW
                  have worldW := world_after_write ww worldA
                  have stackW : mw.stackLimit = memory.stackLimit := (write_stackLimit ww).trans stackA
                  have valueAccW : access mw { endsAt with offset := endsAt.offset + 20 * i.toNat } 20 1 true = .ok () :=
                    access_slice frameW.wellFormed endsW (20 * i.toNat) 20 (by decide) (by omega)
                  refine CIL.Safety.loop_terminates_call thHolds ((⟨.address base, buffer.length, 1, false⟩ : SpanView),
                    base, (20 : W32), P ++ addressBytes layer tree 0 leaf i tj ++ chainV, value',
                    { endsAt with offset := endsAt.offset + 20 * i.toNat })
                    (by cil_lookup [wotsFrame]) wotsChainThSite.call
                    (by cil_checked_step_normalized [CIL.truth, wotsFrame, roValid', valueValidW, width, writable,
                      valueWidth, valueWritable, address, valueAddress])
                    (by rfl) ?_ ?_
                  · have bytesLength := read_length whole
                    refine ⟨worldW, frameW.wellFormed, roValid', rfl, rfl, rfl, ?_, ?_, ?_, valueValidW, by rw [valueWidth],
                      by rw [valueWritable], valueAddress, by rw [valueLength]; try exact Nat.le_refl _, valueAccW,
                      by rw [stackW]; exact Nat.le_trans (by decide) stack, by rw [stackW]; exact stackMax⟩
                    · rw [bytesLength]; decide
                    · rw [bytesLength]; dsimp only; omega
                    · rw [bytesLength]; exact whole
                  intro mT outT callT
                  obtain ⟨_, invokedT⟩ := callT.invoked
                  have confinedT := callT.framed
                  have returnedT := callT.post
                  clear callT
                  dsimp only [thContract] at returnedT confinedT ⊢
                  have formedT := invoke_preserves_wellFormed _ _ _ _ _ _ _ frameW.wellFormed invokedT
                  have frameT := frameW.after_owned confinedT formedT
                    (fresh := [({ endsAt with offset := endsAt.offset + 20 * i.toNat }, 1 * 20)])
                    (fun entry member => ⟨entry, List.mem_append_left _ member, by simp [Within]⟩)
                    (fun entry member => by simp only [List.mem_singleton] at member; subst member; exact endsYoung)
                    (fun index kind home slot entry member => by
                      simp only [List.mem_singleton] at member; subst member
                      rcases index with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | index <;> simp at slot
                      all_goals (obtain ⟨-, rfl⟩ := slot; first | exact endsNe4 | exact endsNe6))
                  have cs : (tj + 1).toNat = tj.toNat + 1 := by bv_omega
                  have stepped : (List.range' d.toNat (tj.toNat + 1 - d.toNat)).foldl
                      (fun v k => chainStep P layer tree leaf i (BitVec.ofNat 32 k) v)
                      ((sigBytes.drop (4 + 20 * i.toNat)).take 20) =
                      (keccakBytes (P ++ addressBytes layer tree 0 leaf i tj ++ chainV)).take 20 := by
                    rw [show tj.toNat + 1 - d.toNat = (tj.toNat - d.toNat) + 1 by omega, List.range'_concat,
                      List.foldl_append, ← chainVDef]
                    simp only [List.foldl_cons, List.foldl_nil, Nat.one_mul,
                      show d.toNat + (tj.toNat - d.toNat) = tj.toNat by omega, chainStep, BitVec.ofNat_toNat,
                      BitVec.setWidth_eq]
                    rfl
                  have load6' := frameT.load 6
                  cil_loop_recurse innerRecurse (i, tmp', value', tj + 1) [wotsFrame, load6']
                  case invariant =>
                    dsimp only
                    have st := ‹storeLocal mT (.bytes CIL.LocalKind.word32 home6) _ = _›
                    have endsT := (confinedT.access_write endsAt (frameW.wellFormed.access_bound endsW) 800 1).trans endsW
                    have digitsW := write_preserves_access ww digitsAccA
                    have digitsT :=
                      (confinedT.access_write digitsAt (frameW.wellFormed.access_bound digitsW) 160 1).trans digitsW
                    refine ⟨rfl, rfl, rfl, by rw [cs]; omega, by rw [cs]; omega,
                      (storeLocal_stackLimit st).trans ((invoke_preserves_stackLimit _ _ _ _ _ _ _ invokedT).trans stackW),
                      storeLocal_preserves_static_world _ _ _ _ _ _
                        (hash_world_invoke frameW.wellFormed worldW invokedT) st,
                      ?_, ?_, storeLocal_bytes_access st endsT, storeLocal_bytes_access st digitsT, fun index x found => ?_⟩
                    · rcases tprefix with zero | prefixEnds
                      · exact Or.inl zero
                      · refine Or.inr (storeLocal_bytes_read st endsNe6.symm ?_)
                        have r1 := confinedA.read_apart tframe.wellFormed prefixEnds (fun entry member => by
                          simp only [List.mem_singleton] at member; subst member
                          exact Or.inl (by simpa [Reference.element] using endsNeBase))
                        have r2 := write_preserves_disjoint_read ww r1 (Or.inl (by simpa [Reference.element] using endsNeBase))
                        exact confinedT.read_apart frameW.wellFormed r2 (fun entry member => by
                          simp only [List.mem_singleton] at member; subst member
                          exact Or.inr (Or.inl (Nat.le_refl _)))
                    · rw [cs, stepped]
                      exact storeLocal_bytes_read (r := { endsAt with offset := endsAt.offset + 20 * i.toNat }) st
                        endsNe6.symm returnedT
                    · have r1 := confinedA.read_apart tframe.wellFormed (tdigits index x found) (fun entry member => by
                        simp only [List.mem_singleton] at member; subst member
                        exact Or.inl (by simpa [Reference.element] using digitsNeBase))
                      have r2 := write_preserves_disjoint_read ww r1 (Or.inl (by simpa [Reference.element] using digitsNeBase))
                      have r3 := confinedT.read_apart frameW.wellFormed r2 (fun entry member => by
                        simp only [List.mem_singleton] at member; subst member
                        exact Or.inl (Nat.ne_of_lt endsAfterDigits))
                      exact storeLocal_bytes_read (r := digitsAt.element 4 index) st digitsNe6 r3
                  case measure =>
                    dsimp only
                    rw [cs]
                    omega
                · have j15 : tj = (15 : W32) := BitVec.eq_of_toNat_eq (by simp; omega)
                  subst j15
                  have stays : ¬ (15 : W32).toInt < (15 : W32).toInt := Int.lt_irrefl _
                  have cs : (i + 1).toNat = i.toNat + 1 := by bv_omega
                  have load4T := tframe.load 4
                  have load6T := tframe.load 6
                  have endChain : chainEnd P layer tree leaf (BitVec.ofNat 32 i.toNat)
                      ((digitList (wotsHash P layer tree leaf M (sigBytes.take 4)) 40).getD i.toNat 0).toNat
                      ((sigBytes.drop (4 + 20 * i.toNat)).take 20) = chainV := by
                    rw [chainVDef, List.getD_eq_getElem?_getD, dFound, Option.getD_some, BitVec.ofNat_toNat,
                      BitVec.setWidth_eq]
                    rfl
                  cil_loop_recurse recurse (i + 1, tmp', value', (15 : W32)) [wotsFrame, stays, load4T, load6T]
                  case invariant =>
                    dsimp only
                    have st := ‹storeLocal tm (.bytes CIL.LocalKind.word32 home4) _ = _›
                    refine ⟨by rw [cs]; omega, (storeLocal_stackLimit st).trans tlimit,
                      storeLocal_preserves_static_world _ _ _ _ _ _ worldT st, Or.inr ?_,
                      storeLocal_bytes_access st tends, storeLocal_bytes_access st tdigitsAcc, fun index x found => ?_⟩
                    · rw [cs, show 20 * (i.toNat + 1) = 20 * i.toNat + 20 by omega, wotsEnds_succ, endChain]
                      refine storeLocal_bytes_read st endsNe4.symm ?_
                      rcases tprefix with zero | prefixEnds
                      · simpa [zero, wotsEnds] using tchain
                      · exact read_append_of_wellFormed tframe.wellFormed prefixEnds tchain
                    · exact storeLocal_bytes_read (r := digitsAt.element 4 index) st digitsNe4 (tdigits index x found)
                  case measure =>
                    dsimp only
                    rw [cs]
                    omega
            · have i36 : i = (40 : W32) := BitVec.eq_of_toNat_eq (by simp; omega)
              subst i36
              have stays : ¬ (40 : W32).toInt < (40 : W32).toInt := Int.lt_irrefl _
              rcases endsRead with h0 | endsAll
              · simp at h0
              have endsAllS : read sm endsAt 800 1 = .ok
                  (wotsEnds P layer tree leaf (digitList (wotsHash P layer tree leaf M (sigBytes.take 4)) 40) sigBytes 40) := by
                simpa using endsAll
              have keyOld : keyAt.allocation < memory.nextIdentity := formed.access_bound kAccess
              have endsNeBase : endsAt.allocation ≠ base.allocation := Nat.ne_of_gt (Nat.lt_of_lt_of_le baseOld endsYoung)
              have sv18S := frame.caller_valid formed sv18
              cil_loop_advance [wotsFrame, stays, show ¬ ((40 : Int) < 40) by decide, frame.caller_slice formed cut18, frame.caller_valid formed valid, width,
                writable, show 20 ≤ buffer.length by omega]
              have roomS : access sm (base.element 1 20) 822 1 true = .ok () :=
                (frame.confined.access_write _ (by simpa [Reference.element] using baseOld) 822 1).trans room
              refine CIL.Safety.loop_terminates_call waHolds
                (s18, base.element 1 20, layer, tree, (1 : W32), leaf, (0 : W32), (0 : W32))
                (by cil_lookup [wotsFrame]) wotsKeyAddressSite.call
                (by cil_checked_step_normalized [CIL.truth, wotsFrame, sv18S, sw18, swr18, sa18]) (by rfl) ?_ ?_
              · refine ⟨frame.wellFormed, sv18S, sw18, swr18, sa18, by omega, fun k bound => ?_⟩
                simpa [Reference.element, Nat.add_assoc] using access_slice frame.wellFormed roomS k 1 (by omega) (by omega)
              intro mA outA callA
              obtain ⟨_, invokedA⟩ := callA.invoked
              have confinedA := callA.framed
              have returnedA := callA.post
              clear callA
              dsimp only [writeAddressContract] at returnedA confinedA ⊢
              have formedA := invoke_preserves_wellFormed _ _ _ _ _ _ _ frame.wellFormed invokedA
              have frameA := frame.after_confined confinedA formedA
                (fun entry member => by
                  simp only [List.mem_singleton] at member; subst member
                  exact ⟨(base.element 1 20, 1 * 822), by simp, by simp [Within]⟩)
                (fun entry member => by
                  simp only [List.mem_singleton] at member; subst member; simpa [Reference.element] using baseOld)
              have endsReadA := confinedA.read_apart frame.wellFormed endsAllS (fun entry member => by
                simp only [List.mem_singleton] at member; subst member
                exact Or.inl (by simpa [Reference.element] using endsNeBase))
              have endsAccA := (confinedA.access_write endsAt (frame.wellFormed.access_bound endsAccess) 800 1).trans endsAccess
              have endsValidA : SpanView.validate ⟨.address endsAt, 800, 1, true⟩ mA = .ok () :=
                SpanView.validate_of_access formedA (by simpa using endsAccA) (by decide) (by decide)
              have endsLen := read_length endsAllS
              have roomA : access mA (base.element 1 20) 822 1 true = .ok () :=
                (frameA.confined.access_write _ (by simpa [Reference.element] using baseOld) 822 1).trans room
              have acc40 : access mA (base.element 1 42)
                  (wotsEnds P layer tree leaf (digitList (wotsHash P layer tree leaf M (sigBytes.take 4)) 40) sigBytes
                    40).length 1 true = .ok () := by
                rw [endsLen]
                simpa [Reference.element, Nat.add_assoc] using
                  access_slice frameA.wellFormed roomA 22 800 (by omega) (by omega)
              obtain ⟨mw, ww⟩ := write_succeeds acc40
              have frameW := frameA.write ww ⟨(base.element 1 20, 1 * 822), by simp, by
                simp [Within, Reference.element, endsLen] <;> omega⟩ (by simpa [Reference.element] using baseOld)
              have copy := copy_step (body := $body) (pc := 134)
                (frame := wotsFrame memory buffer message signature hashAt digitsAt endsAt home4 home6 tmp value)
                (slot := 2) rfl endsValidA rfl rfl rfl rfl (by show (0 : Nat) < 800; decide) (frameA.caller_valid formed sv40)
                sw40 swr40 sa40 (by show 800 ≤ s40.length; omega) endsReadA ww
              have bvW := frameW.caller_valid formed valid
              have readOnlyStep : modelStep (some (.memory .spanReadOnly)) $body 136
                  (wotsFrame memory buffer message signature hashAt digitsAt endsAt home4 home6 tmp value)
                  [.bufferSpan buffer] mw =
                  .ok (.next 137 [.bufferSpan buffer.asReadOnly]
                    (wotsFrame memory buffer message signature hashAt digitsAt endsAt home4 home6 tmp value) mw) := by
                rw [modelStep_memory]
                simp [unspecifiedOperands, viewOperandCount, viewOperands, spanView, CIL.MemoryOp.argumentCount,
                  Value.hasUnspecified, staticInstruction, memoryInstruction, otherMemoryInstruction, bvW, checkedAt,
                  Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
              have kvW := frameW.caller_valid formed kValid
              cil_loop_advance [wotsFrame, endsValidA, frameA.caller_slice formed cut40, frameA.caller_valid formed valid,
                width, writable, copy, readOnlyStep, kvW, show 42 ≤ buffer.length by omega]
              have rP : read mw base 20 1 = .ok P :=
                frameW.confined.read_apart formed prefixRead (fun entry member => by
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
                  rcases member with rfl | rfl
                  · exact Or.inr (Or.inl (by simp [Reference.element]))
                  · rcases keyApart with h | h | h
                    · exact Or.inl (Ne.symm h)
                    · exact Or.inr (Or.inr (by dsimp only at h ⊢; omega))
                    · exact Or.inr (Or.inl (by dsimp only at h ⊢; omega)))
              have roomW : access mw (base.element 1 20) 822 1 true = .ok () :=
                (frameW.confined.access_write _ (by simpa [Reference.element] using baseOld) 822 1).trans room
              have addrW := returnedA.after_write_apart ww (Or.inr (Or.inl (by
                dsimp only; simp only [Reference.element, addressBytes_length]; omega)))
              have rAddr : read mw { base with offset := base.offset + 20 } 22 1 =
                  .ok (addressBytes layer tree 1 leaf 0 0) := by
                have r := addrW.read frameW.wellFormed (by decide)
                  (access_slice_zero frameW.wellFormed roomW _ (by rw [addressBytes_length]; decide)
                    (by rw [addressBytes_length]; decide))
                rw [addressBytes_length] at r
                simpa [elementBytes_one, Reference.element] using r
              have rEnds : read mw { base with offset := base.offset + (20 + 22) } 800 1 = .ok
                  (wotsEnds P layer tree leaf (digitList (wotsHash P layer tree leaf M (sigBytes.take 4)) 40) sigBytes 40) := by
                have r := write_readback _ _ _ _ _ ww
                rw [endsLen] at r
                simpa [Reference.element] using r
              have whole := read_append_of_wellFormed frameW.wellFormed
                (read_append_of_wellFormed frameW.wellFormed rP rAddr) rEnds
              rw [show buffer.asReadOnly = (⟨buffer.reference, buffer.length, buffer.width, false⟩ : SpanView) from rfl]
              have roValid' : (⟨.address base, buffer.length, 1, false⟩ : SpanView).validate mw = .ok () := by
                rw [← address, ← width]; first | exact bvW | simpa [SpanView.validate] using bvW
              have worldW := world_after_write ww (hash_world_invoke frame.wellFormed worldM invokedA)
              have stackW : mw.stackLimit = memory.stackLimit :=
                (write_stackLimit ww).trans ((invoke_preserves_stackLimit _ _ _ _ _ _ _ invokedA).trans limit)
              have kAccW : access mw keyAt 20 1 true = .ok () := (frameW.confined.access_write keyAt keyOld 20 1).trans kAccess
              refine CIL.Safety.loop_terminates_call thHolds ((⟨.address base, buffer.length, 1, false⟩ : SpanView),
                base, (800 : W32), P ++ addressBytes layer tree 1 leaf 0 0 ++
                  wotsEnds P layer tree leaf (digitList (wotsHash P layer tree leaf M (sigBytes.take 4)) 40) sigBytes 40,
                key, keyAt)
                (by cil_lookup [wotsFrame]) wotsKeyThSite.call
                (by cil_checked_step_normalized [CIL.truth, wotsFrame, roValid', kvW, width, writable, kWidth, kWritable,
                  address, kAddress])
                (by rfl) ?_ ?_
              · have bytesLength := read_length whole
                refine ⟨worldW, frameW.wellFormed, roValid', rfl, rfl, rfl, ?_, ?_, ?_, kvW, kWidth, kWritable, kAddress,
                  by omega, kAccW, by rw [stackW]; exact Nat.le_trans (by decide) stack, by rw [stackW]; exact stackMax⟩
                · rw [bytesLength]; decide
                · rw [bytesLength]; omega
                · rw [bytesLength]; exact whole
              intro mT outT callT
              obtain ⟨_, invokedT⟩ := callT.invoked
              have confinedT := callT.framed
              have returnedT := callT.post
              clear callT
              dsimp only [thContract] at returnedT confinedT ⊢
              have formedT := invoke_preserves_wellFormed _ _ _ _ _ _ _ frameW.wellFormed invokedT
              have frameT := frameW.after_confined confinedT formedT
                (fun entry member => by
                  simp only [List.mem_singleton] at member; subst member
                  exact ⟨(keyAt, 1 * 20), by simp, by simp [Within]⟩)
                (fun entry member => by simp only [List.mem_singleton] at member; subst member; exact keyOld)
              have owned : ∀ id ∈ (wotsFrame memory buffer message signature hashAt digitsAt endsAt home4 home6 tmp value).owned,
                  memory.nextIdentity ≤ id := by
                intro id member
                simp only [wotsFrame, List.mem_cons, List.mem_nil_iff, or_false] at member
                rcases member with rfl | rfl | rfl | rfl | rfl
                · exact endsYoung
                · exact digitsYoung
                · rw [fresh1]; exact enteredGrows
                · exact h4.1
                · exact h6.1
              have framedT := frameT.confined.after_leaveFrame owned
              have accepted : wotsContract.Returns ⟨buffer, base, layer, tree, leaf, message, messageAt, signature, signatureAt,
                  key, keyAt, P, M, sigBytes⟩ memory
                  (leaveFrame (wotsFrame memory buffer message signature hashAt digitsAt endsAt home4 home6 tmp value) mT)
                  [.scalar (.i32 1)] := by
                refine ⟨true, rfl, ?_, fun _ => ?_⟩
                · simp only [wotsContract, WotsCall.digits, wotsHash]
                  exact (decide_eq_true (totalDef.trans ok)).symm
                · simp only [wotsContract, WotsCall.keyAt]
                  rw [(leaveFrame_preserves_memory_below _ _ _ owned).read keyAt keyOld 20 1]
                  first | exact returnedT | simpa [wotsKey] using returnedT
              cil_loop_finish
              all_goals first
                | exact ⟨framedT, accepted⟩
                | exact framedT
                | exact accepted
                | rfl
        · have owned : ∀ id ∈ (wotsEntryFrame memory buffer message signature hashAt digitsAt home4 home6 t4).owned,
              memory.nextIdentity ≤ id := by
            intro id member
            simp only [wotsEntryFrame, List.mem_cons, List.mem_nil_iff, or_false] at member
            rcases member with rfl | rfl | rfl | rfl
            · rw [fresh2]; exact Nat.le_trans enteredGrows (Nat.le_of_lt hashBelow)
            · rw [fresh1]; exact enteredGrows
            · exact h4.1
            · exact h6.1
          have framedD := (frameD.confined.widen (large := [(base.element 1 20, 1 * 822), (keyAt, 1 * 20)])
            (by simp)).after_leaveFrame owned
          have rejected : wotsContract.Returns ⟨buffer, base, layer, tree, leaf, message, messageAt, signature, signatureAt,
              key, keyAt, P, M, sigBytes⟩ memory
              (leaveFrame (wotsEntryFrame memory buffer message signature hashAt digitsAt home4 home6 t4) mD)
              [.scalar (.i32 0)] :=
            ⟨false, rfl, by
              simp only [wotsContract, WotsCall.digits, wotsHash]
              exact (decide_eq_false fun e => ok (totalDef.symm.trans e)).symm,
              fun h => by cases h⟩
          cil_loop_finish [ok]
          all_goals first
            | exact ⟨framedD, rejected⟩
            | exact framedD
            | exact rejected))
    elabCommand (← `(
      theorem $holds : HoldsGiven Extracted.program Extracted.ImportsHold
          (fun linked => (withHashStatics linked wotsContract).Holds linked $callee) := by
        rintro linked ⟨rest, rfl⟩ keccak
        have thHolds := $thGiven _ ⟨rest, rfl⟩ keccak
        have waHolds := ($waHolds).extend (linked := Extracted.program ++ rest) ⟨rest, rfl⟩
        have digitsHolds := ($digitsHolds).extend (linked := Extracted.program ++ rest) ⟨rest, rfl⟩
        have keccakHolds : Nethermind.PQ.Hashing.keccak256Contract.Holds (Extracted.program ++ rest) $keccak := keccak
        have found : (Extracted.program ++ rest)[$callee]? = some $body := by
          have own := $(mkIdent (callee.getId ++ `found))
          rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp own).1]; exact own
        rintro c memory ⟨world, permitted⟩
        obtain ⟨fuel, final, values, ran, framed, out, rfl, post⟩ :=
          wots_runs c memory permitted rest found world thHolds waHolds digitsHolds keccakHolds
        exact MethodContract.Holds.intro final out ⟨fuel, ran⟩ framed post))

end LeanSphincsProof
