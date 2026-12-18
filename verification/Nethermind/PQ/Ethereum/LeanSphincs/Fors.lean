import Nethermind.PQ.Ethereum.LeanSphincs.Hashing

/-!
# `ForsPublicKey`, given `Keccak256`

`prove_fors` proves `ForsPublicKey`, which hashes each of the 16 FORS trees' opened secrets through `Th` and climbs to
their roots through `Climb`, then hashes the roots through `Th`, for every gate whose extraction links it.
-/

open CIL.Safety
open CIL (W32 W64)
namespace LeanSphincsProof

/-- The frame at the loop test: the roots buffer, the count's and position's homes, the last part, root and secret,
    and the three span arguments. -/
def forsFrame (memory : Memory) (buffer indices opening : SpanView) (roots home1 home2 : Reference)
    (part root tmp : SpanView) : Frame :=
  { activation := memory.nextIdentity,
    locals := [.span 1 true (some ⟨.address roots, 288, 1, true⟩), .bytes .word32 home1, .bytes .word32 home2,
      .span 1 false (some part), .span 1 true (some root), .span 1 false (some tmp), .span 1 true (some buffer),
      .span 4 false (some indices), .span 1 false (some opening)],
    owned := [roots.allocation, home1.allocation, home2.allocation],
    stackBytes := 0 + stackReservation 288 }

/-- A state of `ForsPublicKey`'s loop: the count, the position and the last part, root and secret. -/
abbrev ForsState (memory : Memory) (buffer indices opening : SpanView) (base keyAt roots home1 home2 : Reference) :=
  FrameState [(base.element 1 18, 1 * 310), (keyAt, 1 * 18)] memory
    [.span 1 true, .word32, .word32, .span 1 false, .span 1 true, .span 1 false, .span 1 true, .span 4 false,
      .span 1 false] (W32 × W32 × SpanView × SpanView × SpanView)
    (fun s => [.span 1 true (some ⟨.address roots, 288, 1, true⟩), .bytes .word32 home1, .bytes .word32 home2,
      .span 1 false (some s.2.2.1), .span 1 true (some s.2.2.2.1), .span 1 false (some s.2.2.2.2),
      .span 1 true (some buffer), .span 4 false (some indices), .span 1 false (some opening)])
    fun s => [none, some (.i32 s.1), some (.i32 s.2.1), none, none, none, none, none, none]

/-- `prove_fors holds callee body thCallee waCallee climbCallee thGiven waHolds climbGiven` proves `holds`, that
    `ForsPublicKey` meets `forsContract` in every program linking the gate's extraction whose `Keccak256` import meets
    `keccak256Contract`, where `callee` and `body` are bound to `ForsPublicKey`, `thCallee`, `waCallee` and
    `climbCallee` to the `Th`, `WriteAddress` and `Climb` it calls, `thGiven` is `prove_th`'s theorem, `waHolds`
    `prove_write_address`'s and `climbGiven` `prove_climb`'s. -/
syntax "prove_fors " ident ident ident ident ident ident ident ident ident : command

open Lean Elab Command in
set_option hygiene false in
set_option maxRecDepth 100000 in
elab_rules : command
  | `(prove_fors $holds $callee $body $thCallee $waCallee $climbCallee $thGiven $waHolds $climbGiven) => do
    let waTag := mkIdent (`precondition ++ waCallee.getId)
    let thTag := mkIdent (`precondition ++ thCallee.getId)
    elabCommand (← `(
      bind_call forsAddressSite := $waCallee from $body [0]))
    elabCommand (← `(
      bind_call forsThSite := $thCallee from $body [0]))
    elabCommand (← `(
      bind_call forsClimbSite := $climbCallee from $body))
    elabCommand (← `(
      bind_call forsKeyAddressSite := $waCallee from $body [1]))
    elabCommand (← `(
      bind_call forsKeyThSite := $thCallee from $body [1]))
    elabCommand (← `(
      bind_entry forsEntry (memory : Memory) (buffer : SpanView) (tree : W64) (leaf : W32) (indices opening key : SpanView)
          (formed : memory.WellFormed) (valid : buffer.validate memory = .ok ()) (width : buffer.width = 1)
          (writable : buffer.writable = true) (iValid : indices.validate memory = .ok ()) (iWidth : indices.width = 4)
          (iReadOnly : indices.writable = false) (oValid : opening.validate memory = .ok ()) (oWidth : opening.width = 1)
          (oReadOnly : opening.writable = false) (kValid : key.validate memory = .ok ()) (kWidth : key.width = 1)
          (kWritable : key.writable = true) :=
        $body with [.bufferSpan buffer, .scalar (.i64 tree), .scalar (.i32 leaf), .bufferSpan indices,
          .bufferSpan opening, .bufferSpan key]
        from memory allocating formed simplifying [valid, width, writable, iValid, iWidth, iReadOnly, oValid, oWidth,
          oReadOnly, kValid, kWidth, kWritable]))
    elabCommand (← `(
      bind_loop forsLoop := $body))
    elabCommand (← `(
      bind_cutpoint forsHeader (memory : Memory) (buffer indices opening : SpanView) (base keyAt roots home1 home2 : Reference)
          (state : ForsState memory buffer indices opening base keyAt roots home1 home2) :=
        $body at forsLoop.latch matching (· matches .blt _)
        with forsFrame memory buffer indices opening roots home1 home2 state.values.2.2.1 state.values.2.2.2.1
            state.values.2.2.2.2,
          [.scalar (.i32 16), .scalar (.i32 state.values.1)], state.memory))
    elabCommand (← `(
      set_option maxHeartbeats 1600000 in
      theorem fors_loop_runs (memory : Memory) (buffer : SpanView) (tree : W64) (leaf : W32) (indices opening key : SpanView)
          (base openingAt keyAt : Reference) (P openingBytes : List (BitVec 8)) (idx : List (BitVec 32))
          (formed : memory.WellFormed) (valid : buffer.validate memory = .ok ()) (width : buffer.width = 1)
          (writable : buffer.writable = true) (address : buffer.reference = .address base) (long : forsBufLen ≤ buffer.length)
          (prefixRead : read memory base 18 1 = .ok P) (room : access memory (base.element 1 18) 310 1 true = .ok ())
          (iValid : indices.validate memory = .ok ()) (iReadOnly : indices.writable = false)
          (iContents : SpanContents memory indices 4 idx) (iLength : idx.length = 16)
          (oValid : opening.validate memory = .ok ()) (oWidth : opening.width = 1) (oReadOnly : opening.writable = false)
          (oAddress : opening.reference = .address openingAt) (oLong : forsOpeningLen ≤ opening.length)
          (oRead : read memory openingAt forsOpeningLen 1 = .ok openingBytes)
          (kValid : key.validate memory = .ok ()) (kWidth : key.width = 1) (kWritable : key.writable = true)
          (kAddress : key.reference = .address keyAt) (kLength : key.length = 18)
          (kAccess : access memory keyAt 18 1 true = .ok ())
          (keyApart : Apart keyAt 18 (base, forsBufLen))
          (openingApart : Apart openingAt forsOpeningLen (base, forsBufLen))
          (openingKeyApart : Apart openingAt forsOpeningLen (keyAt, 18))
          (indicesApart : ∀ entry ∈ [(base.element 1 18, 1 * 310), (keyAt, 1 * 18)], SpanApart indices entry)
          (stack : stackReservation 288 ≤ memory.stackLimit) (stackMax : memory.stackLimit ≤ maxDynamicStack)
          (rest : CIL.Program) (found : (Extracted.program ++ rest)[$callee]? = some $body)
          (world : StaticWorldValid (hashDescriptors (Extracted.program ++ rest)) memory)
          (thHolds : (thContract (hashDescriptors (Extracted.program ++ rest))).Holds (Extracted.program ++ rest) $thCallee)
          (waHolds : writeAddressContract.Holds (Extracted.program ++ rest) $waCallee)
          (climbHolds : (withHashStatics (Extracted.program ++ rest) climbContract).Holds (Extracted.program ++ rest) $climbCallee) :
          ∃ fuel final, invoke (Extracted.program ++ rest) fuel $callee
            [.bufferSpan buffer, .scalar (.i64 tree), .scalar (.i32 leaf), .bufferSpan indices, .bufferSpan opening,
              .bufferSpan key] memory = .ok (final, []) ∧
            (Confined [(base.element 1 18, 1 * 310), (keyAt, 1 * 18)] memory final ∧
              read final keyAt 18 1 = .ok (forsKey P tree leaf idx openingBytes)) := by
        have iWidth : indices.width = 4 := iContents.elementWidth
        obtain ⟨home1, home2, entered, enter⟩ := forsEntry.checked memory buffer tree leaf indices opening key formed valid
          width writable iValid iWidth iReadOnly oValid oWidth oReadOnly kValid kWidth kWritable
        have frameSetup := enterFrame_setup _ _ _ _ _ enter.setup
        have enteredFormed := enter.wellFormed
        obtain ⟨roots, m1, allocated, formed1, fresh, offset, below1, live1, rootsRoom⟩ :=
          allocate_stack (frame := forsEntry.frame memory buffer indices opening home1 home2) (size := 288) enteredFormed
            (by decide) (by decide) (by simpa [forsEntry.frame, frameSetup.stackLimit] using stack)
            (by rw [frameSetup.stackLimit]; exact stackMax)
        refine invoke_loop_induction found ?_ enter.setup
            (forsHeader memory buffer indices opening base keyAt roots home1 home2)
            (fun s => s.values.1.toNat ≤ 16 ∧ s.memory.stackLimit = memory.stackLimit ∧
              StaticWorldValid (hashDescriptors (Extracted.program ++ rest)) s.memory ∧
              (s.values.1.toNat = 0 ∨
                read s.memory roots (18 * s.values.1.toNat) 1 = .ok (forsRoots P tree leaf idx openingBytes s.values.1.toNat)) ∧
              access s.memory roots 288 1 true = .ok ())
            (fun s => 16 - s.values.1.toNat) (fun first => ?_) ?_
        · cil_checked_side [valid, iValid, oValid, kValid]
        · have initTrue : ($body).declared.initLocals = true := by first | rfl | decide
          simp only [forsEntry.frame] at allocated
          have rootsValid : SpanView.validate ⟨.address roots, 288, 1, true⟩ m1 = .ok () :=
            SpanView.validate_of_access formed1 (by simpa using rootsRoom) (by decide) (by decide)
          have rootsStore := storeLocal_span m1 (some ⟨.null, 0, 1, true⟩) ⟨.address roots, 288, 1, true⟩ 1 true rootsValid
            rfl rfl
          have frame1 := (enter.frame [(base.element 1 18, 1 * 310), (keyAt, 1 * 18)]).after_confined
            (called := []) (Confined.ofMemoryBelow below1 (Nat.le_refl _) (by rw [← fresh]; exact Nat.le_of_lt live1))
            formed1 (by simp) (by simp)
          cil_loop_recurse first ((0 : W32), (0 : W32), (⟨.null, 0, 1, false⟩ : SpanView),
              (⟨.null, 0, 1, true⟩ : SpanView), (⟨.null, 0, 1, false⟩ : SpanView))
            [initTrue, allocated, rootsValid, rootsStore, forsFrame]
          case invariant =>
            dsimp only
            exact ⟨by decide, (storeLocal_stackLimit storing).trans ((allocateStack_stackLimit allocated).trans
              frameSetup.stackLimit),
              storeLocal_preserves_static_world _ _ _ _ _ _
                (allocateStack_preserves_static_world enteredFormed
                  (enterFrame_preserves_static_world _ _ _ _ _ _ formed world enter.setup) allocated) storing,
              Or.inl rfl, storeLocal_bytes_access storing rootsRoom⟩
        rintro ⟨⟨c, position, part, root, tmp⟩, m, frame⟩ ⟨bounded, limit, worldM, rootsRead, rootsAccess⟩ recurse
        dsimp only at bounded limit worldM rootsRead rootsAccess
        have homeBounds : ∀ id ∈ [home1.allocation, home2.allocation],
            memory.nextIdentity ≤ id ∧ id < entered.nextIdentity := fun id member =>
          frameSetup.fresh.2 id (by simpa [forsEntry.frame] using member)
        have h1 := homeBounds home1.allocation (by simp)
        have h2 := homeBounds home2.allocation (by simp)
        have baseOld : base.allocation < memory.nextIdentity := by
          obtain ⟨reference, length, w, mode⟩ := buffer
          simp only at address
          subst address
          exact formed.form_bound (SpanView.validate_reference_valid valid (by simp at long; omega))
        have keyOld : keyAt.allocation < memory.nextIdentity := formed.access_bound kAccess
        have openingOld : openingAt.allocation < memory.nextIdentity := formed.access_bound (read_access oRead)
        have rootsNew : entered.nextIdentity = roots.allocation := fresh.symm
        have enteredGrows : memory.nextIdentity ≤ entered.nextIdentity := Nat.le_of_lt (Nat.lt_of_le_of_lt h1.1 h1.2)
        have home1Above : memory.nextIdentity ≤ home1.allocation := h1.1
        have home2Above : memory.nextIdentity ≤ home2.allocation := h2.1
        have rootsNe1 : roots.allocation ≠ home1.allocation := Nat.ne_of_gt (rootsNew ▸ h1.2)
        have rootsNe2 : roots.allocation ≠ home2.allocation := Nat.ne_of_gt (rootsNew ▸ h2.2)
        have home1Base : home1.allocation ≠ (base.element 1 18).allocation := by
          simpa [Reference.element] using Nat.ne_of_gt (Nat.lt_of_lt_of_le baseOld home1Above)
        have home2Base : home2.allocation ≠ (base.element 1 18).allocation := by
          simpa [Reference.element] using Nat.ne_of_gt (Nat.lt_of_lt_of_le baseOld home2Above)
        have rootsOld : roots.allocation < m.nextIdentity := frame.wellFormed.access_bound rootsAccess
        have rootsValidM : SpanView.validate ⟨.address roots, 288, 1, true⟩ m = .ok () :=
          SpanView.validate_of_access frame.wellFormed (by simpa using rootsAccess) (by decide) (by decide)
        have small : (16 : W32).toNat < 2 ^ 31 := by decide
        by_cases go : c.toNat < 16
        · have bv := frame.caller_valid formed valid
          have iv := frame.caller_valid formed iValid
          have ov := frame.caller_valid formed oValid
          have iChecked := CheckedSpan.within ⟨iValid, iReadOnly, iContents⟩ formed frame indicesApart
          obtain ⟨v, found⟩ : ∃ v, idx[c.toNat]? = some v := ⟨idx[c.toNat], List.getElem?_eq_getElem (by omega)⟩
          obtain ⟨element, elementAt, loaded⟩ := iChecked.contents.load iv (by decide) found
          have partStart : (c * 11 * 18).toNat = 198 * c.toNat := by
            simp only [BitVec.toNat_mul]
            rw [show (11 : W32).toNat = 11 from rfl, show (18 : W32).toNat = 18 from rfl,
              Nat.mod_eq_of_lt (by omega : c.toNat * 11 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : c.toNat * 11 * 18 < 2 ^ 32)]
            omega
          have rootStart : (c * 18).toNat = 18 * c.toNat := by
            simp only [BitVec.toNat_mul]
            rw [show (18 : W32).toNat = 18 from rfl, Nat.mod_eq_of_lt (by omega : c.toNat * 18 < 2 ^ 32)]
            omega
          obtain ⟨part', partCut, partLength, partWidth, partWritable⟩ :=
            SpanView.slice_succeeds opening memory (c * 11 * 18).toNat 198 oValid (by rw [partStart]; omega)
          obtain ⟨w, hw⟩ : ∃ w : W32, w = BitVec.ofNat 32 v.toNat := ⟨_, rfl⟩
          have loadedW : loadValue m (.address element) 4 = .ok (.i32 w) := by
            rw [hw]; simpa [numericOfWidth] using loaded
          clear loaded
          obtain ⟨stored, storing, storedFrame, storedBelow⟩ := frame.store 2 (.i32 (c <<< 10 + w)) rfl
          have rootsAccessS := storeLocal_bytes_access storing rootsAccess
          have load1 := frame.load 1
          have load1S := storedFrame.load 1
          dsimp only [forsHeader] at recurse ⊢
          clear frame
          have rootsValidS : SpanView.validate ⟨.address roots, 288, 1, true⟩ stored = .ok () :=
            SpanView.validate_of_access storedFrame.wellFormed (by simpa using rootsAccessS) (by decide) (by decide)
          have partCutS := storedFrame.caller_slice formed partCut
          have partValid := storedFrame.caller_valid formed (SpanView.slice_valid _ _ _ _ _ partCut)
          have partStore := storeLocal_span stored (some part) part' 1 false partValid (by rw [partWidth, oWidth])
            (by rw [partWritable, oReadOnly])
          obtain ⟨root', rootCut, rootLength, rootWidth, rootWritable⟩ :=
            SpanView.slice_succeeds ⟨.address roots, 288, 1, true⟩ stored (c * 18).toNat 18 rootsValidS (by
              rw [rootStart]; dsimp only; omega)
          have rootValid := SpanView.slice_valid _ _ _ _ _ rootCut
          have rootStore := storeLocal_span stored (some root) root' 1 true rootValid (by rw [rootWidth])
            (by rw [rootWritable])
          obtain ⟨s, cut, sv, sw, swr, sa, sl⟩ := SpanView.slice_bytes_from valid address width writable 18 (by omega)
          have cutS := storedFrame.caller_slice formed cut
          have bvS := storedFrame.caller_valid formed valid
          have ovS := storedFrame.caller_valid formed oValid
          cil_loop_advance [forsFrame, int_lt (index := c) small (by simpa using go), elementAt, loadedW, storing, load1, load1S,
            partCutS, partStore, rootCut, rootStore, rootsValidS, cutS, bv, iv, bvS, ovS, width, writable, iWidth,
            iReadOnly, oWidth, oReadOnly, show 18 ≤ buffer.length by omega,
            show c.toNat < indices.length by rw [iContents.length, iLength]; exact go,
            show (c * 11 * 18).toNat ≤ opening.length by rw [partStart]; omega,
            show 198 ≤ opening.length - (c * 11 * 18).toNat by rw [partStart]; omega,
            show (c * 18).toNat ≤ 288 by rw [rootStart]; omega, show 18 ≤ 288 - (c * 18).toNat by rw [rootStart]; omega]
          have roomS : access stored (base.element 1 18) 310 1 true = .ok () :=
            (storedFrame.confined.access_write _ (by simpa [Reference.element] using baseOld) 310 1).trans room
          cil_loop_call waHolds (s, base.element 1 18, (0 : W32), tree, (3 : W32), leaf, (0 : W32), _)
            at forsAddressSite [forsFrame, sw, swr, sa]
          case $waTag:ident =>
            refine ⟨storedFrame.wellFormed, storedFrame.caller_valid formed sv, sw, swr, sa, by omega, fun i bound => ?_⟩
            simpa [Reference.element, Nat.add_assoc] using access_slice storedFrame.wellFormed roomS i 1 (by omega)
              (by omega)
          have cf1 := calledFrame.set_local 3 (.span 1 false (some part'))
          have cf2 := cf1.set_local 4 (.span 1 true (some root'))
          simp only [List.set] at cf2
          clear calledFrame cf1
          have partValidM := SpanView.slice_valid _ _ _ _ _ partCut
          obtain ⟨tmp', tmpCut, tmpLength, tmpWidth, tmpWritable⟩ :=
            SpanView.slice_succeeds part' memory 0 18 partValidM (by rw [partLength]; omega)
          have tmpCutC := cf2.caller_slice formed tmpCut
          have tmpValidC := cf2.caller_valid formed (SpanView.slice_valid _ _ _ _ _ tmpCut)
          have tmpStore := storeLocal_span called (some tmp) tmp' 1 false tmpValidC (by rw [tmpWidth, partWidth, oWidth])
            (by rw [tmpWritable, partWritable, oReadOnly])
          have partValidC := cf2.caller_valid formed partValidM
          have bvC := cf2.caller_valid formed valid
          obtain ⟨s40, cut40, sv40, sw40, swr40, sa40, sl40⟩ :=
            SpanView.slice_bytes_from valid address width writable 40 (by omega)
          have cut40C := cf2.caller_slice formed cut40
          have partAddress : part'.reference = .address { openingAt with offset := openingAt.offset + 198 * c.toNat } := by
            rw [SpanView.slice_reference _ _ _ _ _ openingAt oAddress partCut, oWidth, partStart, Nat.mul_one]
          have tmpAddress : tmp'.reference = .address { openingAt with offset := openingAt.offset + 198 * c.toNat } := by
            rw [SpanView.slice_reference _ _ _ _ _ _ partAddress tmpCut]; simp
          have partRead : read memory { openingAt with offset := openingAt.offset + 198 * c.toNat } 198 1 =
              .ok ((openingBytes.drop (198 * c.toNat)).take 198) :=
            read_slice_bytes formed oRead _ 198 (by decide) (by omega)
          have secretRead := read_slice_bytes formed partRead 0 18 (by decide) (by decide)
          simp only [Nat.add_zero, List.drop_zero] at secretRead
          have openingInside : ∀ (start n : Nat), start + n ≤ 3168 → ∀ entry ∈ [(base.element 1 18, 1 * 310), (keyAt, 1 * 18)],
              Apart { openingAt with offset := openingAt.offset + start } n entry := by
            intro start n inside entry member
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
            rcases member with rfl | rfl
            · exact (apart_inside openingApart (s := 18) (n := 1 * 310) (by omega)).sub (start := start) (count := n) inside
            · exact openingKeyApart.sub (start := start) (count := n) inside
          have secretC : read called { openingAt with offset := openingAt.offset + 198 * c.toNat } 18 1 =
              .ok (((openingBytes.drop (198 * c.toNat)).take 198).take 18) :=
            cf2.confined.read_apart formed secretRead (openingInside _ 18 (by omega))
          have secretLength : (((openingBytes.drop (198 * c.toNat)).take 198).take 18).length = 18 := read_length secretC
          have roomC : access called (base.element 1 18) 310 1 true = .ok () :=
            (cf2.confined.access_write _ (by simpa [Reference.element] using baseOld) 310 1).trans room
          have acc40 : access called (base.element 1 40) (((openingBytes.drop (198 * c.toNat)).take 198).take 18).length 1
              true = .ok () := by
            rw [secretLength]
            simpa [Reference.element, Nat.add_assoc] using access_slice calledFormed roomC 22 18 (by omega) (by omega)
          obtain ⟨mw, ww⟩ := write_succeeds acc40
          have frameW := cf2.write ww ⟨(base.element 1 18, 1 * 310), by simp, by
            simp [Within, Reference.element, secretLength] <;> omega⟩ (by simpa [Reference.element] using baseOld)
          have copy := copy_step (body := $body) (pc := 53)
            (frame := forsFrame memory buffer indices opening roots home1 home2 part' root' tmp') (slot := 5) rfl tmpValidC
            (by rw [tmpWidth, partWidth, oWidth]) (by rw [tmpWritable, partWritable, oReadOnly]) tmpAddress tmpLength
            (by decide) (cf2.caller_valid formed sv40) sw40 swr40 sa40 (by omega) secretC ww
          have bvW := frameW.caller_valid formed valid
          have readOnlyStep : modelStep (some (.memory .spanReadOnly)) $body 55
              (forsFrame memory buffer indices opening roots home1 home2 part' root' tmp') [.bufferSpan buffer] mw =
              .ok (.next 56 [.bufferSpan buffer.asReadOnly] (forsFrame memory buffer indices opening roots home1 home2 part'
                root' tmp') mw) := by
            rw [modelStep_memory]
            simp [unspecifiedOperands, viewOperandCount, viewOperands, spanView, CIL.MemoryOp.argumentCount,
              Value.hasUnspecified, staticInstruction, memoryInstruction, otherMemoryInstruction, bvW, checkedAt,
              Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
          have rootAddr := SpanView.slice_reference _ _ _ _ _ roots rfl rootCut
          simp only [Nat.mul_one] at rootAddr
          have rootWidth' : root'.width = 1 := by rw [rootWidth]
          have rootWritable' : root'.writable = true := by rw [rootWritable]
          have rootsAccessW : access mw roots 288 1 true = .ok () :=
            write_preserves_access ww ((confined.access_write roots
              (storedFrame.wellFormed.access_bound rootsAccessS) 288 1).trans rootsAccessS)
          have rootAccessW : access mw { roots with offset := roots.offset + (c * 18).toNat } 18 1 true = .ok () :=
            access_slice frameW.wellFormed rootsAccessW _ 18 (by decide) (by rw [rootStart]; omega)
          have rootValidW : root'.validate mw = .ok () := by
            have e : root' = ⟨.address { roots with offset := roots.offset + (c * 18).toNat }, root'.length, root'.width,
                root'.writable⟩ := by rw [← rootAddr]
            rw [e]
            exact SpanView.validate_of_access frameW.wellFormed (by rw [rootLength, rootWidth']; exact rootAccessW)
              (by rw [rootWidth']; decide) (by rw [rootLength]; decide)
          cil_loop_advance [forsFrame, tmpCutC, tmpStore, rootValidW, partValidC, bvC, width, writable, oWidth, oReadOnly,
            partWidth, partWritable, show 0 ≤ part'.length by omega, show 18 ≤ part'.length - 0 by omega, cut40C,
            show 40 ≤ buffer.length by omega, copy, readOnlyStep]
          have baseOld' : (base.element 1 18).allocation < memory.nextIdentity := by
            simpa [Reference.element] using baseOld
          have roomW : access mw (base.element 1 18) 310 1 true = .ok () :=
            (frameW.confined.access_write _ baseOld' 310 1).trans room
          have rP : read mw base 18 1 = .ok P :=
            frameW.confined.read_apart formed prefixRead (fun entry member => by
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
              rcases member with rfl | rfl
              · exact Or.inr (Or.inl (by simp [Reference.element]))
              · rcases keyApart with h | h | h
                · exact Or.inl (Ne.symm h)
                · exact Or.inr (Or.inr (by dsimp only at h ⊢; omega))
                · exact Or.inr (Or.inl (by dsimp only at h ⊢; omega)))
          have addrW := returned.after_write_apart ww (Or.inr (Or.inl (by
            dsimp only; simp only [Reference.element, addressBytes_length]; omega)))
          have rAddr : read mw { base with offset := base.offset + 18 } 22 1 =
              .ok (addressBytes 0 tree 3 leaf 0 (c <<< 10 + w)) := by
            have r := addrW.read frameW.wellFormed (by decide)
              (access_slice_zero frameW.wellFormed roomW _ (by rw [addressBytes_length]; decide)
                (by rw [addressBytes_length]; decide))
            rw [addressBytes_length] at r
            simpa [elementBytes_one, Reference.element] using r
          have rSec : read mw { base with offset := base.offset + (18 + 22) } 18 1 =
              .ok (((openingBytes.drop (198 * c.toNat)).take 198).take 18) := by
            have r := write_readback _ _ _ _ _ ww
            rw [secretLength] at r
            simpa [Reference.element] using r
          have whole := read_append_of_wellFormed frameW.wellFormed
            (read_append_of_wellFormed frameW.wellFormed rP rAddr) rSec
          simp only [List.append_assoc] at whole
          rw [show buffer.asReadOnly = (⟨buffer.reference, buffer.length, buffer.width, false⟩ : SpanView) from rfl]
          have roValid : (⟨buffer.reference, buffer.length, buffer.width, false⟩ : SpanView).validate mw = .ok () := by
            first | exact bvW | simpa [SpanView.validate] using bvW
          have roValid' : (⟨.address base, buffer.length, 1, false⟩ : SpanView).validate mw = .ok () := by
            rw [← address, ← width]; exact roValid
          have worldS := storeLocal_preserves_static_world _ _ _ _ _ _ worldM storing
          have worldW := world_after_write ww (hash_world_invoke storedFrame.wellFormed worldS invoked)
          have stackW : mw.stackLimit = memory.stackLimit :=
            (write_stackLimit ww).trans ((invoke_preserves_stackLimit _ _ _ _ _ _ _ invoked).trans
              ((storeLocal_stackLimit storing).trans limit))
          refine CIL.Safety.loop_terminates_call thHolds ((⟨.address base, buffer.length, 1, false⟩ : SpanView),
            base, (18 : W32), P ++ (addressBytes 0 tree 3 leaf 0 (c <<< 10 + w) ++
              ((openingBytes.drop (198 * c.toNat)).take 198).take 18), root',
              { roots with offset := roots.offset + (c * 18).toNat })
            (by cil_lookup [forsFrame]) forsThSite.call
            (by cil_checked_step_normalized [CIL.truth, forsFrame, roValid', rootValidW, width, writable, rootWidth',
              rootWritable', address, rootAddr])
            (by rfl) ?_ ?_
          · have bytesLength := read_length whole
            refine ⟨worldW, frameW.wellFormed, roValid', rfl, rfl, rfl, ?_, ?_, ?_, rootValidW, rootWidth', rootWritable', rootAddr,
              by omega, rootAccessW, by rw [stackW]; exact Nat.le_trans (by decide) stack, by rw [stackW]; exact stackMax⟩
            · rw [bytesLength]; decide
            · rw [bytesLength]; dsimp only; omega
            · rw [bytesLength]; exact whole
          intro called_1 output_1 call
          obtain ⟨_, invoked_1⟩ := call.invoked
          have confined_1 := call.framed
          have returned_1 := call.post
          clear call
          dsimp only [thContract] at returned_1 confined_1 ⊢
          have calledFormed_1 := invoke_preserves_wellFormed _ _ _ _ _ _ _ frameW.wellFormed invoked_1
          have calledFrame_1 := frameW.after_owned confined_1 calledFormed_1
            (fresh := [({ roots with offset := roots.offset + (c * 18).toNat }, 1 * 18)])
            (fun entry member => ⟨entry, List.mem_append_left _ member, by simp [Within]⟩)
            (fun entry member => by simp only [List.mem_singleton] at member; subst member; dsimp only; omega)
            (fun index kind home slot entry member => by
              simp only [List.mem_singleton] at member; subst member
              rcases index with _ | _ | _ | _ | _ | _ | _ | _ | _ | index <;> simp at slot
              all_goals (obtain ⟨-, rfl⟩ := slot; dsimp only; first | exact rootsNe1.symm | exact rootsNe2.symm))
          have rootsOldW : roots.allocation < mw.nextIdentity := frameW.wellFormed.access_bound rootsAccessW
          have rootsAccess1 : access called_1 roots 288 1 true = .ok () :=
            (confined_1.access_write roots rootsOldW 288 1).trans rootsAccessW
          have rootValid1 : root'.validate called_1 = .ok () := by
            have e : root' = ⟨.address { roots with offset := roots.offset + (c * 18).toNat }, root'.length, root'.width,
                root'.writable⟩ := by rw [← rootAddr]
            rw [e]
            exact SpanView.validate_of_access calledFormed_1 (by
                rw [rootLength, rootWidth']
                exact access_slice calledFormed_1 rootsAccess1 _ 18 (by decide) (by rw [rootStart]; omega))
              (by rw [rootWidth']; decide) (by rw [rootLength]; decide)
          have rootAccess1 : access called_1 { roots with offset := roots.offset + (c * 18).toNat } 18 1 true = .ok () :=
            access_slice calledFormed_1 rootsAccess1 _ 18 (by decide) (by rw [rootStart]; omega)
          obtain ⟨path, pathCut, pathLength, pathWidth, pathWritable⟩ :=
            SpanView.slice_succeeds part' memory 18 (part'.length - 18) partValidM (by omega)
          have pathCut1 := calledFrame_1.caller_slice formed pathCut
          have pathValid1 := calledFrame_1.caller_valid formed (SpanView.slice_valid _ _ _ _ _ pathCut)
          have partValid1 := calledFrame_1.caller_valid formed partValidM
          have bv1 := calledFrame_1.caller_valid formed valid
          have pathWidth' : path.width = 1 := by rw [pathWidth, partWidth, oWidth]
          have pathReadOnly' : path.writable = false := by rw [pathWritable, partWritable, oReadOnly]
          have pathAddress : path.reference = .address { openingAt with offset := openingAt.offset + (198 * c.toNat + 18) } := by
            rw [SpanView.slice_reference _ _ _ _ _ _ partAddress pathCut, partWidth, oWidth]; simp [Nat.add_assoc]
          have partLength' := read_length partRead
          have pRead : read memory { openingAt with offset := openingAt.offset + (198 * c.toNat + 18) } 180 1 =
              .ok (((openingBytes.drop (198 * c.toNat)).take 198).drop 18) := by
            have r := read_slice_bytes formed partRead 18 180 (by decide) (by decide)
            rw [List.take_of_length_le (by rw [List.length_drop, partLength']; omega)] at r
            simpa [Nat.add_assoc] using r
          have pRead1 := calledFrame_1.confined.read_apart formed pRead (openingInside _ 180 (by omega))
          have room1 : access called_1 (base.element 1 18) 310 1 true = .ok () :=
            (calledFrame_1.confined.access_write _ baseOld' 310 1).trans room
          have rP1 : read called_1 base 18 1 = .ok P :=
            calledFrame_1.confined.read_apart formed prefixRead (fun entry member => by
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
              rcases member with rfl | rfl
              · exact Or.inr (Or.inl (by simp [Reference.element]))
              · rcases keyApart with h | h | h
                · exact Or.inl (Ne.symm h)
                · exact Or.inr (Or.inr (by dsimp only at h ⊢; omega))
                · exact Or.inr (Or.inl (by dsimp only at h ⊢; omega)))
          have world1 := hash_world_invoke frameW.wellFormed worldW invoked_1
          have stack1 : called_1.stackLimit = memory.stackLimit :=
            (invoke_preserves_stackLimit _ _ _ _ _ _ _ invoked_1).trans stackW
          have load2 : loadLocal called_1 (.bytes .word32 home2) = .ok (.scalar (.i32 (c <<< 10 + w))) :=
            calledFrame_1.load 2
          cil_loop_advance [forsFrame, load2, pathCut1, partValid1, bv1, rootValid1, width, writable, partWidth, partWritable,
            oWidth, oReadOnly, show 18 ≤ part'.length by omega]
          refine CIL.Safety.loop_terminates_call climbHolds (⟨buffer, base, (0 : W32), tree, (3 : W32), leaf,
              c <<< 10 + w, path, { openingAt with offset := openingAt.offset + (198 * c.toNat + 18) }, (10 : W32), root',
              { roots with offset := roots.offset + (c * 18).toNat }, P,
              ((openingBytes.drop (198 * c.toNat)).take 198).drop 18,
              (keccakBytes (P ++ (addressBytes 0 tree 3 leaf 0 (c <<< 10 + w) ++
                ((openingBytes.drop (198 * c.toNat)).take 198).take 18))).take 18⟩ : ClimbCall)
            (by cil_lookup [forsFrame]) forsClimbSite.call
            (by cil_checked_step_normalized [CIL.truth, forsFrame, bv1, pathValid1, rootValid1, width, writable,
              pathWidth', pathReadOnly', rootWidth', rootWritable', address, pathAddress, rootAddr])
            (by rfl) ?_ ?_
          · try dsimp only [withHashStatics, climbContract]
            refine ⟨world1, calledFormed_1, bv1, width, writable, address, by omega, rP1,
              access_slice_zero calledFormed_1 room1 58 (by decide) (by decide), pathValid1, pathWidth', pathReadOnly',
              pathAddress, by rw [pathLength, partLength]; decide, pRead1, rootValid1, rootWidth', rootWritable', rootAddr,
              rootLength, returned_1, rootAccess1, by decide, Or.inl ?_, ?_, Or.inl ?_,
              by rw [stack1]; exact Nat.le_trans (by decide) stack, by rw [stack1]; exact stackMax⟩
            · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le baseOld (Nat.le_trans enteredGrows (Nat.le_of_eq rootsNew)))
            · have ten : (10 : W32).toNat = 10 := rfl
              rcases openingApart with h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl (by (try dsimp only at h ⊢); omega))
              · exact Or.inr (Or.inr (by (try dsimp only at h ⊢); omega))
            · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le openingOld (Nat.le_trans enteredGrows (Nat.le_of_eq rootsNew)))
          intro called_2 output_2 call
          obtain ⟨_, invoked_2⟩ := call.invoked
          have confined_2 := call.framed
          have returned_2 := call.post
          clear call
          dsimp only [withHashStatics, climbContract] at returned_2 confined_2 ⊢
          have calledFormed_2 := invoke_preserves_wellFormed _ _ _ _ _ _ _ calledFormed_1 invoked_2
          have calledFrame_2 := calledFrame_1.after_owned confined_2 calledFormed_2
            (fresh := [({ roots with offset := roots.offset + (c * 18).toNat }, 1 * 18)])
            (fun entry member => by
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
              rcases member with rfl | rfl
              · exact ⟨(base.element 1 18, 1 * 310), by simp, by simp [Within]⟩
              · exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _), by simp [Within, BitVec.toNat_mul]⟩)
            (fun entry member => by simp only [List.mem_singleton] at member; subst member; dsimp only; omega)
            (fun index kind home slot entry member => by
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
              rcases index with _ | _ | _ | _ | _ | _ | _ | _ | _ | index <;> simp at slot
              all_goals (obtain ⟨-, rfl⟩ := slot; rcases member with rfl | rfl <;> simp only [Reference.element] <;>
                first | exact rootsNe1.symm | exact rootsNe2.symm | exact home1Base | exact home2Base))
          have rootsAccess2 : access called_2 roots 288 1 true = .ok () :=
            (confined_2.access_write roots (calledFormed_1.access_bound rootsAccess1) 288 1).trans rootsAccess1
          have world2 := hash_world_invoke calledFormed_1 world1 invoked_2
          have stack2 : called_2.stackLimit = memory.stackLimit :=
            (invoke_preserves_stackLimit _ _ _ _ _ _ _ invoked_2).trans stack1
          have rootStart' : c.toNat * 18 % 4294967296 = 18 * c.toNat := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          first | rw [rootStart] at returned_2 | rw [rootStart'] at returned_2 | skip
          have wv : w = v := by
            rw [hw]; apply BitVec.eq_of_toNat_eq; have := v.isLt; simp at this ⊢ <;> omega
          have getV : idx.getD c.toNat 0 = v := by simp [List.getD_eq_getElem?_getD, found]
          have cc : BitVec.ofNat 32 c.toNat = c := BitVec.eq_of_toNat_eq (by simp)
          have rootModel : climbNode P 0 tree 3 leaf (c <<< 10 + w) (((openingBytes.drop (198 * c.toNat)).take 198).drop 18) 10
              ((keccakBytes (P ++ (addressBytes 0 tree 3 leaf 0 (c <<< 10 + w) ++
                ((openingBytes.drop (198 * c.toNat)).take 198).take 18))).take 18) =
              forsRoot P tree leaf c.toNat (idx.getD c.toNat 0) ((openingBytes.drop (198 * c.toNat)).take 198) := by
            rw [forsRoot, forsPosition, getV, cc, wv]
            simp only [List.append_assoc]
            rfl
          have whole2 : read called_2 roots (18 * c.toNat + 18) 1 =
              .ok (forsRoots P tree leaf idx openingBytes (c.toNat + 1)) := by
            rw [forsRoots_succ]
            rcases rootsRead with h0 | h
            · have e : ({ roots with offset := roots.offset + 18 * c.toNat } : Reference) = roots := by
                rw [h0, Nat.mul_zero, Nat.add_zero]
              rw [show 18 * c.toNat + 18 = 18 by omega,
                show forsRoots P tree leaf idx openingBytes c.toNat = [] by rw [h0]; simp [forsRoots], List.nil_append,
                ← rootModel, ← e]
              exact returned_2
            · have r1 := storeLocal_bytes_read storing rootsNe2 h
              have r2 := confined.read_apart storedFrame.wellFormed r1 (fun entry member => by
                simp only [List.mem_singleton] at member; subst member
                exact Or.inl (by simp only [Reference.element]; exact Nat.ne_of_gt (Nat.lt_of_lt_of_le baseOld
                  (Nat.le_trans enteredGrows (Nat.le_of_eq rootsNew)))))
              have r3 := write_preserves_disjoint_read ww r2 (Or.inl (by
                simp only [Reference.element]; exact Nat.ne_of_gt (Nat.lt_of_lt_of_le baseOld
                  (Nat.le_trans enteredGrows (Nat.le_of_eq rootsNew)))))
              have r4 := confined_1.read_apart frameW.wellFormed r3 (fun entry member => by
                simp only [List.mem_singleton] at member; subst member
                exact Or.inr (Or.inl (by dsimp only; rw [rootStart]; omega)))
              have r5 := confined_2.read_apart calledFormed_1 r4 (fun entry member => by
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
                rcases member with rfl | rfl
                · exact Or.inl (by simp only [Reference.element]; exact Nat.ne_of_gt (Nat.lt_of_lt_of_le baseOld
                    (Nat.le_trans enteredGrows (Nat.le_of_eq rootsNew))))
                · exact Or.inr (Or.inl (by
                    (try dsimp only); first | (rw [rootStart]; omega) | (rw [rootStart']; omega) | omega)))
              exact read_append_of_wellFormed calledFormed_2 r5 (by rw [← rootModel]; exact returned_2)
          have tmpFrame := calledFrame_2.set_local 5 (.span 1 false (some tmp'))
          simp only [List.set] at tmpFrame
          clear calledFrame_2 calledFrame_1
          have cs := succ_toNat c (by omega)
          cil_loop_recurse recurse (c + 1, c <<< 10 + w, part', root', tmp')
          case invariant =>
            dsimp only
            have st := ‹storeLocal called_2 (.bytes CIL.LocalKind.word32 home1) _ = _›
            refine ⟨by rw [cs]; omega, (storeLocal_stackLimit st).trans stack2,
              storeLocal_preserves_static_world _ _ _ _ _ _ world2 st, Or.inr ?_,
              storeLocal_bytes_access st rootsAccess2⟩
            rw [cs, show 18 * (c.toNat + 1) = 18 * c.toNat + 18 by omega]
            exact storeLocal_bytes_read st rootsNe1 whole2
          case measure =>
            dsimp only
            rw [cs]
            omega
        · have c16 : c = (16 : W32) := BitVec.eq_of_toNat_eq (by simp; omega)
          subst c16
          rcases rootsRead with h0 | rootsRead
          · simp at h0
          have roots16 : read m roots 288 1 = .ok (forsRoots P tree leaf idx openingBytes 16) := by simpa using rootsRead
          have stays : ¬ (16 : W32).toInt < (16 : W32).toInt := Int.lt_irrefl _
          obtain ⟨s, cut, sv, sw, swr, sa, sl⟩ := SpanView.slice_bytes_from valid address width writable 18 (by omega)
          have cutm := frame.caller_slice formed cut
          have bv := frame.caller_valid formed valid
          have kv := frame.caller_valid formed kValid
          have baseOld' : (base.element 1 18).allocation < memory.nextIdentity := by
            simpa [Reference.element] using baseOld
          have roomM : access m (base.element 1 18) 310 1 true = .ok () :=
            (frame.confined.access_write _ baseOld' 310 1).trans room
          cil_loop_advance [forsFrame, stays, cutm, bv, kv, width, writable, kWidth, kWritable,
            show 18 ≤ buffer.length by omega]
          cil_loop_call waHolds (s, base.element 1 18, (0 : W32), tree, (4 : W32), leaf, (0 : W32), (0 : W32))
            at forsKeyAddressSite [forsFrame, sw, swr, sa]
          case $waTag:ident =>
            refine ⟨frame.wellFormed, frame.caller_valid formed sv, sw, swr, sa, by omega, fun i bound => ?_⟩
            simpa [Reference.element, Nat.add_assoc] using access_slice frame.wellFormed roomM i 1 (by omega) (by omega)
          obtain ⟨s40, cut40, sv40, sw40, swr40, sa40, sl40⟩ :=
            SpanView.slice_bytes_from valid address width writable 40 (by omega)
          have cut40C := calledFrame.caller_slice formed cut40
          have rootsOldM : roots.allocation < m.nextIdentity := frame.wellFormed.access_bound rootsAccess
          have rootsAccessC : access called roots 288 1 true = .ok () :=
            (confined.access_write roots rootsOldM 288 1).trans rootsAccess
          have rootsValidC : SpanView.validate ⟨.address roots, 288, 1, true⟩ called = .ok () :=
            SpanView.validate_of_access calledFormed (by simpa using rootsAccessC) (by decide) (by decide)
          have rootsC : read called roots 288 1 = .ok (forsRoots P tree leaf idx openingBytes 16) :=
            confined.read_apart frame.wellFormed roots16 (fun entry member => by
              simp only [List.mem_singleton] at member; subst member
              exact Or.inl (by simp only [Reference.element]; exact Nat.ne_of_gt (Nat.lt_of_lt_of_le baseOld
                (Nat.le_trans enteredGrows (Nat.le_of_eq rootsNew)))))
          have rootsLength : (forsRoots P tree leaf idx openingBytes 16).length = 288 := read_length rootsC
          have roomC : access called (base.element 1 18) 310 1 true = .ok () :=
            (calledFrame.confined.access_write _ baseOld' 310 1).trans room
          have acc40 : access called (base.element 1 40) (forsRoots P tree leaf idx openingBytes 16).length 1 true =
              .ok () := by
            rw [rootsLength]
            simpa [Reference.element, Nat.add_assoc] using access_slice calledFormed roomC 22 288 (by omega) (by omega)
          obtain ⟨mw, ww⟩ := write_succeeds acc40
          have frameW := calledFrame.write ww ⟨(base.element 1 18, 1 * 310), by simp, by
            simp [Within, Reference.element, rootsLength] <;> omega⟩ (by simpa [Reference.element] using baseOld)
          have copy := copy_step (body := $body) (pc := 92)
            (frame := forsFrame memory buffer indices opening roots home1 home2 part root tmp) (slot := 0) rfl rootsValidC
            rfl rfl rfl rfl (by show 0 < 288; decide) (calledFrame.caller_valid formed sv40) sw40 swr40 sa40
            (by show 288 ≤ s40.length; omega) rootsC ww
          have bvW := frameW.caller_valid formed valid
          have kvW := frameW.caller_valid formed kValid
          have readOnlyStep : modelStep (some (.memory .spanReadOnly)) $body 94
              (forsFrame memory buffer indices opening roots home1 home2 part root tmp) [.bufferSpan buffer] mw =
              .ok (.next 95 [.bufferSpan buffer.asReadOnly] (forsFrame memory buffer indices opening roots home1 home2 part
                root tmp) mw) := by
            rw [modelStep_memory]
            simp [unspecifiedOperands, viewOperandCount, viewOperands, spanView, CIL.MemoryOp.argumentCount,
              Value.hasUnspecified, staticInstruction, memoryInstruction, otherMemoryInstruction, bvW, checkedAt,
              Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
          cil_loop_advance [forsFrame, (by decide : ¬ (16 : Int) < 16), (by decide : ¬ (16 : Nat) < 16), cut40C,
            rootsValidC, bvW, kvW, width, writable, kWidth, kWritable,
            show 40 ≤ buffer.length by omega, copy, readOnlyStep]
          have roomW : access mw (base.element 1 18) 310 1 true = .ok () :=
            (frameW.confined.access_write _ baseOld' 310 1).trans room
          have rP : read mw base 18 1 = .ok P :=
            frameW.confined.read_apart formed prefixRead (fun entry member => by
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
              rcases member with rfl | rfl
              · exact Or.inr (Or.inl (by simp [Reference.element]))
              · rcases keyApart with h | h | h
                · exact Or.inl (Ne.symm h)
                · exact Or.inr (Or.inr (by dsimp only at h ⊢; omega))
                · exact Or.inr (Or.inl (by dsimp only at h ⊢; omega)))
          have addrW := returned.after_write_apart ww (Or.inr (Or.inl (by
            dsimp only; simp only [Reference.element, addressBytes_length]; omega)))
          have rAddr : read mw { base with offset := base.offset + 18 } 22 1 =
              .ok (addressBytes 0 tree 4 leaf 0 0) := by
            have r := addrW.read frameW.wellFormed (by decide)
              (access_slice_zero frameW.wellFormed roomW _ (by rw [addressBytes_length]; decide)
                (by rw [addressBytes_length]; decide))
            rw [addressBytes_length] at r
            simpa [elementBytes_one, Reference.element] using r
          have rRoots : read mw { base with offset := base.offset + (18 + 22) } 288 1 =
              .ok (forsRoots P tree leaf idx openingBytes 16) := by
            have r := write_readback _ _ _ _ _ ww
            rw [rootsLength] at r
            simpa [Reference.element] using r
          have whole := read_append_of_wellFormed frameW.wellFormed
            (read_append_of_wellFormed frameW.wellFormed rP rAddr) rRoots
          simp only [List.append_assoc] at whole
          rw [show buffer.asReadOnly = (⟨buffer.reference, buffer.length, buffer.width, false⟩ : SpanView) from rfl]
          have roValid : (⟨buffer.reference, buffer.length, buffer.width, false⟩ : SpanView).validate mw = .ok () := by
            first | exact bvW | simpa [SpanView.validate] using bvW
          have roValid' : (⟨.address base, buffer.length, 1, false⟩ : SpanView).validate mw = .ok () := by
            rw [← address, ← width]; exact roValid
          have keyOld' : keyAt.allocation < memory.nextIdentity := keyOld
          have kAccessW : access mw keyAt 18 1 true = .ok () :=
            (frameW.confined.access_write keyAt keyOld' 18 1).trans kAccess
          have worldW := world_after_write ww (hash_world_invoke frame.wellFormed worldM invoked)
          have stackW : mw.stackLimit = memory.stackLimit :=
            (write_stackLimit ww).trans ((invoke_preserves_stackLimit _ _ _ _ _ _ _ invoked).trans limit)
          cil_loop_call thHolds ((⟨.address base, buffer.length, 1, false⟩ : SpanView), base, (288 : W32),
            P ++ (addressBytes 0 tree 4 leaf 0 0 ++ forsRoots P tree leaf idx openingBytes 16), key, keyAt)
            at forsKeyThSite [forsFrame, roValid', kvW, width, writable, kWidth, kWritable, address, kAddress]
          case $thTag:ident =>
            have bytesLength := read_length whole
            refine ⟨worldW, frameW.wellFormed, roValid', rfl, rfl, rfl, ?_, ?_, ?_, kvW, kWidth, kWritable, kAddress,
              by omega, kAccessW, by rw [stackW]; exact Nat.le_trans (by decide) stack, by rw [stackW]; exact stackMax⟩
            · rw [bytesLength]; decide
            · rw [bytesLength]; (try dsimp only); omega
            · rw [bytesLength]; exact whole
          have owned : ∀ id ∈ (forsFrame memory buffer indices opening roots home1 home2 part root tmp).owned,
              memory.nextIdentity ≤ id := by
            intro id member
            simp only [forsFrame, List.mem_cons, List.mem_nil_iff, or_false] at member
            rcases member with rfl | rfl | rfl <;> omega
          cil_loop_finish
          all_goals first
            | rfl
            | exact calledFrame_1.confined.after_leaveFrame owned
            | (show read (leaveFrame (forsFrame memory buffer indices opening roots home1 home2 part root tmp) called_1)
                  keyAt 18 1 = _
               rw [(leaveFrame_preserves_memory_below _ _ _ owned).read keyAt keyOld 18 1, returned_1, forsKey]
               (try simp only [List.append_assoc]) <;> rfl)))
    elabCommand (← `(
      theorem $holds : HoldsGiven Extracted.program Extracted.ImportsHold
          (fun linked => (withHashStatics linked forsContract).Holds linked $callee) := by
        rintro linked ⟨rest, rfl⟩ keccak
        have thHolds := $thGiven _ ⟨rest, rfl⟩ keccak
        have waHolds := ($waHolds).extend (linked := Extracted.program ++ rest) ⟨rest, rfl⟩
        have climbHolds := $climbGiven _ ⟨rest, rfl⟩ keccak
        have found : (Extracted.program ++ rest)[$callee]? = some $body := by
          have own := $(mkIdent (callee.getId ++ `found))
          rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp own).1]; exact own
        rintro ⟨buffer, base, tree, leaf, indices, opening, openingAt, key, keyAt, P, idx, openingBytes⟩ memory
          ⟨world, formed, valid, width, writable, address, long, prefixRead, room, iValid, iReadOnly, iContents, iLength, oValid,
            oWidth, oReadOnly, oAddress, oLong, oRead, kValid, kWidth, kWritable, kAddress, kLength, kAccess, keyApart,
            openingApart, openingKeyApart, indicesApart, stack, stackMax⟩
        obtain ⟨fuel, final, ran, framed, post⟩ := fors_loop_runs memory buffer tree leaf indices opening key base
          openingAt keyAt P openingBytes idx formed valid width writable address long prefixRead room iValid iReadOnly
          iContents iLength oValid oWidth oReadOnly oAddress oLong oRead kValid kWidth kWritable kAddress kLength kAccess
          keyApart openingApart openingKeyApart indicesApart stack stackMax rest found world thHolds waHolds climbHolds
        exact MethodContract.Holds.intro final () ⟨fuel, ran⟩ framed post))

end LeanSphincsProof
