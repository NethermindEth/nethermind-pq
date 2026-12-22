import Nethermind.PQ.Ethereum.LeanSphincs.Digest
import CIL.Safety.ExecutionStaticWorld
import CIL.Safety.Imports
import NethermindPQ.Hashing.Contracts
import CIL.Safety.StackLimitPreservation

/-!
# `Th`, given `Keccak256`

`Th` hashes with `Nethermind.PQ.Hashing.Keccak.Keccak256`, whose contract its gates import from `contracts/`. That
contract states the digest with the interface's copy of Keccak-256; `keccak256Bytes_eq` proves it equal to the
specification's, so `thContract` and the methods above it are stated over `keccakBytes`. This module imports the
interface, which only a gate's workspace holds, so `leancil gates` checks it and `lake build` does not.
`prove_climb` proves `Climb`, which hashes through `Th`, for every gate whose extraction links it.
-/

open CIL.Safety
open CIL (W32 W64)
namespace LeanSphincsProof

/-- Imported methods can introduce static fields beyond those in the caller's
    extraction. Keep the Keccak table valid across the whole linked program. -/
def hashDescriptors (program : CIL.Program) : List CIL.StaticDescriptor :=
  programStaticDescriptors program ++ [Nethermind.PQ.Hashing.roundConstants]

def withHashStatics {α β : Type} (program : CIL.Program) (contract : MethodContract α β) : MethodContract α β :=
  { contract with pre := fun c m => StaticWorldValid (hashDescriptors program) m ∧ contract.pre c m }

theorem hash_world_invoke {program : CIL.Program} {fuel method : Nat} {args values : List Value} {m final : Memory}
    (hm : m.WellFormed) (world : StaticWorldValid (hashDescriptors program) m)
    (ran : invoke program fuel method args m = .ok (final, values)) :
    StaticWorldValid (hashDescriptors program) final := by
  -- Append an unused body so the preservation theorem also tracks the imported
  -- field. A successful invocation is unchanged by this extension.
  let extra : CIL.Method :=
    { code := [], locals := [], returnsValue := false, staticSites := [(0, Nethermind.PQ.Hashing.roundConstants)] }
  have eq : programStaticDescriptors (program ++ [extra]) = hashDescriptors program := by
    simp only [programStaticDescriptors, hashDescriptors, List.flatMap_append]
    rfl
  have ran' := invoke_extend (linked := program ++ [extra]) ⟨[extra], rfl⟩ _ _ _ _ (.ok (final, values))
    (fun _ h => nomatch h) ran
  rw [← eq] at world ⊢
  exact invoke_preserves_static_world _ _ _ _ _ _ _ hm world ran'

theorem rounds_world {program : CIL.Program} {m : Memory}
    (world : StaticWorldValid (hashDescriptors program) m) :
    StaticWorldValid [Nethermind.PQ.Hashing.roundConstants] m :=
  StaticWorldValid.right world

private theorem absorbWith_eq {m : Type → Type} [Monad m]
    (π : Nethermind.PQ.Hashing.Keccak.KeccakState → m Nethermind.PQ.Hashing.Keccak.KeccakState) (first : UInt8) :
    ∀ count state data, Nethermind.PQ.Hashing.Keccak.absorbWith π first count state data =
      leanSphincs.Keccak.absorbWith π first count state data
  | 0, _, _ => rfl
  | count + 1, _, _ => by
    simp only [Nethermind.PQ.Hashing.Keccak.absorbWith, leanSphincs.Keccak.absorbWith]
    congr 1
    funext state
    exact absorbWith_eq π first count state _

/-- The interface's Keccak-256 is the specification's. -/
theorem keccak256_eq : Nethermind.PQ.Hashing.Keccak.keccak256 = leanSphincs.Keccak.keccak256 := by
  funext data
  simp only [Nethermind.PQ.Hashing.Keccak.keccak256, leanSphincs.Keccak.keccak256,
    Nethermind.PQ.Hashing.Keccak.keccak256With, leanSphincs.Keccak.keccak256With, absorbWith_eq]
  rfl

/-- The digest `keccak256Contract` states is `keccakBytes`. -/
theorem keccak256Bytes_eq : Nethermind.PQ.Hashing.keccak256Bytes = keccakBytes := by
  funext bytes
  simp only [Nethermind.PQ.Hashing.keccak256Bytes, keccakBytes, keccak256_eq]
  rfl

/-- `prove_th holds callee body method` proves `holds`, that `Th` meets `thContract` in every program linking the gate's
    extraction whose `Keccak256` import meets `keccak256Contract`, where `callee` and `body` are bound to `Th` and
    `method` is its `Extracted` method. -/
syntax "prove_th " ident ident ident ident : command

open Lean Elab Command in
set_option hygiene false in
elab_rules : command
  | `(prove_th $holds $callee $body $method) => do
    let methodLemma ← `(Lean.Parser.Tactic.simpLemma| $method:ident)
    elabCommand (← `(
      bind_entry thEntry (memory : Memory) (buffer output : SpanView) (payload : W32)
          (formed : memory.WellFormed) (valid : buffer.validate memory = .ok ()) (width : buffer.width = 1)
          (readOnly : buffer.writable = false) (oValid : output.validate memory = .ok ()) (oWidth : output.width = 1)
          (writable : output.writable = true) :=
        $body with [.bufferSpan buffer, .scalar (.i32 payload), .bufferSpan output]
        from memory allocating formed simplifying [valid, width, readOnly, oValid, oWidth, writable]))
    elabCommand (← `(
      theorem $holds : HoldsGiven Extracted.program Extracted.ImportsHold
          (fun linked => (thContract (hashDescriptors linked)).Holds linked $callee) := by
          rintro linked ⟨rest, rfl⟩ keccak
          have found : (Extracted.program ++ rest)[$callee]? = some $body := by
            have own := $(mkIdent (callee.getId ++ `found))
            rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp own).1]
            exact own
          rintro ⟨buffer, source, payload, bytes, output, target⟩ memory
            ⟨world, formed, valid, width, readOnly, address, long, fits, readBytes, oValid, oWidth, writable, oAddress, room,
              access, stack, stackMax⟩
          dsimp only [thContract, MethodContract.Returns]
          obtain ⟨entered, enter⟩ := thEntry.checked memory buffer output payload formed valid width readOnly oValid oWidth
            writable
          have setup := enter.setup
          obtain rfl : entered = memory := by
            simp [enterFrame, $methodLemma, makeLocals, makeParameterHomes, makeLocal, storeLocal,
              valid, width, readOnly, oValid, oWidth, writable, Value.hasUnspecified, checkedAt, Except.mapError,
              Bind.bind, Except.bind, Pure.pure, Except.pure, thEntry.frame] at setup
            first | exact setup.2.symm | exact setup.symm
          refine WP.enter found (by simp [checkedValue, numericValue, valid, width, readOnly, oValid, oWidth, writable,
            checkedAt, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]) setup ?_
          obtain ⟨hash, m1, allocated, formed1, fresh, offset, below1, live1, hashRoom⟩ :=
            allocate_stack (frame := thEntry.frame entered buffer) (size := 32) formed (by decide) (by decide)
              (by simpa [thEntry.frame] using Nat.le_trans (show stackReservation 32 ≤ stackReservation 200 by decide) stack)
              stackMax
          have allocStep : step $method .localloc 2
              [.bufferSpan buffer, .scalar (.i32 payload), .bufferSpan output] (thEntry.frame entered buffer)
              [.scalar (.i64 32#64)] entered = .ok (.next 3 [.reference (.address hash)]
                ({ thEntry.frame entered buffer with owned := hash.allocation :: (thEntry.frame entered buffer).owned, stackBytes := (thEntry.frame entered buffer).stackBytes + stackReservation 32 } : Frame) m1) := by
            rw [step_localloc_eq]
            simp [unspecifiedOperands, Value.hasUnspecified, CIL.Value.hasUnspecified, localAllocation, allocated, $methodLemma, Bind.bind,
              Except.bind, Pure.pure, Except.pure]
          have hashValid : SpanView.validate ⟨.address hash, 32, 1, true⟩ m1 = .ok () :=
            SpanView.validate_of_access formed1 (by simpa using hashRoom) (by decide) (by decide)
          cil_contract_steps [found, allocStep, hashValid, thEntry.frame]
          have bufferShort : buffer.length < 2 ^ 31 := by
            have v := valid
            simp only [SpanView.validate] at v
            split at v <;> simp_all
            split at v <;> simp_all
          have sourceOld : source.allocation < entered.nextIdentity := by
            obtain ⟨reference, length, w, mode⟩ := buffer
            simp only at address
            subst address
            exact formed.form_bound (SpanView.validate_reference_valid valid (by have := fits; simp only at this; omega))
          have bufValid1 : buffer.validate m1 = .ok () := by
            obtain ⟨reference, length, w, mode⟩ := buffer
            simp only at address
            subst address
            rw [below1.spanView_validate sourceOld]; exact valid
          have inputLength : (42 + payload : W32).toNat = bytes.length := by
            rw [long, BitVec.toNat_add, Nat.mod_eq_of_lt] <;> simp <;> omega
          obtain ⟨input, cut, inputLen, inputWidth, inputMode⟩ :=
            SpanView.slice_succeeds buffer m1 0 bytes.length bufValid1 (by omega)
          rw [← inputLength] at cut
          have fitsNat : (42 + payload : W32).toNat ≤ buffer.length := by omega
          have rangeOk : (decide (0 ≤ buffer.length) && decide ((42 + payload : W32).toNat ≤ buffer.length - 0)) = true := by
            simp; omega
          cil_contract_steps [found, bufValid1, cut, width, readOnly, rangeOk]
          have inputRef := SpanView.slice_reference buffer input m1 0 _ source address cut
          have inputValid := SpanView.slice_valid buffer input m1 0 _ cut
          simp only [Nat.zero_mul, Nat.add_zero] at inputRef
          have sourceRead : read m1 source bytes.length 1 = .ok bytes := by
            rw [below1.read source sourceOld]; exact readBytes
          have keccakHolds : Nethermind.PQ.Hashing.keccak256Contract.Holds (Extracted.program ++ rest) _ := keccak
          cil_contract_step [found, hashValid]
          have rounds := rounds_world (allocateStack_preserves_static_world formed world allocated)
          cil_contract_call keccakHolds
            (⟨input, ⟨.address hash, 32, 1, true⟩, source, hash, bytes⟩ : Nethermind.PQ.Hashing.Keccak256Call)
            [formed1, rounds, inputValid, inputWidth.trans width, inputMode.trans readOnly, inputRef, inputLen, sourceRead,
              hashValid, hashRoom, show stackReservation 200 ≤ m1.stackLimit by rw [allocateStack_stackLimit allocated]; exact stack,
              show m1.stackLimit ≤ maxDynamicStack by rw [allocateStack_stackLimit allocated]; exact stackMax] with m2 out2 call2
          have formed2 := call2.wellFormed formed1
          have hashed : read m2 hash 32 1 = .ok (keccakBytes bytes) := by rw [← keccak256Bytes_eq]; exact call2.post
          have hashValid2 : SpanView.validate ⟨.address hash, 32, 1, true⟩ m2 = .ok () :=
            SpanView.validate_of_access formed2 (by simpa using read_access hashed) (by decide) (by decide)
          have prefixRead := read_slice_bytes_zero formed2 hashed 20 (by decide) (by decide)
          obtain ⟨digest, cutDigest, digestLen, digestWidth, digestMode⟩ :=
            SpanView.slice_succeeds _ m2 0 20 hashValid2 (by simp)
          have digestRef := SpanView.slice_reference _ digest m2 0 20 hash rfl cutDigest
          simp only [Nat.zero_mul, Nat.add_zero] at digestRef
          have digestValid := SpanView.slice_valid _ _ _ _ _ cutDigest
          have outOld : target.allocation < entered.nextIdentity := by
            obtain ⟨reference, length, w, mode⟩ := output
            simp only at oAddress
            subst oAddress
            exact formed.form_bound (SpanView.validate_reference_valid oValid (by simp only at room; omega))
          have b0 : BufferAt 20 entered entered output target [] :=
            ⟨formed, oValid, outOld, Contents.nil, fun _ => by simpa [Reference.element] using access, Confined.refl _ _,
              by simp⟩
          have framed2 : Confined [] entered m2 :=
            (((Confined.ofMemoryBelow below1 (Nat.le_refl _) (by rw [← fresh]; exact Nat.le_of_lt live1)).trans call2.framed).forget_fresh
              (fresh := [(hash, 32)]) (footprint := []) (by simp [fresh]))
          have b2 := b0.across oAddress formed2 framed2
          obtain ⟨m3, w3, b3⟩ := b2.write ((keccakBytes bytes).take 20) (by simp [keccak_length])
            (by simp [keccak_length])
          have w3' : write m2 target ((keccakBytes bytes).take 20) 1 = .ok m3 := by
            simpa [Reference.element] using w3
          let frame3 : Frame := { thEntry.frame entered buffer with
            locals := [.span 1 true (some ⟨.address hash, 32, 1, true⟩), .span 1 true (some digest), .span 1 false (some buffer)]
            owned := [hash.allocation]
            stackBytes := stackReservation 32 }
          have copy := copy_step (body := $method) (pc := 21) (frame := frame3) (slot := 1) rfl digestValid
            digestWidth digestMode digestRef digestLen (by decide) b2.valid oWidth writable oAddress room
            (by simpa [keccak_length] using prefixRead) (by simpa [keccak_length] using w3')
          dsimp only [frame3, thEntry.frame] at copy
          simp only [Nethermind.PQ.Hashing.keccak256Contract, List.append_nil]
          cil_contract_steps [found, hashValid2, cutDigest, digestValid, copy]
          cil_contract_steps [found, digestValid, digestWidth, digestMode, b2.valid, copy]
          have owned : ∀ id ∈ [hash.allocation], entered.nextIdentity ≤ id := by simp [fresh]
          refine ⟨b3.framed.after_leaveFrame owned, (), rfl, ?_⟩
          rw [(leaveFrame_preserves_memory_below _ m3 _ owned).read target outOld]
          simpa [keccak_length] using write_readback _ _ _ _ _ w3'
))

/-- The frame at the loop test: the count's home, the last sibling and the homes of the three span arguments. -/
def climbFrame (memory : Memory) (buffer path node : SpanView) (home : Reference) (sibling : SpanView) : Frame :=
  { activation := memory.nextIdentity,
    locals := [.bytes .word32 home, .span 1 false (some sibling), .span 1 true (some buffer), .span 1 false (some path),
      .span 1 true (some node)],
    owned := [home.allocation] }

/-- A state of `Climb`'s loop: the count and the last sibling, over `climbFrame`. -/
abbrev ClimbState (memory : Memory) (buffer path node : SpanView) (base nodeAt home : Reference) :=
  FrameState [(base.element 1 20, 1 * 62), (nodeAt, 1 * 20)] memory
    [.word32, .span 1 false, .span 1 true, .span 1 false, .span 1 true] (W32 × SpanView)
    (fun s => [.bytes .word32 home, .span 1 false (some s.2), .span 1 true (some buffer), .span 1 false (some path),
      .span 1 true (some node)])
    fun s => [some (.i32 s.1), none, none, none, none]

theorem addressBytes_length (layer : W32) (tree : W64) (type keyPair word2 word3 : W32) :
    (addressBytes layer tree type keyPair word2 word3).length = 22 := by
  simp [addressBytes, bigEndian]

theorem apart_inside {r b : Reference} {w s n total : Nat} (apart : Apart r w (b, total))
    (fits : s + n ≤ total) : Apart r w (b.element 1 s, n) := by
  rcases apart with h | h | h
  · exact Or.inl (by simpa [Reference.element] using h)
  · exact Or.inr (Or.inl (by dsimp only at h ⊢; simp only [Reference.element]; omega))
  · exact Or.inr (Or.inr (by dsimp only at h ⊢; simp only [Reference.element]; omega))

theorem apart_at {r b : Reference} {w total : Nat} (apart : Apart r w (b, total)) :
    Apart r w (b.element 1 0, total) := by
  simpa [Reference.element] using apart

theorem and31 (x : W32) (small : x.toNat < 32) : (x &&& 31#32).toNat % 32 = x.toNat := by
  rw [BitVec.toNat_and, show (31#32).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.reducePow]
  omega

theorem succ_toNat (z : W32) (small : z.toNat < 20) : (z + 1).toNat = z.toNat + 1 := by
  bv_omega

theorem succ_ofNat (z : W32) (small : z.toNat < 20) : z + 1 = BitVec.ofNat 32 (z.toNat + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [succ_toNat z small, BitVec.toNat_ofNat]
  omega

/-- `prove_climb holds callee body thCallee waCallee thGiven waHolds` proves `holds`, that `Climb` meets `climbContract`
    in every program linking the gate's extraction whose `Keccak256` import meets `keccak256Contract`, where `callee`
    and `body` are bound to `Climb`, `thCallee` and `waCallee` to the `Th` and `WriteAddress` it calls, `thGiven` is
    `prove_th`'s theorem and `waHolds` is `prove_write_address`'s. -/
syntax "prove_climb " ident ident ident ident ident ident ident : command

open Lean Elab Command in
set_option hygiene false in
elab_rules : command
  | `(prove_climb $holds $callee $body $thCallee $waCallee $thGiven $waHolds) => do
    elabCommand (← `(
      bind_call climbAddressSite := $waCallee from $body))
    elabCommand (← `(
      bind_call climbThSite := $thCallee from $body))
    elabCommand (← `(
      bind_entry climbEntry (memory : Memory) (buffer : SpanView) (layer : W32) (tree : W64) (type keyPair position : W32)
          (path : SpanView) (height : W32) (node : SpanView)
          (formed : memory.WellFormed) (valid : buffer.validate memory = .ok ()) (width : buffer.width = 1)
          (writable : buffer.writable = true) (pValid : path.validate memory = .ok ()) (pWidth : path.width = 1)
          (readOnly : path.writable = false) (nValid : node.validate memory = .ok ()) (nWidth : node.width = 1)
          (nWritable : node.writable = true) :=
        $body with [.bufferSpan buffer, .scalar (.i32 layer), .scalar (.i64 tree), .scalar (.i32 type),
          .scalar (.i32 keyPair), .scalar (.i32 position), .bufferSpan path, .scalar (.i32 height), .bufferSpan node]
        from memory allocating formed simplifying [valid, width, writable, pValid, pWidth, readOnly, nValid, nWidth,
          nWritable]))
    elabCommand (← `(
      bind_loop climbLoop := $body))
    elabCommand (← `(
      bind_cutpoint climbHeader (memory : Memory) (buffer path node : SpanView) (base nodeAt home : Reference) (height : W32)
          (state : ClimbState memory buffer path node base nodeAt home) :=
        $body at climbLoop.latch matching (· matches .blt _)
        with climbFrame memory buffer path node home state.values.2,
          [.scalar (.i32 height), .scalar (.i32 state.values.1)], state.memory))
    elabCommand (← `(
      set_option maxHeartbeats 400000 in
      theorem climb_loop_runs (memory : Memory) (buffer : SpanView) (layer : W32) (tree : W64) (type keyPair position : W32)
          (path : SpanView) (height : W32) (node : SpanView) (base nodeAt : Reference)
          (formed : memory.WellFormed) (valid : buffer.validate memory = .ok ()) (width : buffer.width = 1)
          (writable : buffer.writable = true) (pValid : path.validate memory = .ok ()) (pWidth : path.width = 1)
          (readOnly : path.writable = false) (nValid : node.validate memory = .ok ()) (nWidth : node.width = 1)
          (nWritable : node.writable = true) (rest : CIL.Program)
          (found : (Extracted.program ++ rest)[$callee]? = some $body) (P pathBytes start : List (BitVec 8))
          (pathAt : Reference) (prefixRead : read memory base 20 1 = .ok P)
          (room : access memory (base.element 1 20) 62 1 true = .ok ())
          (pRead : read memory pathAt (20 * height.toNat) 1 = .ok pathBytes)
          (nRead : read memory nodeAt 20 1 = .ok start) (nAccess : access memory nodeAt 20 1 true = .ok ())
          (nodeApart : Apart nodeAt 20 (base, climbBufLen))
          (stack : stackReservation 200 ≤ memory.stackLimit) (stackMax : memory.stackLimit ≤ maxDynamicStack)
          (world : StaticWorldValid (hashDescriptors (Extracted.program ++ rest)) memory)
          (thHolds : (thContract (hashDescriptors (Extracted.program ++ rest))).Holds (Extracted.program ++ rest) $thCallee)
          (waHolds : writeAddressContract.Holds (Extracted.program ++ rest) $waCallee)
          (address : buffer.reference = .address base) (long : climbBufLen ≤ buffer.length)
          (pAddress : path.reference = .address pathAt) (pLong : 20 * height.toNat ≤ path.length)
          (nAddress : node.reference = .address nodeAt) (nLong : node.length = 20) (short : height.toNat ≤ 20)
          (pathApart : Apart pathAt (20 * height.toNat) (base, climbBufLen))
          (pathNodeApart : Apart pathAt (20 * height.toNat) (nodeAt, 20)) :
          ∃ fuel final, invoke (Extracted.program ++ rest) fuel $callee
            [.bufferSpan buffer, .scalar (.i32 layer), .scalar (.i64 tree), .scalar (.i32 type), .scalar (.i32 keyPair),
              .scalar (.i32 position), .bufferSpan path, .scalar (.i32 height), .bufferSpan node] memory = .ok (final, []) ∧
            (Confined [(base.element 1 20, 1 * 62), (nodeAt, 1 * 20)] memory final ∧
              read final nodeAt 20 1 = .ok (climbNode P layer tree type keyPair position pathBytes height.toNat start)) := by
        obtain ⟨home, entered, enter⟩ := climbEntry.checked memory buffer layer tree type keyPair position path height node
          formed valid width writable pValid pWidth readOnly nValid nWidth nWritable
        refine invoke_loop_induction found ?_ enter.setup (climbHeader memory buffer path node base nodeAt home height)
            (fun s => s.values.1.toNat ≤ height.toNat ∧ s.memory.stackLimit = memory.stackLimit ∧
              StaticWorldValid (hashDescriptors (Extracted.program ++ rest)) s.memory ∧
              read s.memory nodeAt 20 1 =
                .ok (climbNode P layer tree type keyPair position pathBytes s.values.1.toNat start))
            (fun s => height.toNat - s.values.1.toNat) (fun first => ?_) ?_
        · cil_checked_side [valid, pValid, nValid]
        · cil_loop_recurse first ((0 : W32), (⟨.null, 0, 1, false⟩ : SpanView))
          case invariant =>
            have old : nodeAt.allocation < memory.nextIdentity := formed.access_bound nAccess
            have frameSetup := enterFrame_setup _ _ _ _ _ enter.setup
            dsimp only
            refine ⟨Nat.zero_le _, (storeLocal_stackLimit storing).trans frameSetup.stackLimit,
              storeLocal_preserves_static_world _ _ _ _ _ _
                (enterFrame_preserves_static_world _ _ _ _ _ _ formed world enter.setup) storing, ?_⟩
            rw [storedBelow.read nodeAt old 20 1, frameSetup.below.read nodeAt old 20 1, nRead]
            rfl
        rintro ⟨⟨z, sibling⟩, m, frame⟩ ⟨bounded, limit, worldM, nodeRead⟩ recurse
        dsimp only at bounded limit worldM nodeRead
        have small : height.toNat < 2 ^ 31 := by omega
        by_cases exit : z.toNat = height.toNat
        · have stays : ¬ z.toInt < height.toInt := by rw [BitVec.eq_of_toNat_eq exit]; exact Int.lt_irrefl _
          cil_loop_finish [stays]
          have frameSetup := enterFrame_setup _ _ _ _ _ enter.setup
          have old : nodeAt.allocation < memory.nextIdentity := formed.access_bound nAccess
          have owned : ∀ id ∈ (climbFrame memory buffer path node home sibling).owned, memory.nextIdentity ≤ id := by
            intro id member
            exact (frameSetup.fresh.2 id (by simpa [climbFrame, climbEntry.frame] using member)).1
          rw [(leaveFrame_preserves_memory_below _ m _ owned).read nodeAt old 20 1, nodeRead, exit]
        · have lower : z.toNat < height.toNat := by omega
          obtain ⟨s, cut, sv, sw, swr, sa, sl⟩ := SpanView.slice_bytes_from valid address width writable 20 (by omega)
          have bv := frame.caller_valid formed valid
          have pv := frame.caller_valid formed pValid
          have nv := frame.caller_valid formed nValid
          have cutm := frame.caller_slice formed cut
          cil_loop_advance [climbFrame, int_lt small lower, cutm, bv, pv, nv, width, writable, pWidth, readOnly, nWidth,
            nWritable, show 20 ≤ buffer.length by omega]
          have baseOld : (base.element 1 20).allocation < memory.nextIdentity := by
            obtain ⟨reference, length, w, mode⟩ := buffer
            simp only at address
            subst address
            simpa [Reference.element] using
              formed.form_bound (SpanView.validate_reference_valid valid (by simp at long; omega))
          have roomM : access m (base.element 1 20) 62 1 true = .ok () :=
            (frame.confined.access_write _ baseOld 62 1).trans room
          cil_loop_call waHolds (s, base.element 1 20, layer, tree, type, keyPair, z + 1,
            position >>> (BitVec.toNat (z + 1 &&& 31) % 32)) at climbAddressSite [climbFrame, sw, swr, sa, baseOld]
          case precondition.writeAddress =>
            refine ⟨frame.wellFormed, frame.caller_valid formed sv, sw, swr, sa, by omega, fun i bound => ?_⟩
            simpa [Reference.element, Nat.add_assoc] using access_slice frame.wellFormed roomM i 1 (by omega) (by omega)
          have zz : (z * 20).toNat = 20 * z.toNat := by
            rw [BitVec.toNat_mul]; simp; omega
          obtain ⟨sib, sibCut, sibLength, sibWidth, sibWritable⟩ :=
            SpanView.slice_succeeds path memory (z * 20).toNat 20 pValid (by omega)
          have sibCutM := calledFrame.caller_slice formed sibCut
          have sibValid := calledFrame.caller_valid formed (SpanView.slice_valid _ _ _ _ _ sibCut)
          have sibStore := storeLocal_span called (some sibling) sib 1 false sibValid (by rw [sibWidth, pWidth])
            (by rw [sibWritable, readOnly])
          have bvc := calledFrame.caller_valid formed valid
          have pvc := calledFrame.caller_valid formed pValid
          have nvc := calledFrame.caller_valid formed nValid
          obtain ⟨s40, cut40, sv40, sw40, swr40, sa40, sl40⟩ :=
            SpanView.slice_bytes_from valid address width writable 42 (by omega)
          obtain ⟨s58, cut58, sv58, sw58, swr58, sa58, sl58⟩ :=
            SpanView.slice_bytes_from valid address width writable 62 (by omega)
          have cut40c := calledFrame.caller_slice formed cut40
          have cut58c := calledFrame.caller_slice formed cut58
          have nodeC : read called nodeAt 20 1 =
              .ok (climbNode P layer tree type keyPair position pathBytes z.toNat start) :=
            confined.read_apart frame.wellFormed nodeRead (fun entry member => by
              simp only [List.mem_singleton] at member; subst member
              exact apart_inside nodeApart (by omega))
          have nodeLength := read_length nodeC
          have roomC : access called (base.element 1 20) 62 1 true = .ok () :=
            (confined.access_write _ (Nat.lt_of_lt_of_le baseOld frame.confined.grows) 62 1).trans roomM
          have sibAddress := SpanView.slice_reference path sib memory _ 20 pathAt pAddress sibCut
          rw [pWidth, Nat.mul_one] at sibAddress
          have sibRead : read memory { pathAt with offset := pathAt.offset + (z * 20).toNat } 20 1 =
              .ok ((pathBytes.drop (20 * z.toNat)).take 20) := by
            rw [← zz]; exact read_slice_bytes formed pRead _ 20 (by decide) (by omega)
          have sibApart : ∀ entry ∈ [(base.element 1 20, 1 * 62), (nodeAt, 1 * 20)],
              Apart { pathAt with offset := pathAt.offset + (z * 20).toNat } 20 entry := by
            intro entry member
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
            rcases member with rfl | rfl
            · exact (apart_inside pathApart (s := 20) (n := 1 * 62) (by omega)).sub (start := (z * 20).toNat) (count := 20)
                (by omega)
            · exact pathNodeApart.sub (start := (z * 20).toNat) (count := 20) (by omega)
          have sibLength' : ((pathBytes.drop (20 * z.toNat)).take 20).length = 20 := read_length sibRead
          by_cases bit : position >>> (BitVec.toNat (z &&& 31#32) % 32) &&& 1#32 = 0#32
          · have acc40 : access called (base.element 1 42)
                (climbNode P layer tree type keyPair position pathBytes z.toNat start).length 1
                true = .ok () := by
              rw [nodeLength]
              simpa [Reference.element, Nat.add_assoc] using access_slice calledFormed roomC 22 20 (by omega) (by omega)
            obtain ⟨m1, w1⟩ := write_succeeds acc40
            have copy1 := copy_step (body := $body) (pc := 40) (frame := climbFrame memory buffer path node home sib)
              (slot := 4) rfl nvc nWidth nWritable nAddress nLong (by decide) (calledFrame.caller_valid formed sv40) sw40
              swr40 sa40 (by omega) nodeC w1
            have frame1 := calledFrame.write w1 ⟨(base.element 1 20, 1 * 62), by simp, by
              simp [Within, Reference.element, nodeLength] <;> omega⟩ (by simpa [Reference.element] using baseOld)
            have room1 : access m1 (base.element 1 20) 62 1 true = .ok () :=
              (frame1.confined.access_write _ baseOld 62 1).trans room
            have acc58 : access m1 (base.element 1 62) ((pathBytes.drop (20 * z.toNat)).take 20).length 1 true =
                .ok () := by
              rw [sibLength']
              simpa [Reference.element, Nat.add_assoc] using access_slice frame1.wellFormed room1 42 20 (by omega)
                (by omega)
            obtain ⟨m2, w2⟩ := write_succeeds acc58
            have copy2 := copy_step (body := $body) (pc := 45) (frame := climbFrame memory buffer path node home sib)
              (slot := 1) rfl (frame1.caller_valid formed (SpanView.slice_valid _ _ _ _ _ sibCut))
              (by rw [sibWidth, pWidth]) (by rw [sibWritable, readOnly]) sibAddress sibLength (by decide)
              (frame1.caller_valid formed sv58) sw58 swr58 sa58 (by omega)
              (frame1.confined.read_apart formed sibRead sibApart) w2
            have frame2 := frame1.write w2 ⟨(base.element 1 20, 1 * 62), by simp, by
              simp [Within, Reference.element, sibLength'] <;> omega⟩ (by simpa [Reference.element] using baseOld)
            have bv2 := frame2.caller_valid formed valid
            have readOnlyStep : modelStep (some (.memory .spanReadOnly)) $body 58
                (climbFrame memory buffer path node home sib) [.bufferSpan buffer] m2 =
                .ok (.next 59 [.bufferSpan buffer.asReadOnly] (climbFrame memory buffer path node home sib) m2) := by
              rw [modelStep_memory]
              simp [unspecifiedOperands, viewOperandCount, viewOperands, spanView, CIL.MemoryOp.argumentCount,
                Value.hasUnspecified, staticInstruction, memoryInstruction, otherMemoryInstruction, bv2, checkedAt,
                Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
            cil_loop_advance [climbFrame, sibCutM, sibStore, bvc, pvc, nvc, width, writable, pWidth, readOnly, nWidth,
              nWritable, show (z * 20).toNat ≤ path.length by omega, show 20 ≤ path.length - (z * 20).toNat by omega, bit,
              cut40c, cut58c, show 42 ≤ buffer.length by omega, show 62 ≤ buffer.length by omega, copy1, copy2,
              readOnlyStep]
            have bitN : (position >>> z.toNat) &&& 1#32 = 0#32 := by rwa [and31 z (by omega)] at bit
            clear bit
            have nv2 := frame2.caller_valid formed nValid
            have room2 : access m2 (base.element 1 20) 62 1 true = .ok () :=
              (frame2.confined.access_write _ baseOld 62 1).trans room
            have nodeOld : nodeAt.allocation < memory.nextIdentity := formed.access_bound nAccess
            have nodeAcc2 : access m2 nodeAt 20 1 true = .ok () :=
              (frame2.confined.access_write nodeAt nodeOld 20 1).trans nAccess
            have world2 := world_after_write w2 (world_after_write w1 (hash_world_invoke frame.wellFormed worldM invoked))
            have stack2 : m2.stackLimit = memory.stackLimit :=
              (write_stackLimit w2).trans ((write_stackLimit w1).trans
                ((invoke_preserves_stackLimit _ _ _ _ _ _ _ invoked).trans limit))
            have rP : read m2 base 20 1 = .ok P :=
              frame2.confined.read_apart formed prefixRead (fun entry member => by
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
                rcases member with rfl | rfl
                · exact Or.inr (Or.inl (by simp [Reference.element]))
                · rcases nodeApart with h | h | h
                  · exact Or.inl (Ne.symm h)
                  · exact Or.inr (Or.inr (by dsimp only at h ⊢; omega))
                  · exact Or.inr (Or.inl (by dsimp only at h ⊢; omega)))
            have addrC := (returned.after_write_apart w1 (Or.inr (Or.inl (by
                dsimp only; simp only [Reference.element, addressBytes_length]; omega)))).after_write_apart w2
              (Or.inr (Or.inl (by dsimp only; simp only [Reference.element, addressBytes_length]; omega)))
            have rAddr : read m2 { base with offset := base.offset + 20 } 22 1 = .ok (addressBytes layer tree type keyPair
                (z + 1) (position >>> ((z + 1 &&& 31).toNat % 32))) := by
              have r := addrC.read frame2.wellFormed (by decide)
                (access_slice_zero frame2.wellFormed room2 _ (by rw [addressBytes_length]; decide)
                  (by rw [addressBytes_length]; decide))
              rw [addressBytes_length] at r
              simpa [elementBytes_one, Reference.element] using r
            have rCur : read m2 { base with offset := base.offset + (20 + 22) } 20 1 =
                .ok (climbNode P layer tree type keyPair position pathBytes z.toNat start) := by
              have r1 := write_readback _ _ _ _ _ w1
              rw [nodeLength] at r1
              simpa [Reference.element] using
                write_preserves_disjoint_read w2 r1 (Or.inr (Or.inl (by simp only [Reference.element]; omega)))
            have rSib : read m2 { base with offset := base.offset + (20 + 22 + 20) } 20 1 =
                .ok ((pathBytes.drop (20 * z.toNat)).take 20) := by
              have r2 := write_readback _ _ _ _ _ w2
              rw [sibLength'] at r2
              simpa [Reference.element] using r2
            have whole := read_append_of_wellFormed frame2.wellFormed
              (read_append_of_wellFormed frame2.wellFormed (read_append_of_wellFormed frame2.wellFormed rP rAddr) rCur) rSib
            simp only [List.append_assoc] at whole
            rw [show buffer.asReadOnly = (⟨buffer.reference, buffer.length, buffer.width, false⟩ : SpanView) from rfl]
            have roValid : (⟨buffer.reference, buffer.length, buffer.width, false⟩ : SpanView).validate m2 = .ok () := by
              first | exact bv2 | simpa [SpanView.validate] using bv2
            have roValid' : (⟨.address base, buffer.length, 1, false⟩ : SpanView).validate m2 = .ok () := by
              rw [← address, ← width]; exact roValid
            cil_loop_call thHolds ((⟨.address base, buffer.length, 1, false⟩ : SpanView),
              base, (40 : W32), P ++ (addressBytes layer tree type keyPair (z + 1)
              (position >>> ((z + 1 &&& 31).toNat % 32)) ++ (climbNode P layer tree type keyPair position pathBytes z.toNat
                start ++ (pathBytes.drop (20 * z.toNat)).take 20)), node, nodeAt) at climbThSite
              [climbFrame, roValid', nv2, width, writable, nWidth, nWritable, address, nAddress]
            case precondition.th =>
              have bytesLength := read_length whole
              refine ⟨world2, frame2.wellFormed, roValid', rfl, rfl, rfl, ?_, ?_, ?_, nv2, nWidth, nWritable, nAddress,
                by omega, nodeAcc2, by rw [stack2]; exact stack, by rw [stack2]; exact stackMax⟩
              · rw [bytesLength]; decide
              · rw [bytesLength]; omega
              · rw [bytesLength]; exact whole
            have zs := succ_toNat z (by omega)
            have sibFrame := calledFrame_1.set_local 1 (.span 1 false (some sib))
            simp only [List.set] at sibFrame
            clear calledFrame_1
            cil_loop_recurse recurse (z + 1, sib)
            case invariant =>
              dsimp only
              refine ⟨by rw [zs]; omega,
                (storeLocal_stackLimit storing).trans
                  ((invoke_preserves_stackLimit _ _ _ _ _ _ _ invoked_1).trans stack2),
                storeLocal_preserves_static_world _ _ _ _ _ _ (hash_world_invoke frame2.wellFormed world2 invoked_1) storing, ?_⟩
              rw [storedBelow.read nodeAt nodeOld 20 1, returned_1, zs]
              simp only [climbNode, climbStep]
              rw [ite_eq_left_of_eq_true _ _ (eq_true bitN),
                show (z + 1 &&& 31).toNat % 32 = (z + 1).toNat from and31 (z + 1) (by rw [zs]; omega), zs,
                succ_ofNat z (by omega)]
              all_goals simp only [List.append_assoc]
            case measure =>
              dsimp only
              rw [zs]
              omega
          · have acc40 : access called (base.element 1 42) ((pathBytes.drop (20 * z.toNat)).take 20).length 1 true =
                .ok () := by
              rw [sibLength']
              simpa [Reference.element, Nat.add_assoc] using access_slice calledFormed roomC 22 20 (by omega) (by omega)
            obtain ⟨m1, w1⟩ := write_succeeds acc40
            have copy1 := copy_step (body := $body) (pc := 51) (frame := climbFrame memory buffer path node home sib)
              (slot := 1) rfl (calledFrame.caller_valid formed (SpanView.slice_valid _ _ _ _ _ sibCut))
              (by rw [sibWidth, pWidth]) (by rw [sibWritable, readOnly]) sibAddress sibLength (by decide)
              (calledFrame.caller_valid formed sv40) sw40 swr40 sa40 (by omega)
              (calledFrame.confined.read_apart formed sibRead sibApart) w1
            have frame1 := calledFrame.write w1 ⟨(base.element 1 20, 1 * 62), by simp, by
              simp [Within, Reference.element, sibLength'] <;> omega⟩ (by simpa [Reference.element] using baseOld)
            have room1 : access m1 (base.element 1 20) 62 1 true = .ok () :=
              (frame1.confined.access_write _ baseOld 62 1).trans room
            have acc58 : access m1 (base.element 1 62)
                (climbNode P layer tree type keyPair position pathBytes z.toNat start).length 1 true = .ok () := by
              rw [nodeLength]
              simpa [Reference.element, Nat.add_assoc] using access_slice frame1.wellFormed room1 42 20 (by omega)
                (by omega)
            obtain ⟨m2, w2⟩ := write_succeeds acc58
            have nodeM1 : read m1 nodeAt 20 1 =
                .ok (climbNode P layer tree type keyPair position pathBytes z.toNat start) := by
              refine write_preserves_disjoint_read w1 nodeC ?_
              rw [sibLength']
              exact apart_inside nodeApart (s := 42) (n := 20) (by omega)
            have copy2 := copy_step (body := $body) (pc := 56) (frame := climbFrame memory buffer path node home sib)
              (slot := 4) rfl (frame1.caller_valid formed nValid) nWidth nWritable nAddress nLong (by decide)
              (frame1.caller_valid formed sv58) sw58 swr58 sa58 (by omega) nodeM1 w2
            have frame2 := frame1.write w2 ⟨(base.element 1 20, 1 * 62), by simp, by
              simp [Within, Reference.element, nodeLength] <;> omega⟩ (by simpa [Reference.element] using baseOld)
            have bv2 := frame2.caller_valid formed valid
            have readOnlyStep : modelStep (some (.memory .spanReadOnly)) $body 58
                (climbFrame memory buffer path node home sib) [.bufferSpan buffer] m2 =
                .ok (.next 59 [.bufferSpan buffer.asReadOnly] (climbFrame memory buffer path node home sib) m2) := by
              rw [modelStep_memory]
              simp [unspecifiedOperands, viewOperandCount, viewOperands, spanView, CIL.MemoryOp.argumentCount,
                Value.hasUnspecified, staticInstruction, memoryInstruction, otherMemoryInstruction, bv2, checkedAt,
                Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
            cil_loop_advance [climbFrame, sibCutM, sibStore, bvc, pvc, nvc, width, writable, pWidth, readOnly, nWidth,
              nWritable, show (z * 20).toNat ≤ path.length by omega, show 20 ≤ path.length - (z * 20).toNat by omega, bit,
              cut40c, cut58c, show 42 ≤ buffer.length by omega, show 62 ≤ buffer.length by omega, copy1, copy2,
              readOnlyStep]
            have bitN : PLift (¬(position >>> z.toNat) &&& 1#32 = 0#32) := ⟨by rwa [and31 z (by omega)] at bit⟩
            clear bit copy1 copy2 readOnlyStep nodeM1
            have nv2 := frame2.caller_valid formed nValid
            have room2 : access m2 (base.element 1 20) 62 1 true = .ok () :=
              (frame2.confined.access_write _ baseOld 62 1).trans room
            have nodeOld : nodeAt.allocation < memory.nextIdentity := formed.access_bound nAccess
            have nodeAcc2 : access m2 nodeAt 20 1 true = .ok () :=
              (frame2.confined.access_write nodeAt nodeOld 20 1).trans nAccess
            have world2 := world_after_write w2 (world_after_write w1 (hash_world_invoke frame.wellFormed worldM invoked))
            have stack2 : m2.stackLimit = memory.stackLimit :=
              (write_stackLimit w2).trans ((write_stackLimit w1).trans
                ((invoke_preserves_stackLimit _ _ _ _ _ _ _ invoked).trans limit))
            have rP : read m2 base 20 1 = .ok P :=
              frame2.confined.read_apart formed prefixRead (fun entry member => by
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
                rcases member with rfl | rfl
                · exact Or.inr (Or.inl (by simp [Reference.element]))
                · rcases nodeApart with h | h | h
                  · exact Or.inl (Ne.symm h)
                  · exact Or.inr (Or.inr (by dsimp only at h ⊢; omega))
                  · exact Or.inr (Or.inl (by dsimp only at h ⊢; omega)))
            have addrC := (returned.after_write_apart w1 (Or.inr (Or.inl (by
                dsimp only; simp only [Reference.element, addressBytes_length]; omega)))).after_write_apart w2
              (Or.inr (Or.inl (by dsimp only; simp only [Reference.element, addressBytes_length]; omega)))
            have rAddr : read m2 { base with offset := base.offset + 20 } 22 1 = .ok (addressBytes layer tree type keyPair
                (z + 1) (position >>> ((z + 1 &&& 31).toNat % 32))) := by
              have r := addrC.read frame2.wellFormed (by decide)
                (access_slice_zero frame2.wellFormed room2 _ (by rw [addressBytes_length]; decide)
                  (by rw [addressBytes_length]; decide))
              rw [addressBytes_length] at r
              simpa [elementBytes_one, Reference.element] using r
            have rSib : read m2 { base with offset := base.offset + (20 + 22) } 20 1 =
                .ok ((pathBytes.drop (20 * z.toNat)).take 20) := by
              have r1 := write_readback _ _ _ _ _ w1
              rw [sibLength'] at r1
              simpa [Reference.element] using
                write_preserves_disjoint_read w2 r1 (Or.inr (Or.inl (by simp only [Reference.element]; omega)))
            have rCur : read m2 { base with offset := base.offset + (20 + 22 + 20) } 20 1 =
                .ok (climbNode P layer tree type keyPair position pathBytes z.toNat start) := by
              have r2 := write_readback _ _ _ _ _ w2
              rw [nodeLength] at r2
              simpa [Reference.element] using r2
            have whole := read_append_of_wellFormed frame2.wellFormed
              (read_append_of_wellFormed frame2.wellFormed (read_append_of_wellFormed frame2.wellFormed rP rAddr) rSib) rCur
            simp only [List.append_assoc] at whole
            rw [show buffer.asReadOnly = (⟨buffer.reference, buffer.length, buffer.width, false⟩ : SpanView) from rfl]
            have roValid : (⟨buffer.reference, buffer.length, buffer.width, false⟩ : SpanView).validate m2 = .ok () := by
              first | exact bv2 | simpa [SpanView.validate] using bv2
            have roValid' : (⟨.address base, buffer.length, 1, false⟩ : SpanView).validate m2 = .ok () := by
              rw [← address, ← width]; exact roValid
            refine CIL.Safety.loop_terminates_call thHolds ((⟨.address base, buffer.length, 1, false⟩ : SpanView),
              base, (40 : W32), P ++ (addressBytes layer tree type keyPair (z + 1)
              (position >>> ((z + 1 &&& 31).toNat % 32)) ++ ((pathBytes.drop (20 * z.toNat)).take 20 ++
                climbNode P layer tree type keyPair position pathBytes z.toNat start)), node, nodeAt)
              (by cil_lookup [climbFrame]) climbThSite.call
              (by cil_checked_step_normalized [CIL.truth, climbFrame, roValid', nv2, width, writable, nWidth, nWritable,
                address, nAddress])
              (by rfl) ?_ ?_
            · have bytesLength := read_length whole
              refine ⟨world2, frame2.wellFormed, roValid', rfl, rfl, rfl, ?_, ?_, ?_, nv2, nWidth, nWritable, nAddress,
                by omega, nodeAcc2, by rw [stack2]; exact stack, by rw [stack2]; exact stackMax⟩
              · rw [bytesLength]; decide
              · rw [bytesLength]; omega
              · rw [bytesLength]; exact whole
            intro called_1 output_1 call
            obtain ⟨_, invoked_1⟩ := call.invoked
            have confined_1 := call.framed
            have returned_1 := call.post
            clear call
            dsimp only [thContract] at returned_1 confined_1 ⊢
            have calledFormed_1 := invoke_preserves_wellFormed _ _ _ _ _ _ _ frame2.wellFormed invoked_1
            have calledFrame_1 := frame2.after_confined confined_1 calledFormed_1
              (fun entry member => by
                simp only [List.mem_singleton] at member; subst member
                exact ⟨(nodeAt, 1 * 20), by simp, by simp [Within]⟩)
              (fun entry member => by
                simp only [List.mem_singleton] at member; subst member
                exact nodeOld)
            have zs := succ_toNat z (by omega)
            have sibFrame := calledFrame_1.set_local 1 (.span 1 false (some sib))
            simp only [List.set] at sibFrame
            clear calledFrame_1
            cil_loop_recurse recurse (z + 1, sib)
            case invariant =>
              dsimp only
              refine ⟨by rw [zs]; omega,
                (storeLocal_stackLimit storing).trans
                  ((invoke_preserves_stackLimit _ _ _ _ _ _ _ invoked_1).trans stack2),
                storeLocal_preserves_static_world _ _ _ _ _ _ (hash_world_invoke frame2.wellFormed world2 invoked_1) storing, ?_⟩
              rw [storedBelow.read nodeAt nodeOld 20 1, returned_1, zs]
              simp only [climbNode, climbStep]
              rw [ite_eq_right_of_eq_false _ _ (eq_false bitN.down),
                show (z + 1 &&& 31).toNat % 32 = (z + 1).toNat from and31 (z + 1) (by rw [zs]; omega), zs,
                succ_ofNat z (by omega)]
              all_goals simp only [List.append_assoc]
            case measure =>
              dsimp only
              rw [zs]
              omega))
    elabCommand (← `(
      theorem $holds : HoldsGiven Extracted.program Extracted.ImportsHold
          (fun linked => (withHashStatics linked climbContract).Holds linked $callee) := by
        rintro linked ⟨rest, rfl⟩ keccak
        have thHolds := $thGiven _ ⟨rest, rfl⟩ keccak
        have waHolds := ($waHolds).extend (linked := Extracted.program ++ rest) ⟨rest, rfl⟩
        have found : (Extracted.program ++ rest)[$callee]? = some $body := by
          have own := $(mkIdent (callee.getId ++ `found))
          rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp own).1]; exact own
        rintro ⟨buffer, base, layer, tree, type, keyPair, position, path, pathAt, height, node, nodeAt, P, pathBytes, start⟩
          memory ⟨world, formed, valid, width, writable, address, long, prefixRead, room, pValid, pWidth, readOnly, pAddress, pLong,
            pRead, nValid, nWidth, nWritable, nAddress, nLong, nRead, nAccess, short, nodeApart, pathApart, pathNodeApart,
            stack, stackMax⟩
        have runs := climb_loop_runs memory buffer layer tree type keyPair position path height node base nodeAt formed valid width
          writable pValid pWidth readOnly nValid nWidth nWritable rest found P pathBytes start pathAt prefixRead room pRead
          nRead nAccess nodeApart stack stackMax world thHolds waHolds address long pAddress pLong nAddress nLong short pathApart
          pathNodeApart
        obtain ⟨fuel, final, ran, framed, post⟩ := runs
        exact MethodContract.Holds.intro final () ⟨fuel, ran⟩ framed post))

end LeanSphincsProof
