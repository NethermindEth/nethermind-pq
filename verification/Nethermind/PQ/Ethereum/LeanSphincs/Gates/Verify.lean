import ExtractedImports
import Nethermind.PQ.Ethereum.LeanSphincs.Wots
import Nethermind.PQ.Ethereum.LeanSphincs.Fors
import Nethermind.PQ.Ethereum.LeanSphincs.Digest
import Nethermind.PQ.Ethereum.LeanSphincs.Positions
import Nethermind.PQ.Ethereum.LeanSphincs.Refinement
open CIL.Safety
open CIL (W32 W64)
namespace LeanSphincsProof.Verify

bind_method verify verifyBody :=
  "System.Boolean Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN20Core::Verify(System.ReadOnlySpan`1<System.Byte>,System.ReadOnlySpan`1<System.Byte>,System.ReadOnlySpan`1<System.Byte>)"
bind_callee writeDigestInput writeDigestInputBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN20Core::WriteDigestInput(System.Span`1<System.Byte>,System.ReadOnlySpan`1<System.Byte>,System.ReadOnlySpan`1<System.Byte>,System.ReadOnlySpan`1<System.Byte>,System.ReadOnlySpan`1<System.Byte>)"
  from verifyBody
bind_callee context contextBody := call 0 from writeDigestInputBody [0]
bind_callee splitDigest splitDigestBody :=
  "System.UInt32 Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN20Core::SplitDigest(System.ReadOnlySpan`1<System.Byte>,System.Span`1<System.Int32>)"
  from verifyBody
bind_callee treeMethod treeBody :=
  "System.UInt64 Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN20Core::PositionTree(System.UInt32,System.Int32)"
  from verifyBody [0]
bind_callee leafMethod leafBody :=
  "System.UInt32 Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN20Core::PositionLeaf(System.UInt32,System.Int32)"
  from verifyBody [0]
bind_callee heightMethod heightBody :=
  "System.Int32 Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN20Core::Height(System.Int32)"
  from verifyBody
bind_callee layerOffsetMethod layerOffsetBody :=
  "System.Int32 Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN20Core::LayerOffset(System.Int32)"
  from verifyBody
bind_callee fors forsBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN20Core::ForsPublicKey(System.Span`1<System.Byte>,System.UInt64,System.UInt32,System.ReadOnlySpan`1<System.Int32>,System.ReadOnlySpan`1<System.Byte>,System.Span`1<System.Byte>)"
  from verifyBody
bind_callee wots wotsBody :=
  "System.Boolean Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN20Core::WotsPublicKey(System.Span`1<System.Byte>,System.Int32,System.UInt64,System.UInt32,System.ReadOnlySpan`1<System.Byte>,System.ReadOnlySpan`1<System.Byte>,System.Span`1<System.Byte>)"
  from verifyBody
bind_callee climb climbBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN20Core::Climb(System.Span`1<System.Byte>,System.Int32,System.UInt64,System.Int32,System.UInt32,System.UInt32,System.ReadOnlySpan`1<System.Byte>,System.Int32,System.Span`1<System.Byte>)"
  from verifyBody
bind_callee th thBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN20Core::Th(System.ReadOnlySpan`1<System.Byte>,System.Int32,System.Span`1<System.Byte>)"
  from forsBody [0]
bind_callee writeAddress writeAddressBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN20Core::WriteAddress(System.Span`1<System.Byte>,System.Int32,System.UInt64,System.Int32,System.UInt32,System.UInt32,System.UInt32)"
  from forsBody [0]
bind_callee digitsMethod digitsBody :=
  "System.Int32 Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN20Core::Digits(System.ReadOnlySpan`1<System.Byte>,System.Span`1<System.Int32>)"
  from wotsBody
bind_callee writeBigEndian writeBigEndianBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN20Core::WriteBigEndian(System.Span`1<System.Byte>,System.UInt64,System.Int32)"
  from writeAddressBody [0]

bind_entry verifyEntry (memory : Memory) (publicKey message signature : SpanView) (formed : memory.WellFormed)
    (pValid : publicKey.validate memory = .ok ()) (pWidth : publicKey.width = 1)
    (pReadOnly : publicKey.writable = false) (mValid : message.validate memory = .ok ())
    (mWidth : message.width = 1) (mReadOnly : message.writable = false)
    (sValid : signature.validate memory = .ok ()) (sWidth : signature.width = 1)
    (sReadOnly : signature.writable = false) :=
  verifyBody with [.bufferSpan publicKey, .bufferSpan message, .bufferSpan signature]
  from memory allocating formed simplifying [pValid, pWidth, pReadOnly, mValid, mWidth, mReadOnly, sValid, sWidth,
    sReadOnly]
bind_loop layerLoop := verifyBody

prove_write_big_endian writeBigEndian_holds writeBigEndian writeBigEndianBody
prove_write_address writeAddress_holds writeAddress writeAddressBody writeBigEndian_holds Extracted.method7
prove_th th_holds th thBody Extracted.method6
prove_climb climb_holds climb climbBody th writeAddress th_holds writeAddress_holds
prove_fors fors_holds fors forsBody th writeAddress climb th_holds writeAddress_holds climb_holds
prove_digits digits_holds digitsMethod digitsBody
prove_wots wots_holds wots wotsBody th writeAddress digitsMethod th_holds writeAddress_holds digits_holds 15
prove_split_digest splitDigest_holds splitDigest splitDigestBody
prove_write_digest_input writeDigestInput_holds writeDigestInput writeDigestInputBody Extracted.method13 context_holds
  context Extracted.method14StaticFields
prove_positions height_holds layerOffset_holds positionTree_holds positionLeaf_holds heightMethod layerOffsetMethod
  treeMethod leafMethod

/-- The arguments of a `Verify` call and the bytes its spans hold. -/
structure VerifyCall where
  publicKey : SpanView
  publicKeyAt : Reference
  pk : List (BitVec 8)
  message : SpanView
  messageAt : Reference
  m : List (BitVec 8)
  signature : SpanView
  signatureAt : Reference
  sig : List (BitVec 8)

/-- `Verify(publicKey, message, signature)`: for three read-only byte spans, returns `verifyBytes` of their bytes and
    writes no caller memory, given the static data `get_Context` reads.

    A span of the wrong length, such as `ReadOnlySpan<byte>.Empty` with its null reference, is rejected before any of
    its bytes are read, so only spans of `pkLen`, `msgLen` and `sigLen` bytes need readable addresses and the stack quota. -/
def verifyContract (descriptors : List CIL.StaticDescriptor) : MethodContract VerifyCall Bool where
  args c := [.bufferSpan c.publicKey, .bufferSpan c.message, .bufferSpan c.signature]
  results ok := [.scalar (.i32 (if ok then 1#32 else 0#32))]
  pre c memory := memory.WellFormed ∧ StaticWorldValid descriptors memory ∧
    c.publicKey.validate memory = .ok () ∧ c.publicKey.width = 1 ∧ c.publicKey.writable = false ∧
    c.message.validate memory = .ok () ∧ c.message.width = 1 ∧ c.message.writable = false ∧
    c.signature.validate memory = .ok () ∧ c.signature.width = 1 ∧ c.signature.writable = false ∧
    c.pk.length = c.publicKey.length ∧ c.m.length = c.message.length ∧ c.sig.length = c.signature.length ∧
    (c.publicKey.length = pkLen → c.message.length = msgLen → c.signature.length = sigLen →
      c.publicKey.reference = .address c.publicKeyAt ∧ read memory c.publicKeyAt c.publicKey.length 1 = .ok c.pk ∧
      c.message.reference = .address c.messageAt ∧ read memory c.messageAt c.message.length 1 = .ok c.m ∧
      c.signature.reference = .address c.signatureAt ∧ read memory c.signatureAt c.signature.length 1 = .ok c.sig ∧
      stackReservation 120 + stackReservation 32 + stackReservation 68 + stackReservation verifyBufLen +
        stackReservation 20 ≤ memory.stackLimit ∧
      stackReservation 32 + stackReservation 160 + stackReservation 800 ≤ memory.stackLimit ∧
      stackReservation 340 ≤ memory.stackLimit ∧ memory.stackLimit ≤ maxDynamicStack)
  footprint _ := []
  post c _ _ ok := ok = verifyBytes c.pk c.m c.sig

/-- The frame of `Verify` before its key buffers: the public key prefix, the digest input, hash and indices buffers, the
    numeric homes and the three span arguments. -/
def verifyPrefixFrame (memory : Memory) (publicKey message signature p : SpanView)
    (digestAt hashAt indicesAt home4 home7 home8 home9 home10 : Reference) : Frame :=
  { activation := memory.nextIdentity,
    locals := [.span 1 false (some p), .span 1 true (some ⟨.address digestAt, 120, 1, true⟩),
      .span 1 true (some ⟨.address hashAt, 32, 1, true⟩), .span 4 true (some ⟨.address indicesAt, 17, 4, true⟩),
      .bytes .word32 home4, .span 1 true (some ⟨.null, 0, 1, true⟩), .span 1 true (some ⟨.null, 0, 1, true⟩),
      .bytes .word64 home7, .bytes .word32 home8, .bytes .word32 home9, .bytes .word32 home10,
      .span 1 false (some ⟨.null, 0, 1, false⟩), .span 1 false (some publicKey), .span 1 false (some message),
      .span 1 false (some signature)],
    owned := [indicesAt.allocation, hashAt.allocation, digestAt.allocation, home4.allocation, home7.allocation,
      home8.allocation, home9.allocation, home10.allocation],
    stackBytes := 0 + stackReservation 120 + stackReservation 32 + stackReservation 68 }

/-- The frame of `Verify` from its key buffers on, with the layer's part of the signature. -/
def verifyFrame (memory : Memory) (publicKey message signature p : SpanView)
    (digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8 home9 home10 : Reference) (part : SpanView) : Frame :=
  { activation := memory.nextIdentity,
    locals := [.span 1 false (some p), .span 1 true (some ⟨.address digestAt, 120, 1, true⟩),
      .span 1 true (some ⟨.address hashAt, 32, 1, true⟩), .span 4 true (some ⟨.address indicesAt, 17, 4, true⟩),
      .bytes .word32 home4, .span 1 true (some ⟨.address bufferAt, verifyBufLen, 1, true⟩),
      .span 1 true (some ⟨.address nodeAt, 20, 1, true⟩), .bytes .word64 home7, .bytes .word32 home8,
      .bytes .word32 home9, .bytes .word32 home10, .span 1 false (some part), .span 1 false (some publicKey),
      .span 1 false (some message), .span 1 false (some signature)],
    owned := [nodeAt.allocation, bufferAt.allocation, indicesAt.allocation, hashAt.allocation, digestAt.allocation,
      home4.allocation, home7.allocation, home8.allocation, home9.allocation, home10.allocation],
    stackBytes := 0 + stackReservation 120 + stackReservation 32 + stackReservation 68 + stackReservation verifyBufLen +
      stackReservation 20 }

/-- A state at `Verify`'s layer test: the tree, the leaf, the layer, the height and the layer's part. -/
abbrev VerifyState (memory : Memory) (publicKey message signature p : SpanView)
    (digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8 home9 home10 : Reference) (index : W32) :=
  FrameState [] memory
    [.span 1 false, .span 1 true, .span 1 true, .span 4 true, .word32, .span 1 true, .span 1 true, .word64, .word32,
      .word32, .word32, .span 1 false, .span 1 false, .span 1 false, .span 1 false]
    (W64 × W32 × W32 × W32 × SpanView)
    (fun s => (verifyFrame memory publicKey message signature p digestAt hashAt indicesAt bufferAt nodeAt home4 home7
      home8 home9 home10 s.2.2.2.2).locals)
    fun s => [none, none, none, none, some (.i32 index), none, none, some (.i64 s.1), some (.i32 s.2.1),
      some (.i32 s.2.2.1), some (.i32 s.2.2.2.1), none, none, none, none]

bind_call verifyWriteDigestSite := writeDigestInput from verifyBody
bind_call verifyKeccakSite := 15 from verifyBody
bind_call verifySplitSite := splitDigest from verifyBody
bind_call verifyTreeSite := treeMethod from verifyBody [0]
bind_call verifyLeafSite := leafMethod from verifyBody [0]
bind_call verifyLayerTreeSite := treeMethod from verifyBody [1]
bind_call verifyLayerLeafSite := leafMethod from verifyBody [1]
bind_call verifyHeightSite := heightMethod from verifyBody
bind_call verifyOffsetSite := layerOffsetMethod from verifyBody
bind_call verifyForsSite := fors from verifyBody
bind_call verifyWotsSite := wots from verifyBody
bind_call verifyClimbSite := climb from verifyBody
bind_cutpoint layerHeader (memory : Memory) (publicKey message signature p : SpanView)
    (digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8 home9 home10 : Reference) (index : W32)
    (state : VerifyState memory publicKey message signature p digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8
      home9 home10 index) :=
  verifyBody at layerLoop.latch matching (· matches .blt _)
  with verifyFrame memory publicKey message signature p digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8 home9
      home10 state.values.2.2.2.2,
    [.scalar (.i32 3), .scalar (.i32 state.values.2.2.1)], state.memory

private theorem word_eq_iff (n k : Nat) (bound : n < 2 ^ 31) (small : k < 2 ^ 31) :
    BitVec.ofNat 32 n = BitVec.ofNat 32 k ↔ n = k := by
  constructor
  · intro same
    have := congrArg BitVec.toNat same
    simp only [BitVec.toNat_ofNat] at this
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  · intro same; rw [same]

/-- What holds at `Verify`'s layer test: at most three layers done, the node they reach from the FORS key in `node`,
    `P` at the start of the buffer, and both buffers writable. -/
def layerInvariant (rest : CIL.Program) (memory : Memory) (publicKey message signature p : SpanView)
    (digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8 home9 home10 : Reference) (pk sig hash : List (BitVec 8))
    (s : VerifyState memory publicKey message signature p digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8
      home9 home10 (leafIndex hash)) : Prop :=
  s.values.2.2.1.toNat ≤ 3 ∧ s.memory.stackLimit = memory.stackLimit ∧
  StaticWorldValid (hashDescriptors (Extracted.program ++ rest)) s.memory ∧
    (∃ v, verifyLayers (pk.take 20) (leafIndex hash) sig s.values.2.2.1.toNat
        (forsKey (pk.take 20) (positionTree (leafIndex hash) 0#32) (positionLeaf (leafIndex hash) 0#32)
          (forsIndices hash 17) ((sig.drop 20).take forsOpeningLen)) = some v ∧ read s.memory nodeAt 20 1 = .ok v) ∧
    read s.memory bufferAt 20 1 = .ok (pk.take 20) ∧ access s.memory bufferAt verifyBufLen 1 true = .ok () ∧
    access s.memory nodeAt 20 1 true = .ok ()

set_option maxHeartbeats 40000000 in
theorem verify_layer_step (rest : CIL.Program) (found : (Extracted.program ++ rest)[verify]? = some verifyBody)
    (treeHolds : positionTreeContract.Holds (Extracted.program ++ rest) treeMethod)
    (leafHolds : positionLeafContract.Holds (Extracted.program ++ rest) leafMethod)
    (heightHolds : heightContract.Holds (Extracted.program ++ rest) heightMethod)
    (offsetHolds : layerOffsetContract.Holds (Extracted.program ++ rest) layerOffsetMethod)
    (wotsHolds : (withHashStatics (Extracted.program ++ rest) wotsContract).Holds (Extracted.program ++ rest) wots)
    (climbHolds : (withHashStatics (Extracted.program ++ rest) climbContract).Holds (Extracted.program ++ rest) climb)
    (memory : Memory) (publicKey message signature p : SpanView)
    (digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8 home9 home10 : Reference)
    (publicKeyAt messageAt signatureAt : Reference) (pk mBytes sig hash : List (BitVec 8))
    (formed : memory.WellFormed)
    (pValid : publicKey.validate memory = .ok ()) (pWidth : publicKey.width = 1) (pReadOnly : publicKey.writable = false)
    (pAddress : publicKey.reference = .address publicKeyAt) (pRead : read memory publicKeyAt publicKey.length 1 = .ok pk)
    (sValid : signature.validate memory = .ok ()) (sWidth : signature.width = 1)
    (sReadOnly : signature.writable = false) (sAddress : signature.reference = .address signatureAt)
    (sRead : read memory signatureAt signature.length 1 = .ok sig)
    (pkLength : pk.length = publicKey.length) (mLength : mBytes.length = message.length)
    (sigLength : sig.length = signature.length) (pk40 : publicKey.length = pkLen) (m40 : message.length = msgLen)
    (s6772 : signature.length = sigLen)
    (wotsStack : stackReservation 32 + stackReservation 160 + stackReservation 800 ≤ memory.stackLimit)
    (stackMax : memory.stackLimit ≤ maxDynamicStack)
    (hashDef : keccakBytes (digestInputBytes (sig.take 20) (pk.take 20) (pk.drop 20) mBytes) = hash)
    (nodeYoung : memory.nextIdentity ≤ nodeAt.allocation) (bufferYoung : memory.nextIdentity ≤ bufferAt.allocation)
    (indicesYoung : memory.nextIdentity ≤ indicesAt.allocation) (hashYoung : memory.nextIdentity ≤ hashAt.allocation)
    (digestNew : memory.nextIdentity ≤ digestAt.allocation)
    (homesYoung : ∀ home ∈ [home4.allocation, home7.allocation, home8.allocation, home9.allocation, home10.allocation],
      memory.nextIdentity ≤ home)
    (nodeAfter : bufferAt.allocation < nodeAt.allocation)
    (bufferNe : ∀ home ∈ [home4, home7, home8, home9, home10], bufferAt.allocation ≠ home.allocation)
    (nodeNe : ∀ home ∈ [home4, home7, home8, home9, home10], nodeAt.allocation ≠ home.allocation)
    (sOldN : signatureAt.allocation < nodeAt.allocation) (sOldB : signatureAt.allocation < bufferAt.allocation)
    (current : VerifyState memory publicKey message signature p digestAt hashAt indicesAt bufferAt nodeAt home4 home7
      home8 home9 home10 (leafIndex hash))
    (inv : layerInvariant rest memory publicKey message signature p digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8
      home9 home10 pk sig hash current)
    (recurse : ∀ next, layerInvariant rest memory publicKey message signature p digestAt hashAt indicesAt bufferAt nodeAt home4
        home7 home8 home9 home10 pk sig hash next → 3 - next.values.2.2.1.toNat < 3 - current.values.2.2.1.toNat →
      LoopTerminates (Extracted.program ++ rest) verify [.bufferSpan publicKey, .bufferSpan message, .bufferSpan signature]
        (fun final values => Confined [] memory final ∧ (verifyContract digestContextDescriptors).Returns
          ⟨publicKey, publicKeyAt, pk, message, messageAt, mBytes, signature, signatureAt, sig⟩ memory final values)
        (layerHeader memory publicKey message signature p digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8 home9
          home10 (leafIndex hash) next)) :
    LoopTerminates (Extracted.program ++ rest) verify [.bufferSpan publicKey, .bufferSpan message, .bufferSpan signature]
      (fun final values => Confined [] memory final ∧ (verifyContract digestContextDescriptors).Returns
        ⟨publicKey, publicKeyAt, pk, message, messageAt, mBytes, signature, signatureAt, sig⟩ memory final values)
      (layerHeader memory publicKey message signature p digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8 home9
        home10 (leafIndex hash) current) := by
  obtain ⟨⟨tree, leaf, layer, h, part⟩, sm, frame⟩ := current
  obtain ⟨bounded, limit, worldM, ⟨v, reached, nodeRead⟩, prefixS, bufferAccS, nodeAccS⟩ := inv
  have small3 : (3 : W32).toNat < 2 ^ 31 := by decide
  dsimp only [layerInvariant] at bounded limit worldM reached nodeRead prefixS bufferAccS nodeAccS recurse ⊢
  by_cases go : layer.toNat < 3
  · have cases3 : layer = 0 ∨ layer = 1 ∨ layer = 2 := by
      rcases (by omega : layer.toNat = 0 ∨ layer.toNat = 1 ∨ layer.toNat = 2) with e | e | e
      · exact Or.inl (BitVec.eq_of_toNat_eq e)
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq e))
      · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq e))
    have heightNat : (height layer).toNat ≤ 20 := by rcases cases3 with rfl | rfl | rfl <;> decide
    have heightPos : 0 < (height layer).toNat := by rcases cases3 with rfl | rfl | rfl <;> decide
    have offsetNat : (layerOffset layer).toNat + (804 + height layer * 20 : W32).toNat ≤ 6772 := by
      rcases cases3 with rfl | rfl | rfl <;> decide
    have lengthNat : (804 + height layer * 20 : W32).toNat = 804 + 20 * (height layer).toNat := by
      rcases cases3 with rfl | rfl | rfl <;> decide
    have ofNatLayer : BitVec.ofNat 32 layer.toNat = layer := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have load4 := frame.load 4
    have load9 := frame.load 9
    cil_loop_advance [verifyFrame, int_lt (index := layer) small3 (by simpa using go), load4, load9]
    refine CIL.Safety.loop_terminates_call treeHolds ((leafIndex hash, layer) : W32 × W32)
      (by cil_lookup [verifyFrame]) verifyLayerTreeSite.call (by cil_checked_step_normalized [CIL.truth]) (by rfl) ?_ ?_
    · exact frame.wellFormed
    intro m1 out1 call1
    obtain ⟨_, invoked1⟩ := call1.invoked
    have confined1 := call1.framed
    have post1 := call1.post
    clear call1
    dsimp only [positionTreeContract] at post1 confined1 ⊢
    subst post1
    have formed1 := invoke_preserves_wellFormed _ _ _ _ _ _ _ frame.wellFormed invoked1
    have frame1 := frame.after_confined confined1 formed1 (by simp) (by simp)
    obtain ⟨m1s, storing7, frame1s, -⟩ := frame1.store 7 (.i64 (positionTree (leafIndex hash) layer)) rfl
    cil_loop_advance [storing7, frame1s.load 4, frame1s.load 9]
    refine CIL.Safety.loop_terminates_call leafHolds ((leafIndex hash, layer) : W32 × W32)
      (by cil_lookup [verifyFrame]) verifyLayerLeafSite.call (by cil_checked_step_normalized [CIL.truth]) (by rfl) ?_ ?_
    · exact frame1s.wellFormed
    intro m2 out2 call2
    obtain ⟨_, invoked2⟩ := call2.invoked
    have confined2 := call2.framed
    have post2 := call2.post
    clear call2
    dsimp only [positionLeafContract] at post2 confined2 ⊢
    subst post2
    have formed2 := invoke_preserves_wellFormed _ _ _ _ _ _ _ frame1s.wellFormed invoked2
    have frame2 := frame1s.after_confined confined2 formed2 (by simp) (by simp)
    obtain ⟨m2s, storing8, frame2s, -⟩ := frame2.store 8 (.i32 (positionLeaf (leafIndex hash) layer)) rfl
    cil_loop_advance [storing8, frame2s.load 9]
    refine CIL.Safety.loop_terminates_call heightHolds layer
      (by cil_lookup [verifyFrame]) verifyHeightSite.call (by cil_checked_step_normalized [CIL.truth]) (by rfl) ?_ ?_
    · exact frame2s.wellFormed
    intro m3 out3 call3
    obtain ⟨_, invoked3⟩ := call3.invoked
    have confined3 := call3.framed
    have post3 := call3.post
    clear call3
    dsimp only [heightContract] at post3 confined3 ⊢
    subst post3
    have formed3 := invoke_preserves_wellFormed _ _ _ _ _ _ _ frame2s.wellFormed invoked3
    have frame3 := frame2s.after_confined confined3 formed3 (by simp) (by simp)
    obtain ⟨m3s, storing10, frame3s, -⟩ := frame3.store 10 (.i32 (height layer)) rfl
    cil_loop_advance [storing10, frame3s.load 9]
    refine CIL.Safety.loop_terminates_call offsetHolds layer
      (by cil_lookup [verifyFrame]) verifyOffsetSite.call (by cil_checked_step_normalized [CIL.truth]) (by rfl) ?_ ?_
    · exact frame3s.wellFormed
    intro m4 out4 call4
    obtain ⟨_, invoked4⟩ := call4.invoked
    have confined4 := call4.framed
    have post4 := call4.post
    clear call4
    dsimp only [layerOffsetContract] at post4 confined4 ⊢
    subst post4
    have formed4 := invoke_preserves_wellFormed _ _ _ _ _ _ _ frame3s.wellFormed invoked4
    have frame4 := frame3s.after_confined confined4 formed4 (by simp) (by simp)
    -- facts carried across the four scalar calls and three stores
    have carryRead : ∀ {r : Reference} {n : Nat} {bytes : List (BitVec 8)},
        (∀ home ∈ [home4, home7, home8, home9, home10], r.allocation ≠ home.allocation) →
        read sm r n 1 = .ok bytes → read m4 r n 1 = .ok bytes := by
      intro r n bytes apart r0
      have r1 := storeLocal_bytes_read storing7 (apart home7 (by simp))
        (confined1.read_apart frame.wellFormed r0 (fun _ member => by simp at member))
      have r2 := storeLocal_bytes_read storing8 (apart home8 (by simp))
        (confined2.read_apart frame1s.wellFormed r1 (fun _ member => by simp at member))
      have r3 := storeLocal_bytes_read storing10 (apart home10 (by simp))
        (confined3.read_apart frame2s.wellFormed r2 (fun _ member => by simp at member))
      exact confined4.read_apart frame3s.wellFormed r3 (fun _ member => by simp at member)
    have carryAccess : ∀ {r : Reference} {n : Nat}, access sm r n 1 true = .ok () → access m4 r n 1 true = .ok () := by
      intro r n a0
      have a1 := storeLocal_bytes_access storing7
        ((confined1.access_write r (frame.wellFormed.access_bound a0) n 1).trans a0)
      have a2 := storeLocal_bytes_access storing8
        ((confined2.access_write r (frame1s.wellFormed.access_bound a1) n 1).trans a1)
      have a3 := storeLocal_bytes_access storing10
        ((confined3.access_write r (frame2s.wellFormed.access_bound a2) n 1).trans a2)
      exact (confined4.access_write r (frame3s.wellFormed.access_bound a3) n 1).trans a3
    have world1 := hash_world_invoke frame.wellFormed worldM invoked1
    have world2 := hash_world_invoke frame1s.wellFormed
      (storeLocal_preserves_static_world _ _ _ _ _ _ world1 storing7) invoked2
    have world3 := hash_world_invoke frame2s.wellFormed
      (storeLocal_preserves_static_world _ _ _ _ _ _ world2 storing8) invoked3
    have world4 := hash_world_invoke frame3s.wellFormed
      (storeLocal_preserves_static_world _ _ _ _ _ _ world3 storing10) invoked4
    have limit4 : m4.stackLimit = memory.stackLimit := by
      rw [invoke_preserves_stackLimit _ _ _ _ _ _ _ invoked4, storeLocal_stackLimit storing10,
        invoke_preserves_stackLimit _ _ _ _ _ _ _ invoked3, storeLocal_stackLimit storing8,
        invoke_preserves_stackLimit _ _ _ _ _ _ _ invoked2, storeLocal_stackLimit storing7,
        invoke_preserves_stackLimit _ _ _ _ _ _ _ invoked1, limit]
    have node4 := carryRead nodeNe nodeRead
    have prefix4 := carryRead bufferNe prefixS
    have bufferAcc4 := carryAccess bufferAccS
    have nodeAcc4 := carryAccess nodeAccS
    obtain ⟨part', partCut, partLength, partWidth, partWritable⟩ :=
      SpanView.slice_succeeds signature memory (layerOffset layer).toNat (804 + height layer * 20 : W32).toNat sValid
        (by rw [s6772]; omega)
    have partCut4 := frame4.caller_slice formed partCut
    have partValid := frame4.caller_valid formed (SpanView.slice_valid _ _ _ _ _ partCut)
    have partStore := storeLocal_span m4 (some part) part' 1 false partValid (by rw [partWidth, sWidth])
      (by rw [partWritable, sReadOnly])
    have partAt : part'.reference = .address { signatureAt with offset := signatureAt.offset + (layerOffset layer).toNat } := by
      rw [SpanView.slice_reference _ _ _ _ _ signatureAt sAddress partCut]; simp [sWidth]
    have frame4p := frame4.set_local 11 (.span 1 false (some part'))
    have bufferValid4 : SpanView.validate ⟨.address bufferAt, 842, 1, true⟩ m4 = .ok () :=
      SpanView.validate_of_access frame4.wellFormed (by simpa using bufferAcc4) (by decide) (by decide)
    have nodeValid4 : SpanView.validate ⟨.address nodeAt, 20, 1, true⟩ m4 = .ok () :=
      SpanView.validate_of_access frame4.wellFormed (by simpa using nodeAcc4) (by decide) (by decide)
    have nodeROValid4 : SpanView.validate ⟨.address nodeAt, 20, 1, false⟩ m4 = .ok () :=
      SpanView.validate_of_access frame4.wellFormed (by simpa using nodeAcc4) (by decide) (by decide)
    have readOnlyN : modelStep (some (.memory .spanReadOnly)) verifyBody 120
        (verifyFrame memory publicKey message signature p digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8
          home9 home10 part')
        [.bufferSpan ⟨.address nodeAt, 20, 1, true⟩, .scalar (.i32 (positionLeaf (leafIndex hash) layer)),
          .scalar (.i64 (positionTree (leafIndex hash) layer)), .scalar (.i32 layer),
          .bufferSpan ⟨.address bufferAt, 842, 1, true⟩] m4 =
        .ok (.next 121 [.bufferSpan ⟨.address nodeAt, 20, 1, false⟩,
          .scalar (.i32 (positionLeaf (leafIndex hash) layer)), .scalar (.i64 (positionTree (leafIndex hash) layer)),
          .scalar (.i32 layer), .bufferSpan ⟨.address bufferAt, 842, 1, true⟩]
          (verifyFrame memory publicKey message signature p digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8
            home9 home10 part') m4) := by
      rw [modelStep_memory]
      simp [unspecifiedOperands, viewOperandCount, viewOperands, spanView, CIL.MemoryOp.argumentCount,
        Value.hasUnspecified, staticInstruction, memoryInstruction, otherMemoryInstruction, nodeValid4, checkedAt,
        Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure, SpanView.asReadOnly]
    simp only [verifyFrame] at readOnlyN
    obtain ⟨wotsSig, wotsCut, wotsLength, wotsWidth, wotsWritable⟩ :=
      SpanView.slice_succeeds part' memory 0 804 (SpanView.slice_valid _ _ _ _ _ partCut) (by rw [partLength, lengthNat]; omega)
    have wotsCut4 := frame4p.caller_slice formed wotsCut
    have wotsValid4 := frame4p.caller_valid formed (SpanView.slice_valid _ _ _ _ _ wotsCut)
    cil_loop_advance [verifyFrame, sValid, frame4.caller_valid formed sValid, sWidth, sReadOnly, partCut4, partStore,
      frame4.load 10, frame4.load 9, frame4.load 7, frame4.load 8, bufferValid4, nodeValid4, readOnlyN, wotsCut4,
      frame4p.caller_valid formed (SpanView.slice_valid _ _ _ _ _ partCut), partWidth, partWritable, nodeROValid4,
      show (layerOffset layer).toNat ≤ signature.length by rw [s6772]; omega,
      show (804 + height layer * 20 : W32).toNat ≤ signature.length - (layerOffset layer).toNat by rw [s6772]; omega,
      show 804 ≤ part'.length by rw [partLength, lengthNat]; omega, show 0 ≤ part'.length by omega,
      show 804 ≤ part'.length - 0 by rw [partLength, lengthNat]; omega]
    have wotsAt : wotsSig.reference = .address { signatureAt with offset := signatureAt.offset + (layerOffset layer).toNat } := by
      rw [SpanView.slice_reference _ _ _ _ _ _ partAt wotsCut]; simp [partWidth, sWidth]
    have partBytes : read m4 { signatureAt with offset := signatureAt.offset + (layerOffset layer).toNat }
        (804 + 20 * (height layer).toNat) 1 =
        .ok ((sig.drop (layerOffset layer).toNat).take (804 + 20 * (height layer).toNat)) := by
      have r0 := read_slice_bytes formed sRead (layerOffset layer).toNat (804 + 20 * (height layer).toNat) (by omega)
        (by rw [s6772, ← lengthNat]; omega)
      exact frame4.confined.read_apart formed r0 (fun _ member => by simp at member)
    have wotsBytes : read m4 { signatureAt with offset := signatureAt.offset + (layerOffset layer).toNat } 804 1 =
        .ok (((sig.drop (layerOffset layer).toNat).take (804 + 20 * (height layer).toNat)).take 804) := by
      simpa using read_slice_bytes frame4.wellFormed partBytes 0 804 (by decide) (by simp <;> omega)
    have nodeLen : v.length = 20 := read_length nodeRead
    refine CIL.Safety.loop_terminates_call wotsHolds
      (⟨⟨.address bufferAt, 842, 1, true⟩, bufferAt, layer, positionTree (leafIndex hash) layer,
        positionLeaf (leafIndex hash) layer, ⟨.address nodeAt, 20, 1, false⟩, nodeAt, wotsSig,
        { signatureAt with offset := signatureAt.offset + (layerOffset layer).toNat }, ⟨.address nodeAt, 20, 1, true⟩,
        nodeAt, pk.take 20, v, ((sig.drop (layerOffset layer).toNat).take (804 + 20 * (height layer).toNat)).take 804⟩ :
          WotsCall)
      (by cil_lookup [verifyFrame]) verifyWotsSite.call
      (by cil_checked_step_normalized [CIL.truth, bufferValid4, nodeROValid4, wotsValid4, nodeValid4, wotsWidth,
        wotsWritable, partWidth, partWritable, sWidth, sReadOnly])
      (by rfl) ?_ ?_
    · refine ⟨world4, frame4p.wellFormed, bufferValid4, rfl, rfl, rfl, Nat.le_of_ble_eq_true rfl, prefix4,
        by simpa [Reference.element] using access_slice frame4.wellFormed bufferAcc4 20 822 (by decide) (by decide),
        nodeROValid4, rfl, rfl, rfl, rfl, node4, wotsValid4, by rw [wotsWidth, partWidth, sWidth],
        by rw [wotsWritable, partWritable, sReadOnly], wotsAt, wotsLength, wotsBytes, nodeValid4, rfl, rfl, rfl, rfl,
        nodeAcc4, Or.inl (Nat.ne_of_gt nodeAfter), Or.inl (Nat.ne_of_gt nodeAfter), Or.inl (Nat.ne_of_lt sOldB),
        Or.inl (Nat.ne_of_lt sOldN), by rw [limit4]; exact wotsStack, by rw [limit4]; exact stackMax⟩
    intro m5 ok5 call5
    obtain ⟨_, invoked5⟩ := call5.invoked
    have confined5 := call5.framed
    have post5 := call5.post
    clear call5
    dsimp only [withHashStatics, wotsContract, WotsCall.digits] at post5 confined5 ⊢
    obtain ⟨okEq, keyRead⟩ := post5
    have formed5 := invoke_preserves_wellFormed _ _ _ _ _ _ _ frame4p.wellFormed invoked5
    have frame5 := frame4p.after_owned confined5 formed5 (fresh := [(bufferAt, 842), (nodeAt, 20)])
      (fun entry member => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
        rcases member with rfl | rfl
        · exact ⟨(bufferAt, 842), by simp, by simp [Within, Reference.element] <;> omega⟩
        · exact ⟨(nodeAt, 20), by simp, by simp [Within]⟩)
      (fun entry member => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
        rcases member with rfl | rfl
        · exact bufferYoung
        · exact nodeYoung)
      (fun index kind home slot entry member => by
        have homeIn : home ∈ [home4, home7, home8, home9, home10] := by
          rcases index with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | index <;>
            simp [List.set, verifyEntry.frame] at slot <;> (try obtain ⟨-, rfl⟩ := slot) <;> simp
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
        rcases member with rfl | rfl
        · simpa [Reference.element] using (bufferNe home homeIn).symm
        · exact (nodeNe home homeIn).symm)
    have partEq : (sig.drop (layerOffset layer).toNat).take (804 + 20 * (height layer).toNat) =
        (sig.drop (layerOffset (BitVec.ofNat 32 layer.toNat)).toNat).take
          (804 + 20 * (height (BitVec.ofNat 32 layer.toNat)).toNat) := by rw [ofNatLayer]
    have t4 : ∀ (xs : List (BitVec 8)), (xs.take 804).take 4 = xs.take 4 := fun xs => by
      simp [List.take_take]
    cases ok5
    · have accepted : ¬ (digitList (wotsHash (pk.take 20) layer (positionTree (leafIndex hash) layer)
        (positionLeaf (leafIndex hash) layer) v
        ((((sig.drop (layerOffset layer).toNat).take (804 + 20 * (height layer).toNat)).take 804).take 4)) 40).sum =
          375#32 := decide_eq_false_iff_not.mp okEq.symm
      have rejectedLayer : verifyLayer (pk.take 20) (leafIndex hash) (BitVec.ofNat 32 layer.toNat) sig v = none := by
        have accepted4 := accepted
        rw [t4] at accepted4
        rw [ofNatLayer]
        simp only [verifyLayer]
        rw [if_neg accepted4]
      have none3 := verifyLayers_add_none (pk.take 20) (leafIndex hash) sig
        (forsKey (pk.take 20) (positionTree (leafIndex hash) 0#32) (positionLeaf (leafIndex hash) 0#32)
          (forsIndices hash 17) ((sig.drop 20).take 3740)) (layer.toNat + 1)
        (verifyLayers_succ_none _ _ _ _ _ _ reached rejectedLayer) (3 - (layer.toNat + 1))
      rw [show layer.toNat + 1 + (3 - (layer.toNat + 1)) = 3 by omega] at none3
      have owned : ∀ id ∈ (verifyFrame memory publicKey message signature p digestAt hashAt indicesAt bufferAt nodeAt
          home4 home7 home8 home9 home10 part').owned, memory.nextIdentity ≤ id := by
        intro id member
        simp only [verifyFrame, List.mem_cons, List.mem_nil_iff, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact nodeYoung
        · exact bufferYoung
        · exact indicesYoung
        · exact hashYoung
        · exact digestNew
        all_goals exact homesYoung _ (by simp)
      have framed := frame5.confined.after_leaveFrame owned
      have rejected : false = verifyBytes pk mBytes sig := by
        rw [verifyBytes_of_lengths _ _ _ (by omega) (by omega) (by omega), hashDef, none3] <;> rfl
      cil_loop_finish
      all_goals first
        | exact ⟨framed, false, rfl, rejected⟩
        | exact framed
        | exact ⟨false, rfl, rejected⟩
    have accepted : (digitList (wotsHash (pk.take 20) layer (positionTree (leafIndex hash) layer)
        (positionLeaf (leafIndex hash) layer) v
        ((((sig.drop (layerOffset layer).toNat).take (804 + 20 * (height layer).toNat)).take 804).take 4)) 40).sum =
        375#32 := of_decide_eq_true okEq.symm
    have key5 := keyRead rfl
    clear keyRead okEq
    have world5 := hash_world_invoke frame4p.wellFormed world4 invoked5
    have limit5 : m5.stackLimit = memory.stackLimit := (invoke_preserves_stackLimit _ _ _ _ _ _ _ invoked5).trans limit4
    have bufferAcc5 : access m5 bufferAt 842 1 true = .ok () :=
      (confined5.access_write bufferAt (frame4.wellFormed.access_bound bufferAcc4) 842 1).trans bufferAcc4
    have nodeAcc5 : access m5 nodeAt 20 1 true = .ok () :=
      (confined5.access_write nodeAt (frame4.wellFormed.access_bound nodeAcc4) 20 1).trans nodeAcc4
    have prefix5 : read m5 bufferAt 20 1 = .ok (pk.take 20) :=
      confined5.read_apart frame4p.wellFormed prefix4 (fun entry member => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
        rcases member with rfl | rfl
        · exact Or.inr (Or.inl (by simp [Reference.element]))
        · exact Or.inl (Nat.ne_of_lt nodeAfter))
    have pathBytes : read m5 { signatureAt with offset := signatureAt.offset + (layerOffset layer).toNat + 804 }
        (20 * (height layer).toNat) 1 =
        .ok (((sig.drop (layerOffset layer).toNat).take (804 + 20 * (height layer).toNat)).drop 804) := by
      have r0 := read_slice_bytes frame4.wellFormed partBytes 804 (20 * (height layer).toNat) (by omega)
        (by simp <;> omega)
      have r1 := confined5.read_apart frame4p.wellFormed r0 (fun entry member => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
        rcases member with rfl | rfl
        · exact Or.inl (by simpa [Reference.element] using Nat.ne_of_lt sOldB)
        · exact Or.inl (Nat.ne_of_lt sOldN))
      have dropLen : (((sig.drop (layerOffset layer).toNat).take (804 + 20 * (height layer).toNat)).drop 804).length =
          20 * (height layer).toNat := by simp; omega
      simpa [List.take_of_length_le (Nat.le_of_eq dropLen)] using r1
    have bufferValid5 : SpanView.validate ⟨.address bufferAt, 842, 1, true⟩ m5 = .ok () :=
      SpanView.validate_of_access formed5 (by simpa using bufferAcc5) (by decide) (by decide)
    have nodeValid5 : SpanView.validate ⟨.address nodeAt, 20, 1, true⟩ m5 = .ok () :=
      SpanView.validate_of_access formed5 (by simpa using nodeAcc5) (by decide) (by decide)
    obtain ⟨path, pathCut, pathLength, pathWidth, pathWritable⟩ :=
      SpanView.slice_succeeds part' memory 804 (part'.length - 804) (SpanView.slice_valid _ _ _ _ _ partCut)
        (by rw [partLength, lengthNat]; omega)
    have pathAt : path.reference =
        .address { signatureAt with offset := signatureAt.offset + (layerOffset layer).toNat + 804 } := by
      rw [SpanView.slice_reference _ _ _ _ _ _ partAt pathCut]; simp [partWidth, sWidth]
    have pathValid5 := frame5.caller_valid formed (SpanView.slice_valid _ _ _ _ _ pathCut)
    cil_loop_advance [verifyFrame, frame5.load 9, frame5.load 7, frame5.load 8, frame5.load 10, bufferValid5,
      nodeValid5, frame5.caller_slice formed pathCut, frame5.caller_valid formed (SpanView.slice_valid _ _ _ _ _ partCut),
      partWidth, partWritable, show 804 ≤ part'.length by rw [partLength, lengthNat]; omega]
    refine CIL.Safety.loop_terminates_call climbHolds
      (⟨⟨.address bufferAt, 842, 1, true⟩, bufferAt, layer, positionTree (leafIndex hash) layer, 2#32, 0#32,
        positionLeaf (leafIndex hash) layer, path,
        { signatureAt with offset := signatureAt.offset + (layerOffset layer).toNat + 804 }, height layer,
        ⟨.address nodeAt, 20, 1, true⟩, nodeAt, pk.take 20,
        ((sig.drop (layerOffset layer).toNat).take (804 + 20 * (height layer).toNat)).drop 804,
        wotsKey (pk.take 20) layer (positionTree (leafIndex hash) layer) (positionLeaf (leafIndex hash) layer)
          (digitList (wotsHash (pk.take 20) layer (positionTree (leafIndex hash) layer)
            (positionLeaf (leafIndex hash) layer) v
            ((((sig.drop (layerOffset layer).toNat).take (804 + 20 * (height layer).toNat)).take 804).take 4)) 40)
          (((sig.drop (layerOffset layer).toNat).take (804 + 20 * (height layer).toNat)).take 804)⟩ : ClimbCall)
      (by cil_lookup [verifyFrame]) verifyClimbSite.call
      (by
        apply CIL.Safety.step_call_direct_of_checked _ _ _ _ _
          (raw := [_, _, _, _, _, _, _, _, _]) (rest := []) rfl rfl verifyClimbSite.link
        · repeat' first
            | exact callArguments_nil _ _
            | apply callArguments_cons
            | exact callArgument_i64 _ _ _
            | exact callArgument_i32 _ _ _
            | (apply callArgument_of_checked; apply checkedValue_span; assumption)
        · rfl)
      (by rfl) ?_ ?_
    · refine ⟨world5, formed5, bufferValid5, rfl, rfl, rfl, Nat.le_of_ble_eq_true rfl, prefix5,
        by simpa [Reference.element] using access_slice formed5 bufferAcc5 20 62 (by decide) (by decide),
        pathValid5, by rw [pathWidth, partWidth, sWidth], by rw [pathWritable, partWritable, sReadOnly], pathAt,
        by dsimp only; rw [pathLength, partLength, lengthNat]; omega, pathBytes, nodeValid5, rfl, rfl, rfl, rfl, key5, nodeAcc5,
        heightNat, Or.inl (Nat.ne_of_gt nodeAfter), Or.inl (Nat.ne_of_lt sOldB), Or.inl (Nat.ne_of_lt sOldN),
        by rw [limit5]; exact Nat.le_trans (by decide) wotsStack, by rw [limit5]; exact stackMax⟩
    intro m6 out6 call6
    obtain ⟨_, invoked6⟩ := call6.invoked
    have confined6 := call6.framed
    have climbed := call6.post
    clear call6
    dsimp only [withHashStatics, climbContract] at climbed confined6 ⊢
    have formed6 := invoke_preserves_wellFormed _ _ _ _ _ _ _ formed5 invoked6
    have frame6 := frame5.after_owned confined6 formed6 (fresh := [(bufferAt, 842), (nodeAt, 20)])
      (fun entry member => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
        rcases member with rfl | rfl
        · exact ⟨(bufferAt, 842), by simp, by simp [Within, Reference.element] <;> omega⟩
        · exact ⟨(nodeAt, 20), by simp, by simp [Within]⟩)
      (fun entry member => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
        rcases member with rfl | rfl
        · exact bufferYoung
        · exact nodeYoung)
      (fun index kind home slot entry member => by
        have homeIn : home ∈ [home4, home7, home8, home9, home10] := by
          rcases index with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | index <;>
            simp [List.set, verifyEntry.frame] at slot <;> (try obtain ⟨-, rfl⟩ := slot) <;> simp
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
        rcases member with rfl | rfl
        · simpa [Reference.element] using (bufferNe home homeIn).symm
        · exact (nodeNe home homeIn).symm)
    have layerStep : verifyLayer (pk.take 20) (leafIndex hash) (BitVec.ofNat 32 layer.toNat) sig v =
        some (climbNode (pk.take 20) layer (positionTree (leafIndex hash) layer) 2#32 0#32
          (positionLeaf (leafIndex hash) layer)
          (((sig.drop (layerOffset layer).toNat).take (804 + 20 * (height layer).toNat)).drop 804) (height layer).toNat
          (wotsKey (pk.take 20) layer (positionTree (leafIndex hash) layer) (positionLeaf (leafIndex hash) layer)
            (digitList (wotsHash (pk.take 20) layer (positionTree (leafIndex hash) layer)
              (positionLeaf (leafIndex hash) layer) v
              ((((sig.drop (layerOffset layer).toNat).take (804 + 20 * (height layer).toNat)).take 804).take 4)) 40)
            (((sig.drop (layerOffset layer).toNat).take (804 + 20 * (height layer).toNat)).take 804))) := by
      have accepted4 := accepted
      rw [t4] at accepted4
      rw [ofNatLayer]
      simp only [verifyLayer]
      rw [if_pos accepted4, t4]
    have next := verifyLayers_succ _ _ _ _ _ _ _ reached layerStep
    have cs : (layer + 1).toNat = layer.toNat + 1 := by bv_omega
    have bufferAcc6 : access m6 bufferAt 842 1 true = .ok () :=
      (confined6.access_write bufferAt (formed5.access_bound bufferAcc5) 842 1).trans bufferAcc5
    have nodeAcc6 : access m6 nodeAt 20 1 true = .ok () :=
      (confined6.access_write nodeAt (formed5.access_bound nodeAcc5) 20 1).trans nodeAcc5
    have prefix6 : read m6 bufferAt 20 1 = .ok (pk.take 20) :=
      confined6.read_apart formed5 prefix5 (fun entry member => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
        rcases member with rfl | rfl
        · exact Or.inr (Or.inl (by simp [Reference.element]))
        · exact Or.inl (Nat.ne_of_lt nodeAfter))
    have world6 := hash_world_invoke formed5 world5 invoked6
    have limit6 : m6.stackLimit = memory.stackLimit := (invoke_preserves_stackLimit _ _ _ _ _ _ _ invoked6).trans limit5
    have load9 := frame6.load 9
    obtain ⟨m7, storing9, frame7, -⟩ := frame6.store 9 (.i32 (layer + 1)) rfl
    have load9' := frame7.load 9
    clear frame6
    cil_loop_recurse recurse (positionTree (leafIndex hash) layer, positionLeaf (leafIndex hash) layer, layer + 1,
      height layer, part') [verifyFrame, load9, storing9, load9']
    case invariant =>
      dsimp only [layerInvariant]
      have st := ‹storeLocal m6 (.bytes CIL.LocalKind.word32 home9) _ = _›
      refine ⟨by rw [cs]; omega, (storeLocal_stackLimit st).trans limit6,
        storeLocal_preserves_static_world _ _ _ _ _ _ world6 st, ⟨_, by rw [cs]; exact next,
        storeLocal_bytes_read st (nodeNe home9 (by simp)) climbed⟩,
        storeLocal_bytes_read st (bufferNe home9 (by simp)) prefix6, storeLocal_bytes_access st bufferAcc6,
        storeLocal_bytes_access st nodeAcc6⟩
    case measure =>
      dsimp only
      rw [cs]
      omega
  · -- the layers are done: compare the node with the root
    have layer3 : layer = (3 : W32) := BitVec.eq_of_toNat_eq (by simp; omega)
    subst layer3
    have stays : ¬ (3 : W32).toInt < (3 : W32).toInt := Int.lt_irrefl _
    obtain ⟨root, rootCut, rootLen, rootW, rootWr⟩ := SpanView.slice_succeeds publicKey memory 20 (publicKey.length - 20) pValid (by omega)
    have rootLen20 : root.length = 20 := by rw [rootLen]; omega
    have rootAtS : root.reference = .address { publicKeyAt with offset := publicKeyAt.offset + 20 } := by
      rw [SpanView.slice_reference _ _ _ _ _ publicKeyAt pAddress rootCut]; simp [pWidth]
    have rootRead : read sm { publicKeyAt with offset := publicKeyAt.offset + 20 } 20 1 = .ok (pk.drop 20) := by
      have r0 := read_slice_bytes formed pRead 20 20 (by decide) (by omega)
      have e : (pk.drop 20).take 20 = pk.drop 20 := List.take_of_length_le (by simp; omega)
      rw [e] at r0
      exact frame.confined.read_apart formed r0 (fun _ member => by simp at member)
    have nodeValidS : SpanView.validate ⟨.address nodeAt, 20, 1, true⟩ sm = .ok () :=
      SpanView.validate_of_access frame.wellFormed (by simpa using nodeAccS) (by decide) (by decide)
    have nodeROValidS : SpanView.validate ⟨.address nodeAt, 20, 1, false⟩ sm = .ok () :=
      SpanView.validate_of_access frame.wellFormed (by simpa using nodeAccS) (by decide) (by decide)
    have readOnlyE : modelStep (some (.memory .spanReadOnly)) verifyBody 150
        (verifyFrame memory publicKey message signature p digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8
          home9 home10 part)
        [.bufferSpan ⟨.address nodeAt, 20, 1, true⟩] sm =
        .ok (.next 151 [.bufferSpan ⟨.address nodeAt, 20, 1, false⟩]
          (verifyFrame memory publicKey message signature p digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8
            home9 home10 part) sm) := by
      rw [modelStep_memory]
      simp [unspecifiedOperands, viewOperandCount, viewOperands, spanView, CIL.MemoryOp.argumentCount,
        Value.hasUnspecified, staticInstruction, memoryInstruction, otherMemoryInstruction, nodeValidS, checkedAt,
        Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure, SpanView.asReadOnly]
    simp only [verifyFrame] at readOnlyE
    have owned : ∀ id ∈ (verifyFrame memory publicKey message signature p digestAt hashAt indicesAt bufferAt nodeAt
        home4 home7 home8 home9 home10 part).owned, memory.nextIdentity ≤ id := by
      intro id member
      simp only [verifyFrame, List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact nodeYoung
      · exact bufferYoung
      · exact indicesYoung
      · exact hashYoung
      · exact digestNew
      all_goals exact homesYoung _ (by simp)
    have framed := frame.confined.after_leaveFrame owned
    have nodeLen : v.length = 20 := read_length nodeRead
    have rootValidS := frame.caller_valid formed (SpanView.slice_valid _ _ _ _ _ rootCut)
    have equalStep : modelStep (some (.memory (.spanEqual 1))) verifyBody 154
        (verifyFrame memory publicKey message signature p digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8
          home9 home10 part)
        [.bufferSpan root, .bufferSpan ⟨.address nodeAt, 20, 1, false⟩] sm =
        .ok (.next 155 [.scalar (.i32 (if v == pk.drop 20 then 1 else 0))]
          (verifyFrame memory publicKey message signature p digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8
            home9 home10 part) sm) := by
      rw [modelStep_memory]
      simp [unspecifiedOperands, viewOperandCount, viewOperands, spanView, CIL.MemoryOp.argumentCount,
        Value.hasUnspecified, staticInstruction, memoryInstruction, otherMemoryInstruction, spanEqualInstruction,
        rootValidS, nodeROValidS, rootW, pWidth, rootAtS, rootLen20, rootRead, nodeRead, checkedAt, Except.mapError,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
    simp only [verifyFrame] at equalStep
    have equal : (v == pk.drop 20) = verifyBytes pk mBytes sig := by
      rw [verifyBytes_of_lengths _ _ _ (by omega) (by omega) (by omega), hashDef,
        show verifyLayers _ _ _ 3 _ = some v from reached]
    cil_loop_finish [verifyFrame, stays, show ¬ ((3 : Int) < 3) by decide, readOnlyE, nodeROValidS,
      frame.caller_slice formed rootCut, frame.caller_valid formed (SpanView.slice_valid _ _ _ _ _ rootCut),
      frame.caller_valid formed pValid, pWidth, pReadOnly, rootW, rootWr, rootAtS, rootLen, rootRead, nodeRead,
      nodeLen, rootLen20, equal, equalStep, show 20 ≤ publicKey.length by omega]
    all_goals first
      | exact ⟨framed, _, rfl, equal⟩
      | exact ⟨framed, _, rfl, rfl⟩
      | exact framed
      | exact ⟨_, rfl, equal⟩
      | exact ⟨_, rfl, rfl⟩

set_option maxHeartbeats 10000000 in
theorem verify_runs (c : VerifyCall) (memory : Memory)
    (permitted : (verifyContract digestContextDescriptors).pre c memory) (rest : CIL.Program)
    (found : (Extracted.program ++ rest)[verify]? = some verifyBody)
    (hashWorld : StaticWorldValid (hashDescriptors (Extracted.program ++ rest)) memory)
    (wdHolds : (writeDigestInputContract digestContextDescriptors).Holds (Extracted.program ++ rest) writeDigestInput)
    (splitHolds : splitDigestContract.Holds (Extracted.program ++ rest) splitDigest)
    (treeHolds : positionTreeContract.Holds (Extracted.program ++ rest) treeMethod)
    (leafHolds : positionLeafContract.Holds (Extracted.program ++ rest) leafMethod)
    (heightHolds : heightContract.Holds (Extracted.program ++ rest) heightMethod)
    (offsetHolds : layerOffsetContract.Holds (Extracted.program ++ rest) layerOffsetMethod)
    (forsHolds : (withHashStatics (Extracted.program ++ rest) forsContract).Holds (Extracted.program ++ rest) fors)
    (wotsHolds : (withHashStatics (Extracted.program ++ rest) wotsContract).Holds (Extracted.program ++ rest) wots)
    (climbHolds : (withHashStatics (Extracted.program ++ rest) climbContract).Holds (Extracted.program ++ rest) climb)
    (keccakHolds : Nethermind.PQ.Hashing.keccak256Contract.Holds (Extracted.program ++ rest) 15) :
    ∃ fuel final values, invoke (Extracted.program ++ rest) fuel verify
        ((verifyContract digestContextDescriptors).args c) memory = .ok (final, values) ∧
      (Confined ((verifyContract digestContextDescriptors).footprint c) memory final ∧
        (verifyContract digestContextDescriptors).Returns c memory final values) := by
  obtain ⟨publicKey, publicKeyAt, pk, message, messageAt, mBytes, signature, signatureAt, sig⟩ := c
  obtain ⟨formed, world, pValid, pWidth, pReadOnly, mValid, mWidth, mReadOnly, sValid, sWidth, sReadOnly, pkLength,
    mLength, sigLength, accepted⟩ := permitted
  dsimp only [verifyContract] at *
  obtain ⟨home4, home7, home8, home9, home10, entered, enter⟩ := verifyEntry.checked memory publicKey message signature
    formed pValid pWidth pReadOnly mValid mWidth mReadOnly sValid sWidth sReadOnly
  have frameSetup := enterFrame_setup _ _ _ _ _ enter.setup
  have enteredFormed := enter.wellFormed
  have pBound := publicKey.length_bounded memory pValid
  have mBound := message.length_bounded memory mValid
  have sBound := signature.length_bounded memory sValid
  refine invoke_loop_satisfies (α := Empty) found ?_ enter.setup (fun e => e.elim) (fun _ => True) (fun _ => 0)
    (fun _ => ?_) (fun e => e.elim)
  · cil_checked_side [pValid, mValid, sValid]
  have initTrue : verifyBody.declared.initLocals = true := by first | rfl | decide
  have homeBounds : ∀ id ∈ [home4.allocation, home7.allocation, home8.allocation, home9.allocation, home10.allocation],
      memory.nextIdentity ≤ id ∧ id < entered.nextIdentity := fun id member =>
    frameSetup.fresh.2 id (by simpa [verifyEntry.frame] using member)
  have owned0 : ∀ id ∈ (verifyEntry.frame memory publicKey message signature home4 home7 home8 home9 home10).owned,
      memory.nextIdentity ≤ id := fun id member => (frameSetup.fresh.2 id member).1
  by_cases pk40 : publicKey.length = 40
  rotate_left
  · have differ : BitVec.ofNat 32 publicKey.length ≠ 40#32 := fun same =>
      pk40 ((word_eq_iff _ 40 pBound (by decide)).mp same)
    have framed := (enter.frame []).confined.after_leaveFrame owned0
    cil_loop_finish [differ, (enter.frame []).caller_valid formed pValid]
    all_goals first
      | exact ⟨framed, false, rfl, by simp [verifyBytes, pkLength, pk40]⟩
      | exact framed
      | exact ⟨false, rfl, by simp [verifyBytes, pkLength, pk40]⟩
  by_cases m40 : message.length = 40
  rotate_left
  · have differ : BitVec.ofNat 32 message.length ≠ 40#32 := fun same =>
      m40 ((word_eq_iff _ 40 mBound (by decide)).mp same)
    have framed := (enter.frame []).confined.after_leaveFrame owned0
    cil_loop_finish [pk40, differ, (enter.frame []).caller_valid formed pValid,
      (enter.frame []).caller_valid formed mValid]
    all_goals first
      | exact ⟨framed, false, rfl, by simp [verifyBytes, mLength, m40]⟩
      | exact framed
      | exact ⟨false, rfl, by simp [verifyBytes, mLength, m40]⟩
  by_cases s6772 : signature.length = 6772
  rotate_left
  · have differ : BitVec.ofNat 32 signature.length ≠ 6772#32 := fun same =>
      s6772 ((word_eq_iff _ 6772 sBound (by decide)).mp same)
    have framed := (enter.frame []).confined.after_leaveFrame owned0
    cil_loop_finish [pk40, m40, differ, (enter.frame []).caller_valid formed pValid,
      (enter.frame []).caller_valid formed mValid, (enter.frame []).caller_valid formed sValid]
    all_goals first
      | exact ⟨framed, false, rfl, by simp [verifyBytes, sigLength, s6772]⟩
      | exact framed
      | exact ⟨false, rfl, by simp [verifyBytes, sigLength, s6772]⟩
  obtain ⟨pAddress, pRead, mAddress, mRead, sAddress, sRead, ownStack, wotsStack, forsStack, stackMax⟩ :=
    accepted pk40 m40 s6772
  have baseFrame := enter.frame []
  have worldE : StaticWorldValid digestContextDescriptors entered :=
    enterFrame_preserves_static_world _ _ _ _ _ _ formed world enter.setup
  obtain ⟨p, pCut, pLen, pW, pWr⟩ := SpanView.slice_succeeds publicKey memory 0 20 pValid (by omega)
  have pValidM := SpanView.slice_valid _ _ _ _ _ pCut
  have pAt : p.reference = .address publicKeyAt := by
    rw [SpanView.slice_reference _ _ _ _ _ publicKeyAt pAddress pCut]; simp
  have pCutE := baseFrame.caller_slice formed pCut
  have pValidE := baseFrame.caller_valid formed pValidM
  have pStore := storeLocal_span entered (some ⟨.null, 0, 1, false⟩) p 1 false pValidE (by rw [pW, pWidth])
    (by rw [pWr, pReadOnly])
  obtain ⟨digestAt, m1, allocated1, formed1, fresh1, offset1, below1, live1, digestRoom⟩ :=
    allocate_stack (frame := { verifyEntry.frame memory publicKey message signature home4 home7 home8 home9 home10 with
        locals := (verifyEntry.frame memory publicKey message signature home4 home7 home8 home9 home10).locals.set 0
          (.span 1 false (some p)) })
      (size := 120) enteredFormed (by decide) (by decide)
      (by simp only [verifyEntry.frame, frameSetup.stackLimit]; omega) (by rw [frameSetup.stackLimit]; exact stackMax)
  have digestValid : SpanView.validate ⟨.address digestAt, 120, 1, true⟩ m1 = .ok () :=
    SpanView.validate_of_access formed1 (by simpa using digestRoom) (by decide) (by decide)
  have digestStore := storeLocal_span m1 (some ⟨.null, 0, 1, true⟩) ⟨.address digestAt, 120, 1, true⟩ 1 true
    digestValid rfl rfl
  obtain ⟨hashAt, m2, allocated2, formed2, fresh2, offset2, below2, live2, hashRoom⟩ :=
    allocate_stack (frame := { verifyEntry.frame memory publicKey message signature home4 home7 home8 home9 home10 with
        locals := ((verifyEntry.frame memory publicKey message signature home4 home7 home8 home9 home10).locals.set 0
          (.span 1 false (some p))).set 1 (.span 1 true (some ⟨.address digestAt, 120, 1, true⟩)),
        owned := digestAt.allocation ::
          (verifyEntry.frame memory publicKey message signature home4 home7 home8 home9 home10).owned,
        stackBytes := (verifyEntry.frame memory publicKey message signature home4 home7 home8 home9 home10).stackBytes +
          stackReservation 120 })
      (size := 32) formed1 (by decide) (by decide)
      (by simp only [verifyEntry.frame, allocateStack_stackLimit allocated1, frameSetup.stackLimit]; omega)
      (by rw [allocateStack_stackLimit allocated1, frameSetup.stackLimit]; exact stackMax)
  have hashValid : SpanView.validate ⟨.address hashAt, 32, 1, true⟩ m2 = .ok () :=
    SpanView.validate_of_access formed2 (by simpa using hashRoom) (by decide) (by decide)
  have hashStore := storeLocal_span m2 (some ⟨.null, 0, 1, true⟩) ⟨.address hashAt, 32, 1, true⟩ 1 true
    hashValid rfl rfl
  obtain ⟨indicesAt, m3, allocated3, formed3, fresh3, offset3, below3, live3, indicesRoom⟩ :=
    allocate_stack (frame := { verifyEntry.frame memory publicKey message signature home4 home7 home8 home9 home10 with
        locals := (((verifyEntry.frame memory publicKey message signature home4 home7 home8 home9 home10).locals.set 0
          (.span 1 false (some p))).set 1 (.span 1 true (some ⟨.address digestAt, 120, 1, true⟩))).set 2
          (.span 1 true (some ⟨.address hashAt, 32, 1, true⟩)),
        owned := hashAt.allocation :: digestAt.allocation ::
          (verifyEntry.frame memory publicKey message signature home4 home7 home8 home9 home10).owned,
        stackBytes := (verifyEntry.frame memory publicKey message signature home4 home7 home8 home9 home10).stackBytes +
          stackReservation 120 + stackReservation 32 })
      (size := 68) formed2 (by decide) (by decide)
      (by simp only [verifyEntry.frame, allocateStack_stackLimit allocated2, allocateStack_stackLimit allocated1,
        frameSetup.stackLimit]; omega)
      (by rw [allocateStack_stackLimit allocated2, allocateStack_stackLimit allocated1, frameSetup.stackLimit]
          exact stackMax)
  have indicesValid : SpanView.validate ⟨.address indicesAt, 17, 4, true⟩ m3 = .ok () :=
    SpanView.validate_of_access formed3 (by simpa using indicesRoom) (by decide) (by decide)
  have indicesStore := storeLocal_span m3 (some ⟨.null, 0, 4, true⟩) ⟨.address indicesAt, 17, 4, true⟩ 4 true
    indicesValid rfl rfl
  simp only [verifyEntry.frame, List.set] at allocated1 allocated2 allocated3
  have hashWorldE := enterFrame_preserves_static_world _ _ _ _ _ _ formed hashWorld enter.setup
  have hashWorld3 := allocateStack_preserves_static_world formed2 (allocateStack_preserves_static_world formed1
    (allocateStack_preserves_static_world enteredFormed hashWorldE allocated1) allocated2) allocated3
  have world3 : StaticWorldValid digestContextDescriptors m3 :=
    allocateStack_preserves_static_world formed2 (allocateStack_preserves_static_world formed1
      (allocateStack_preserves_static_world enteredFormed worldE allocated1) allocated2) allocated3
  have frame1 := baseFrame.after_confined (called := [])
    (Confined.ofMemoryBelow below1 (Nat.le_refl _) (by rw [← fresh1]; exact Nat.le_of_lt live1)) formed1 (by simp)
    (by simp)
  have frame2 := frame1.after_confined (called := [])
    (Confined.ofMemoryBelow below2 (Nat.le_refl _) (by rw [← fresh2]; exact Nat.le_of_lt live2)) formed2 (by simp)
    (by simp)
  have frame3 := frame2.after_confined (called := [])
    (Confined.ofMemoryBelow below3 (Nat.le_refl _) (by rw [← fresh3]; exact Nat.le_of_lt live3)) formed3 (by simp)
    (by simp)
  have h4 := homeBounds home4.allocation (by simp)
  have h7 := homeBounds home7.allocation (by simp)
  have h8 := homeBounds home8.allocation (by simp)
  have h9 := homeBounds home9.allocation (by simp)
  have h10 := homeBounds home10.allocation (by simp)
  have enteredGrows : memory.nextIdentity ≤ entered.nextIdentity := Nat.le_of_lt (Nat.lt_of_le_of_lt h4.1 h4.2)
  have digestYoung : entered.nextIdentity = digestAt.allocation := fresh1.symm
  have hashAfter : digestAt.allocation < hashAt.allocation := by rw [fresh2]; exact live1
  have indicesAfter : hashAt.allocation < indicesAt.allocation := by rw [fresh3]; exact live2
  have pkOld : publicKeyAt.allocation < memory.nextIdentity := formed.access_bound (read_access pRead)
  have mOld : messageAt.allocation < memory.nextIdentity := formed.access_bound (read_access mRead)
  have sOld : signatureAt.allocation < memory.nextIdentity := formed.access_bound (read_access sRead)
  have digestNew : memory.nextIdentity ≤ digestAt.allocation := digestYoung ▸ enteredGrows
  -- the arguments of `WriteDigestInput`
  obtain ⟨sR, sRCut, sRLen, sRW, sRWr⟩ := SpanView.slice_succeeds signature memory 0 20 sValid (by omega)
  obtain ⟨root, rootCut, rootLen, rootW, rootWr⟩ := SpanView.slice_succeeds publicKey memory 20 20 pValid (by omega)
  have sRAt : sR.reference = .address signatureAt := by
    rw [SpanView.slice_reference _ _ _ _ _ signatureAt sAddress sRCut]; simp
  have rootAt : root.reference = .address { publicKeyAt with offset := publicKeyAt.offset + 20 } := by
    rw [SpanView.slice_reference _ _ _ _ _ publicKeyAt pAddress rootCut]; simp [pWidth]
  have readsKept : ∀ {r : Reference} {n : Nat} {bytes : List (BitVec 8)}, r.allocation < memory.nextIdentity →
      read memory r n 1 = .ok bytes → read m3 r n 1 = .ok bytes := fun old r0 =>
    frame3.confined.read_apart formed r0 (fun _ member => by simp at member)
  have sRRead : read m3 signatureAt 20 1 = .ok (sig.take 20) := by
    have r0 := read_slice_bytes formed sRead 0 20 (by decide) (by omega)
    simpa using readsKept sOld r0
  have pRead18 : read m3 publicKeyAt 20 1 = .ok (pk.take 20) := by
    have r0 := read_slice_bytes formed pRead 0 20 (by decide) (by omega)
    simpa using readsKept pkOld r0
  have rootRead : read m3 { publicKeyAt with offset := publicKeyAt.offset + 20 } 20 1 = .ok (pk.drop 20) := by
    have r0 := read_slice_bytes formed pRead 20 20 (by decide) (by omega)
    rw [show (pk.drop 20).take 20 = pk.drop 20 from List.take_of_length_le (by simp; omega)] at r0
    exact readsKept pkOld r0
  have mRead3 : read m3 messageAt 40 1 = .ok mBytes := by
    rw [← m40]; exact readsKept mOld mRead
  have digestOld : ∀ {r : Reference}, r.allocation < memory.nextIdentity → ∀ n, Apart r n (digestAt, 1 * 120) :=
    fun old _ => Or.inl (Nat.ne_of_lt (Nat.lt_of_lt_of_le old digestNew))
  have sRSource : Source m3 sR signatureAt 20 (sig.take 20) digestAt 120 :=
    ⟨frame3.caller_valid formed (SpanView.slice_valid _ _ _ _ _ sRCut), by rw [sRW, sWidth],
      by rw [sRWr, sReadOnly], sRAt, sRLen, sRRead, digestOld sOld 20⟩
  have pSource : Source m3 p publicKeyAt 20 (pk.take 20) digestAt 120 :=
    ⟨frame3.caller_valid formed pValidM, by rw [pW, pWidth], by rw [pWr, pReadOnly], pAt, pLen, pRead18,
      digestOld pkOld 20⟩
  have rootSource : Source m3 root { publicKeyAt with offset := publicKeyAt.offset + 20 } 20 (pk.drop 20) digestAt 120 :=
    ⟨frame3.caller_valid formed (SpanView.slice_valid _ _ _ _ _ rootCut), by rw [rootW, pWidth],
      by rw [rootWr, pReadOnly], rootAt, rootLen, rootRead,
      digestOld (r := { publicKeyAt with offset := publicKeyAt.offset + 20 }) pkOld 20⟩
  have mSource : Source m3 message messageAt 40 mBytes digestAt 120 :=
    ⟨frame3.caller_valid formed mValid, mWidth, mReadOnly, mAddress, m40, mRead3, digestOld mOld 40⟩
  have digestAcc3 : access m3 digestAt 120 1 true = .ok () := by
    rw [below3.access digestAt (Nat.lt_trans live1 (by rw [← fresh2]; exact live2)), below2.access digestAt live1]
    exact digestRoom
  have digestValid3 : SpanView.validate ⟨.address digestAt, 120, 1, true⟩ m3 = .ok () :=
    SpanView.validate_of_access formed3 (by simpa using digestAcc3) (by decide) (by decide)
  cil_loop_advance [initTrue, pk40, m40, s6772, pCutE, pStore, allocated1, digestValid, digestStore, allocated2,
    hashValid, hashStore, allocated3, indicesValid, indicesStore, frame3.caller_slice formed sRCut,
    frame3.caller_slice formed rootCut, frame3.caller_valid formed pValid, frame3.caller_valid formed sValid,
    frame3.caller_valid formed mValid, digestValid3, pWidth, sWidth, mWidth, pReadOnly, sReadOnly, mReadOnly]
  have homeApart : ∀ (fresh : Reference), entered.nextIdentity ≤ fresh.allocation →
      ∀ (index : Nat) (kind : CIL.LocalKind) (home : Reference),
        (verifyEntry.frame memory publicKey message signature home4 home7 home8 home9 home10).locals[index]? =
          some (.bytes kind home) → home.allocation ≠ fresh.allocation := by
    intro fresh young index kind home slot
    rcases index with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | index <;>
      simp [verifyEntry.frame] at slot
    all_goals (obtain ⟨-, rfl⟩ := slot
               exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (homeBounds _ (by simp)).2 young))
  refine CIL.Safety.loop_terminates_call wdHolds
    (⟨⟨.address digestAt, 120, 1, true⟩, digestAt, sR, signatureAt, sig.take 20, p, publicKeyAt, pk.take 20, root,
      { publicKeyAt with offset := publicKeyAt.offset + 20 }, pk.drop 20, message, messageAt, mBytes⟩ : DigestInputCall)
    (by cil_lookup [verifyPrefixFrame]) verifyWriteDigestSite.call
    (by cil_checked_step_normalized [CIL.truth, verifyPrefixFrame, digestValid3,
      frame3.caller_valid formed (SpanView.slice_valid _ _ _ _ _ sRCut), frame3.caller_valid formed pValidM,
      frame3.caller_valid formed (SpanView.slice_valid _ _ _ _ _ rootCut), frame3.caller_valid formed mValid])
    (by rfl) ?_ ?_
  · exact ⟨frame3.wellFormed, world3, digestValid3, rfl, rfl, rfl, Nat.le_refl _, digestAcc3, sRSource, pSource, rootSource,
      mSource⟩
  intro mW outW callW
  obtain ⟨_, invokedW⟩ := callW.invoked
  have confinedW := callW.framed
  have writtenW := callW.post
  clear callW
  dsimp only [writeDigestInputContract] at writtenW confinedW ⊢
  have formedW := invoke_preserves_wellFormed _ _ _ _ _ _ _ frame3.wellFormed invokedW
  have frameW := frame3.after_owned confinedW formedW (fresh := [(digestAt, 1 * 120)])
    (fun entry member => ⟨entry, List.mem_append_left _ member, by simp [Within]⟩)
    (fun entry member => by simp only [List.mem_singleton] at member; subst member; exact digestNew)
    (fun index kind home slot entry member => by
      simp only [List.mem_singleton] at member; subst member
      exact homeApart digestAt (Nat.le_of_eq digestYoung) index kind home slot)
  have worldW := hash_world_invoke frame3.wellFormed hashWorld3 invokedW
  have limitW : mW.stackLimit = memory.stackLimit := by
    rw [invoke_preserves_stackLimit _ _ _ _ _ _ _ invokedW, allocateStack_stackLimit allocated3,
      allocateStack_stackLimit allocated2, allocateStack_stackLimit allocated1, frameSetup.stackLimit]
  have hashOld3 : hashAt.allocation < m3.nextIdentity := Nat.lt_trans live2 (by rw [← fresh3]; exact live3)
  have hashAcc3 : access m3 hashAt 32 1 true = .ok () := by
    rw [below3.access hashAt live2]; exact hashRoom
  have indicesAcc3 : access m3 indicesAt 68 1 true = .ok () := indicesRoom
  have keptW : ∀ {r : Reference} {n : Nat}, r.allocation ≠ digestAt.allocation → r.allocation < m3.nextIdentity →
      access m3 r n 1 true = .ok () → access mW r n 1 true = .ok () := fun _ old acc =>
    (confinedW.access_write _ old _ 1).trans acc
  have hashAccW : access mW hashAt 32 1 true = .ok () :=
    (confinedW.access_write hashAt hashOld3 32 1).trans hashAcc3
  have indicesAccW : access mW indicesAt 68 1 true = .ok () :=
    (confinedW.access_write indicesAt (formed3.access_bound indicesAcc3) 68 1).trans indicesAcc3
  have digestAccW : access mW digestAt 120 1 true = .ok () :=
    (confinedW.access_write digestAt (formed3.access_bound digestAcc3) 120 1).trans digestAcc3
  have inputLength : (digestInputBytes (sig.take 20) (pk.take 20) (pk.drop 20) mBytes).length = 120 := by
    obtain ⟨_, _, _, _, _, _, _, contextRead, _⟩ := context_holds () memory ⟨formed, world⟩
    have context : contextBytes.length = 18 := read_length contextRead
    simp only [digestInputBytes, List.length_append, List.length_take, List.length_drop, context, List.length_cons,
      List.length_nil, sigLength, pkLength, mLength, s6772, pk40, m40] <;> omega
  have inputRead : read mW digestAt 120 1 = .ok (digestInputBytes (sig.take 20) (pk.take 20) (pk.drop 20) mBytes) := by
    have r := writtenW.read formedW (by decide) (by rw [inputLength]; simpa using digestAccW)
    rw [inputLength] at r
    simpa [elementBytes_one] using r
  have digestROValid : SpanView.validate ⟨.address digestAt, 120, 1, false⟩ mW = .ok () :=
    SpanView.validate_of_access formedW (by simpa using read_access inputRead) (by decide) (by decide)
  have digestValidW : SpanView.validate ⟨.address digestAt, 120, 1, true⟩ mW = .ok () :=
    SpanView.validate_of_access formedW (by simpa using digestAccW) (by decide) (by decide)
  have hashValidW : SpanView.validate ⟨.address hashAt, 32, 1, true⟩ mW = .ok () :=
    SpanView.validate_of_access formedW (by simpa using hashAccW) (by decide) (by decide)
  have readOnlyW : modelStep (some (.memory .spanReadOnly)) verifyBody 49
      (verifyPrefixFrame memory publicKey message signature p digestAt hashAt indicesAt home4 home7 home8 home9 home10)
      [.bufferSpan ⟨.address digestAt, 120, 1, true⟩] mW =
      .ok (.next 50 [.bufferSpan ⟨.address digestAt, 120, 1, false⟩]
        (verifyPrefixFrame memory publicKey message signature p digestAt hashAt indicesAt home4 home7 home8 home9 home10)
        mW) := by
    rw [modelStep_memory]
    simp [unspecifiedOperands, viewOperandCount, viewOperands, spanView, CIL.MemoryOp.argumentCount,
      Value.hasUnspecified, staticInstruction, memoryInstruction, otherMemoryInstruction, digestValidW, checkedAt,
      Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure, SpanView.asReadOnly]
  simp only [verifyPrefixFrame] at readOnlyW
  cil_loop_advance [readOnlyW, hashValidW, digestValidW]
  refine CIL.Safety.loop_terminates_call keccakHolds
    (⟨⟨.address digestAt, 120, 1, false⟩, ⟨.address hashAt, 32, 1, true⟩, digestAt, hashAt,
      digestInputBytes (sig.take 20) (pk.take 20) (pk.drop 20) mBytes⟩ : Nethermind.PQ.Hashing.Keccak256Call)
    (by cil_lookup [verifyPrefixFrame]) verifyKeccakSite.call
    (by cil_checked_step_normalized [CIL.truth, digestROValid, hashValidW]) (by rfl) ?_ ?_
  · exact ⟨formedW, rounds_world worldW, digestROValid, rfl, rfl, rfl, inputLength.symm, by rw [inputLength]; exact inputRead, hashValidW,
      rfl, rfl, rfl, Nat.le_refl _, hashAccW, by rw [limitW]; exact Nat.le_trans (by decide) forsStack,
      by rw [limitW]; exact stackMax⟩
  intro mK outK callK
  obtain ⟨_, invokedK⟩ := callK.invoked
  have confinedK := callK.framed
  have hashedK := callK.post
  clear callK
  dsimp only [Nethermind.PQ.Hashing.keccak256Contract] at hashedK confinedK ⊢
  rw [keccak256Bytes_eq] at hashedK
  have formedK := invoke_preserves_wellFormed _ _ _ _ _ _ _ formedW invokedK
  have hashYoung : memory.nextIdentity ≤ hashAt.allocation := Nat.le_of_lt (Nat.lt_of_le_of_lt digestNew hashAfter)
  have frameK := frameW.after_owned confinedK formedK (fresh := [(hashAt, 32)])
    (fun entry member => ⟨entry, List.mem_append_left _ member, by simp [Within]⟩)
    (fun entry member => by simp only [List.mem_singleton] at member; subst member; exact hashYoung)
    (fun index kind home slot entry member => by
      simp only [List.mem_singleton] at member; subst member
      exact homeApart hashAt (by rw [digestYoung]; exact Nat.le_of_lt hashAfter) index kind home slot)
  generalize hashDef : keccakBytes (digestInputBytes (sig.take 20) (pk.take 20) (pk.drop 20) mBytes) = hash at hashedK
  have hashLength : hash.length = 32 := hashDef ▸ keccak_length _
  have indicesAccK : access mK indicesAt 68 1 true = .ok () :=
    (confinedK.access_write indicesAt (formedW.access_bound indicesAccW) 68 1).trans indicesAccW
  have indicesValidK : SpanView.validate ⟨.address indicesAt, 17, 4, true⟩ mK = .ok () :=
    SpanView.validate_of_access formedK (by simpa using indicesAccK) (by decide) (by decide)
  have hashValidK : SpanView.validate ⟨.address hashAt, 32, 1, true⟩ mK = .ok () :=
    SpanView.validate_of_access formedK (by simpa using read_access hashedK) (by decide) (by decide)
  have hashROValidK : SpanView.validate ⟨.address hashAt, 32, 1, false⟩ mK = .ok () :=
    SpanView.validate_of_access formedK (by simpa using read_access hashedK) (by decide) (by decide)
  have readOnlyK : modelStep (some (.memory .spanReadOnly)) verifyBody 53
      (verifyPrefixFrame memory publicKey message signature p digestAt hashAt indicesAt home4 home7 home8 home9 home10)
      [.bufferSpan ⟨.address hashAt, 32, 1, true⟩] mK =
      .ok (.next 54 [.bufferSpan ⟨.address hashAt, 32, 1, false⟩]
        (verifyPrefixFrame memory publicKey message signature p digestAt hashAt indicesAt home4 home7 home8 home9 home10)
        mK) := by
    rw [modelStep_memory]
    simp [unspecifiedOperands, viewOperandCount, viewOperands, spanView, CIL.MemoryOp.argumentCount,
      Value.hasUnspecified, staticInstruction, memoryInstruction, otherMemoryInstruction, hashValidK, checkedAt,
      Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure, SpanView.asReadOnly]
  simp only [verifyPrefixFrame] at readOnlyK
  cil_loop_advance [hashValidK, hashROValidK, indicesValidK, readOnlyK]
  refine CIL.Safety.loop_terminates_call splitHolds
    ((⟨.address hashAt, 32, 1, false⟩, ⟨.address indicesAt, 17, 4, true⟩, indicesAt, hash) :
      SpanView × SpanView × Reference × List (BitVec 8))
    (by cil_lookup [verifyPrefixFrame]) verifySplitSite.call
    (by cil_checked_step_normalized [CIL.truth, hashROValidK, indicesValidK]) (by rfl) ?_ ?_
  · refine ⟨formedK, hashROValidK, rfl, ⟨rfl, by simp [hashLength], ?_⟩, by omega, indicesValidK, rfl, rfl, rfl,
      Nat.le_refl _, fun i bound => ?_, fun _ eq => ?_⟩
    · exact Contents.of_read formedK (by decide) (alignment := 1) (by simpa [elementBytes_one, hashLength] using hashedK)
    · simpa [Reference.element] using access_slice formedK indicesAccK (4 * (0 + i)) 4 (by decide) (by omega)
    · cases eq
      exact Or.inl (Nat.ne_of_lt indicesAfter)
  intro mS indexS callS
  obtain ⟨_, invokedS⟩ := callS.invoked
  have confinedS := callS.framed
  have splitS := callS.post
  clear callS
  dsimp only [splitDigestContract] at splitS confinedS ⊢
  obtain ⟨indicesContents, indexEq⟩ := splitS
  subst indexEq
  have formedS := invoke_preserves_wellFormed _ _ _ _ _ _ _ formedK invokedS
  have indicesYoung : memory.nextIdentity ≤ indicesAt.allocation := Nat.le_trans hashYoung (Nat.le_of_lt indicesAfter)
  have frameS := frameK.after_owned confinedS formedS (fresh := [(indicesAt, 4 * 17)])
    (fun entry member => ⟨entry, List.mem_append_left _ member, by simp [Within]⟩)
    (fun entry member => by simp only [List.mem_singleton] at member; subst member; exact indicesYoung)
    (fun index kind home slot entry member => by
      simp only [List.mem_singleton] at member; subst member
      exact homeApart indicesAt (by rw [digestYoung]; exact Nat.le_of_lt (Nat.lt_trans hashAfter indicesAfter))
        index kind home slot)
  obtain ⟨mI, storing4, frameI, belowI⟩ := frameS.store 4 (.i32 (leafIndex hash)) rfl
  have worldK := hash_world_invoke formedW worldW invokedK
  have worldS := hash_world_invoke formedK worldK invokedS
  have worldI := storeLocal_preserves_static_world _ _ _ _ _ _ worldS storing4
  have limitS : mS.stackLimit = memory.stackLimit := by
    rw [invoke_preserves_stackLimit _ _ _ _ _ _ _ invokedS, invoke_preserves_stackLimit _ _ _ _ _ _ _ invokedK, limitW]
  have limitI : mI.stackLimit = memory.stackLimit := (storeLocal_stackLimit storing4).trans limitS
  obtain ⟨bufferAt, m4, allocated4, formed4, fresh4, offset4, below4, live4, bufferRoom⟩ :=
    allocate_stack (frame := verifyPrefixFrame memory publicKey message signature p digestAt hashAt indicesAt home4 home7
        home8 home9 home10)
      (size := 842) frameI.wellFormed (by decide) (by decide)
      (by simp only [verifyPrefixFrame, limitI]; omega) (by rw [limitI]; exact stackMax)
  have bufferValid : SpanView.validate ⟨.address bufferAt, 842, 1, true⟩ m4 = .ok () :=
    SpanView.validate_of_access formed4 (by simpa using bufferRoom) (by decide) (by decide)
  have bufferStore := storeLocal_span m4 (some ⟨.null, 0, 1, true⟩) ⟨.address bufferAt, 842, 1, true⟩ 1 true
    bufferValid rfl rfl
  obtain ⟨nodeAt, m5, allocated5, formed5, fresh5, offset5, below5, live5, nodeRoom⟩ :=
    allocate_stack (frame := { verifyPrefixFrame memory publicKey message signature p digestAt hashAt indicesAt home4
        home7 home8 home9 home10 with
        locals := (verifyPrefixFrame memory publicKey message signature p digestAt hashAt indicesAt home4 home7 home8 home9
          home10).locals.set 5 (.span 1 true (some ⟨.address bufferAt, 842, 1, true⟩)),
        owned := bufferAt.allocation :: (verifyPrefixFrame memory publicKey message signature p digestAt hashAt indicesAt
          home4 home7 home8 home9 home10).owned,
        stackBytes := (verifyPrefixFrame memory publicKey message signature p digestAt hashAt indicesAt home4 home7 home8
          home9 home10).stackBytes + stackReservation 842 })
      (size := 20) formed4 (by decide) (by decide)
      (by simp only [verifyPrefixFrame, allocateStack_stackLimit allocated4, limitI]; omega)
      (by rw [allocateStack_stackLimit allocated4, limitI]; exact stackMax)
  simp only [verifyPrefixFrame, List.set] at allocated4 allocated5
  have nodeValid : SpanView.validate ⟨.address nodeAt, 20, 1, true⟩ m5 = .ok () :=
    SpanView.validate_of_access formed5 (by simpa using nodeRoom) (by decide) (by decide)
  have nodeStore := storeLocal_span m5 (some ⟨.null, 0, 1, true⟩) ⟨.address nodeAt, 20, 1, true⟩ 1 true
    nodeValid rfl rfl
  have frame4 := frameI.after_confined (called := [])
    (Confined.ofMemoryBelow below4 (Nat.le_refl _) (by rw [← fresh4]; exact Nat.le_of_lt live4)) formed4 (by simp)
    (by simp)
  have frame5 := frame4.after_confined (called := [])
    (Confined.ofMemoryBelow below5 (Nat.le_refl _) (by rw [← fresh5]; exact Nat.le_of_lt live5)) formed5 (by simp)
    (by simp)
  have indicesAccS : access mS indicesAt 68 1 true = .ok () :=
    (confinedS.access_write indicesAt (formedK.access_bound indicesAccK) 68 1).trans indicesAccK
  have indicesAccI := storeLocal_bytes_access storing4 indicesAccS
  have bufferAfter : indicesAt.allocation < bufferAt.allocation := by
    rw [fresh4]; exact frameI.wellFormed.access_bound indicesAccI
  have nodeAfter : bufferAt.allocation < nodeAt.allocation := by rw [fresh5]; exact live4
  have bufferYoung : memory.nextIdentity ≤ bufferAt.allocation := Nat.le_trans indicesYoung (Nat.le_of_lt bufferAfter)
  have nodeYoung : memory.nextIdentity ≤ nodeAt.allocation := Nat.le_trans bufferYoung (Nat.le_of_lt nodeAfter)
  have bufferAcc5 : access m5 bufferAt 842 1 true = .ok () := by rw [below5.access bufferAt live4]; exact bufferRoom
  have bufferValid5 : SpanView.validate ⟨.address bufferAt, 842, 1, true⟩ m5 = .ok () :=
    SpanView.validate_of_access formed5 (by simpa using bufferAcc5) (by decide) (by decide)
  -- `p.CopyTo(buffer)`
  have pRead5 : read m5 publicKeyAt 20 1 = .ok (pk.take 20) := by
    have r0 := read_slice_bytes formed pRead 0 20 (by decide) (by omega)
    simpa using frame5.confined.read_apart formed r0 (fun _ member => by simp at member)
  obtain ⟨mC, wC⟩ := write_succeeds (show access m5 bufferAt (pk.take 20).length 1 true = .ok () by
    rw [show (pk.take 20).length = 20 by simp; omega]
    exact access_slice_zero formed5 bufferAcc5 20 (by decide) (by decide))
  have pValid5 := frame5.caller_valid formed pValidM
  have copyP := copy_step (body := verifyBody) (pc := 71)
    (frame := verifyFrame memory publicKey message signature p digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8
      home9 home10 ⟨.null, 0, 1, false⟩)
    (slot := 0) rfl pValid5 (by rw [pW, pWidth]) (by rw [pWr, pReadOnly]) pAt pLen (by decide) bufferValid5 rfl rfl rfl
    (Nat.le_of_ble_eq_true rfl) pRead5 wC
  simp only [verifyFrame] at copyP
  have homeNe : ∀ (fresh : Reference), entered.nextIdentity ≤ fresh.allocation →
      ∀ home ∈ [home4, home7, home8, home9, home10], fresh.allocation ≠ home.allocation := by
    intro fresh young home member
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    all_goals exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (homeBounds _ (by simp)).2 young)
  have indicesE : entered.nextIdentity ≤ indicesAt.allocation := by
    rw [digestYoung]; exact Nat.le_of_lt (Nat.lt_trans hashAfter indicesAfter)
  have bufferE : entered.nextIdentity ≤ bufferAt.allocation := Nat.le_trans indicesE (Nat.le_of_lt bufferAfter)
  have nodeE : entered.nextIdentity ≤ nodeAt.allocation := Nat.le_trans bufferE (Nat.le_of_lt nodeAfter)
  have frameC := frame5.write_owned wC (owner := bufferAt) (size := 842)
    ⟨rfl, Nat.le_refl _, by dsimp only; simp; omega⟩ bufferYoung
    (fun index kind home slot => (homeApart bufferAt bufferE index kind home slot))
  have prefixC : read mC bufferAt 20 1 = .ok (pk.take 20) := by
    have r := write_readback _ _ _ _ _ wC
    rwa [show (pk.take 20).length = 20 by simp; omega] at r
  have indicesOldI : indicesAt.allocation < mI.nextIdentity := frameI.wellFormed.access_bound indicesAccI
  have indicesC : Contents mC indicesAt 4 (forsIndices hash 17) := fun index x found => by
    have r1 := storeLocal_bytes_read (r := indicesAt.element 4 index) storing4
      (by simpa [Reference.element] using homeNe indicesAt indicesE home4 (by simp)) (indicesContents index x found)
    have r2 : read m4 (indicesAt.element 4 index) 4 1 = .ok (numberBytes x.toNat 4) := by
      rw [below4.read _ (by simpa [Reference.element] using indicesOldI)]; exact r1
    have old5 : indicesAt.allocation < m4.nextIdentity :=
      Nat.lt_of_lt_of_le indicesOldI (by rw [← fresh4]; exact Nat.le_of_lt live4)
    have r3 : read m5 (indicesAt.element 4 index) 4 1 = .ok (numberBytes x.toNat 4) := by
      rw [below5.read _ (by simpa [Reference.element] using old5)]
      exact r2
    exact write_preserves_disjoint_read wC r3 (Or.inl (by simpa [Reference.element] using Nat.ne_of_lt bufferAfter))
  have nodeAccC : access mC nodeAt 20 1 true = .ok () := write_preserves_access wC nodeRoom
  have bufferAccC : access mC bufferAt 842 1 true = .ok () := write_preserves_access wC bufferAcc5
  have indicesAccC : access mC indicesAt 68 1 true = .ok () := by
    have a4 : access m4 indicesAt 68 1 true = .ok () := by rw [below4.access indicesAt indicesOldI]; exact indicesAccI
    have a5 : access m5 indicesAt 68 1 true = .ok () := by
      rw [below5.access indicesAt (Nat.lt_of_lt_of_le indicesOldI (by rw [← fresh4]; exact Nat.le_of_lt live4))]
      exact a4
    exact write_preserves_access wC a5
  have world4 := allocateStack_preserves_static_world frameI.wellFormed worldI allocated4
  have world5 := allocateStack_preserves_static_world formed4 world4 allocated5
  have worldC := world_after_write wC world5
  have limitC : mC.stackLimit = memory.stackLimit := by
    rw [write_stackLimit wC, allocateStack_stackLimit allocated5, allocateStack_stackLimit allocated4, limitI]
  -- `PositionTree(index, 0)` and `PositionLeaf(index, 0)`
  have load4C := frameC.load 4
  cil_loop_advance [initTrue, storing4, allocated4, bufferValid, bufferStore, allocated5, nodeValid, nodeStore, copyP, load4C]
  refine CIL.Safety.loop_terminates_call treeHolds ((leafIndex hash, (0 : W32)) : W32 × W32)
    (by cil_lookup [verifyFrame]) verifyTreeSite.call (by cil_checked_step_normalized [CIL.truth]) (by rfl) ?_ ?_
  · exact frameC.wellFormed
  intro mT outT callT
  obtain ⟨_, invokedT⟩ := callT.invoked
  have confinedT := callT.framed
  have treeEq := callT.post
  clear callT
  dsimp only [positionTreeContract] at treeEq confinedT ⊢
  subst treeEq
  have formedT := invoke_preserves_wellFormed _ _ _ _ _ _ _ frameC.wellFormed invokedT
  have frameT := frameC.after_confined confinedT formedT (by simp) (by simp)
  obtain ⟨mT7, storing7, frameT7, belowT7⟩ := frameT.store 7 (.i64 (positionTree (leafIndex hash) 0)) rfl
  have load4T := frameT7.load 4
  cil_loop_advance [storing7, load4T]
  refine CIL.Safety.loop_terminates_call leafHolds ((leafIndex hash, (0 : W32)) : W32 × W32)
    (by cil_lookup [verifyFrame]) verifyLeafSite.call (by cil_checked_step_normalized [CIL.truth]) (by rfl) ?_ ?_
  · exact frameT7.wellFormed
  intro mL outL callL
  obtain ⟨_, invokedL⟩ := callL.invoked
  have confinedL := callL.framed
  have leafEq := callL.post
  clear callL
  dsimp only [positionLeafContract] at leafEq confinedL ⊢
  subst leafEq
  have formedL := invoke_preserves_wellFormed _ _ _ _ _ _ _ frameT7.wellFormed invokedL
  have frameL := frameT7.after_confined confinedL formedL (by simp) (by simp)
  obtain ⟨mL8, storing8, frameL8, belowL8⟩ := frameL.store 8 (.i32 (positionLeaf (leafIndex hash) 0)) rfl
  -- carry the owned buffers across both calls and stores
  have carryRead : ∀ {r : Reference} {n : Nat} {bytes : List (BitVec 8)}, entered.nextIdentity ≤ r.allocation →
      r.allocation < mC.nextIdentity → read mC r n 1 = .ok bytes → read mL8 r n 1 = .ok bytes := by
    intro r n bytes young old r0
    have r1 := confinedT.read_apart frameC.wellFormed r0 (fun _ member => by simp at member)
    have r2 := storeLocal_bytes_read storing7 (homeNe r young home7 (by simp)) r1
    have r3 := confinedL.read_apart frameT7.wellFormed r2 (fun _ member => by simp at member)
    exact storeLocal_bytes_read storing8 (homeNe r young home8 (by simp)) r3
  have carryAccess : ∀ {r : Reference} {n : Nat}, r.allocation < mC.nextIdentity →
      access mC r n 1 true = .ok () → access mL8 r n 1 true = .ok () := by
    intro r n old a0
    have a1 := (confinedT.access_write r old n 1).trans a0
    have a2 := storeLocal_bytes_access storing7 a1
    have a3 := (confinedL.access_write r (by
      have := frameT7.wellFormed.access_bound a2; exact this) n 1).trans a2
    exact storeLocal_bytes_access storing8 a3
  have bufferOldC := frameC.wellFormed.access_bound bufferAccC
  have nodeOldC := frameC.wellFormed.access_bound nodeAccC
  have indicesOldC := frameC.wellFormed.access_bound indicesAccC
  have bufferAccL := carryAccess bufferOldC bufferAccC
  have nodeAccL := carryAccess nodeOldC nodeAccC
  have prefixL := carryRead bufferE bufferOldC prefixC
  have indicesL : Contents mL8 indicesAt 4 (forsIndices hash 17) := fun index x found =>
    carryRead (r := indicesAt.element 4 index) (by simpa [Reference.element] using indicesE)
      (by simpa [Reference.element] using indicesOldC) (indicesC index x found)
  have indicesAccL := carryAccess indicesOldC indicesAccC
  have worldT := hash_world_invoke frameC.wellFormed worldC invokedT
  have worldL := hash_world_invoke frameT7.wellFormed
    (storeLocal_preserves_static_world _ _ _ _ _ _ worldT storing7) invokedL
  have worldL8 := storeLocal_preserves_static_world _ _ _ _ _ _ worldL storing8
  have limitL : mL8.stackLimit = memory.stackLimit := by
    rw [storeLocal_stackLimit storing8, invoke_preserves_stackLimit _ _ _ _ _ _ _ invokedL,
      storeLocal_stackLimit storing7, invoke_preserves_stackLimit _ _ _ _ _ _ _ invokedT, limitC]
  have bufferValidL : SpanView.validate ⟨.address bufferAt, 842, 1, true⟩ mL8 = .ok () :=
    SpanView.validate_of_access frameL8.wellFormed (by simpa using bufferAccL) (by decide) (by decide)
  have nodeValidL : SpanView.validate ⟨.address nodeAt, 20, 1, true⟩ mL8 = .ok () :=
    SpanView.validate_of_access frameL8.wellFormed (by simpa using nodeAccL) (by decide) (by decide)
  have indicesValidL : SpanView.validate ⟨.address indicesAt, 17, 4, true⟩ mL8 = .ok () :=
    SpanView.validate_of_access frameL8.wellFormed (by simpa using indicesAccL) (by decide) (by decide)
  have indicesROValidL : SpanView.validate ⟨.address indicesAt, 17, 4, false⟩ mL8 = .ok () :=
    SpanView.validate_of_access frameL8.wellFormed (by simpa using indicesAccL) (by decide) (by decide)
  obtain ⟨opening, openingCut, openingLen, openingW, openingWr⟩ :=
    SpanView.slice_succeeds signature memory 20 3740 sValid (by omega)
  have openingAt : opening.reference = .address { signatureAt with offset := signatureAt.offset + 20 } := by
    rw [SpanView.slice_reference _ _ _ _ _ signatureAt sAddress openingCut]; simp [sWidth]
  have openingValidL := frameL8.caller_valid formed (SpanView.slice_valid _ _ _ _ _ openingCut)
  have openingRead : read mL8 { signatureAt with offset := signatureAt.offset + 20 } 3740 1 =
      .ok ((sig.drop 20).take 3740) := by
    have r0 := read_slice_bytes formed sRead 20 3740 (by decide) (by omega)
    exact frameL8.confined.read_apart formed r0 (fun _ member => by simp at member)
  have readOnlyI : modelStep (some (.memory .spanReadOnly)) verifyBody 84
      (verifyFrame memory publicKey message signature p digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8
        home9 home10 ⟨.null, 0, 1, false⟩)
      [.bufferSpan ⟨.address indicesAt, 17, 4, true⟩, .scalar (.i32 (positionLeaf (leafIndex hash) 0)),
        .scalar (.i64 (positionTree (leafIndex hash) 0)), .bufferSpan ⟨.address bufferAt, 842, 1, true⟩] mL8 =
      .ok (.next 85 [.bufferSpan ⟨.address indicesAt, 17, 4, false⟩, .scalar (.i32 (positionLeaf (leafIndex hash) 0)),
        .scalar (.i64 (positionTree (leafIndex hash) 0)), .bufferSpan ⟨.address bufferAt, 842, 1, true⟩]
        (verifyFrame memory publicKey message signature p digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8
          home9 home10 ⟨.null, 0, 1, false⟩) mL8) := by
    rw [modelStep_memory]
    simp [unspecifiedOperands, viewOperandCount, viewOperands, spanView, CIL.MemoryOp.argumentCount,
      Value.hasUnspecified, staticInstruction, memoryInstruction, otherMemoryInstruction, indicesValidL, checkedAt,
      Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure, SpanView.asReadOnly]
  simp only [verifyFrame] at readOnlyI
  cil_loop_advance [storing8, readOnlyI, frameL8.caller_slice formed openingCut, frameL8.caller_valid formed sValid,
    sWidth, sReadOnly, bufferValidL, nodeValidL, indicesROValidL, frameL8.load 7, frameL8.load 8,
    show 20 ≤ signature.length by omega, show 3740 ≤ signature.length - 20 by omega]
  have bufferRoomL : access mL8 (bufferAt.element 1 20) 362 1 true = .ok () := by
    simpa [Reference.element] using access_slice frameL8.wellFormed bufferAccL 20 362 (by decide) (by decide)
  refine CIL.Safety.loop_terminates_call forsHolds
    (⟨⟨.address bufferAt, 842, 1, true⟩, bufferAt, positionTree (leafIndex hash) 0, positionLeaf (leafIndex hash) 0,
      ⟨.address indicesAt, 17, 4, false⟩, opening, { signatureAt with offset := signatureAt.offset + 20 },
      ⟨.address nodeAt, 20, 1, true⟩, nodeAt, pk.take 20, forsIndices hash 17, (sig.drop 20).take 3740⟩ : ForsCall)
    (by cil_lookup [verifyFrame]) verifyForsSite.call
    (by cil_checked_step_normalized [CIL.truth, bufferValidL, indicesROValidL, openingValidL, nodeValidL, openingW,
      openingWr, sWidth, sReadOnly])
    (by rfl) ?_ ?_
  · refine ⟨worldL8, frameL8.wellFormed, bufferValidL, rfl, rfl, rfl, Nat.le_of_ble_eq_true rfl, prefixL, bufferRoomL, indicesROValidL, rfl,
      ⟨rfl, by simp [forsIndices], indicesL⟩, by simp [forsIndices], openingValidL, by rw [openingW, sWidth],
      by rw [openingWr, sReadOnly], openingAt, by dsimp only; omega, openingRead, nodeValidL, rfl, rfl, rfl, rfl, nodeAccL,
      Or.inl (Nat.ne_of_gt nodeAfter), Or.inl (Nat.ne_of_lt (Nat.lt_of_lt_of_le sOld bufferYoung)),
      Or.inl (Nat.ne_of_lt (Nat.lt_of_lt_of_le sOld nodeYoung)), ?_, by rw [limitL]; exact forsStack,
      by rw [limitL]; exact stackMax⟩
    intro entry member base same
    cases same
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl
    · exact Or.inl (by simpa [Reference.element] using Nat.ne_of_lt bufferAfter)
    · exact Or.inl (Nat.ne_of_lt (Nat.lt_trans bufferAfter nodeAfter))
  intro mF outF callF
  obtain ⟨_, invokedF⟩ := callF.invoked
  have confinedF := callF.framed
  have forsF := callF.post
  clear callF
  dsimp only [withHashStatics, forsContract] at forsF confinedF ⊢
  have formedF := invoke_preserves_wellFormed _ _ _ _ _ _ _ frameL8.wellFormed invokedF
  have frameF := frameL8.after_owned confinedF formedF (fresh := [(bufferAt, 842), (nodeAt, 20)])
    (fun entry member => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl
      · exact ⟨(bufferAt, 842), by simp, by simp [Within, Reference.element] <;> omega⟩
      · exact ⟨(nodeAt, 20), by simp, by simp [Within]⟩)
    (fun entry member => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl
      · exact bufferYoung
      · exact nodeYoung)
    (fun index kind home slot entry member => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl
      · simpa [Reference.element] using homeApart bufferAt bufferE index kind home slot
      · exact homeApart nodeAt nodeE index kind home slot)
  have bufferOldL := frameL8.wellFormed.access_bound bufferAccL
  have nodeOldL := frameL8.wellFormed.access_bound nodeAccL
  have bufferAccF : access mF bufferAt 842 1 true = .ok () :=
    (confinedF.access_write bufferAt bufferOldL 842 1).trans bufferAccL
  have nodeAccF : access mF nodeAt 20 1 true = .ok () :=
    (confinedF.access_write nodeAt nodeOldL 20 1).trans nodeAccL
  have prefixF : read mF bufferAt 20 1 = .ok (pk.take 20) :=
    confinedF.read_apart frameL8.wellFormed prefixL (fun entry member => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl
      · exact Or.inr (Or.inl (by simp [Reference.element]))
      · exact Or.inl (Nat.ne_of_lt nodeAfter))
  have worldF := hash_world_invoke frameL8.wellFormed worldL8 invokedF
  have limitF : mF.stackLimit = memory.stackLimit :=
    (invoke_preserves_stackLimit _ _ _ _ _ _ _ invokedF).trans limitL
  have bufferNe : ∀ home ∈ [home4, home7, home8, home9, home10], bufferAt.allocation ≠ home.allocation :=
    homeNe bufferAt bufferE
  have nodeNe : ∀ home ∈ [home4, home7, home8, home9, home10], nodeAt.allocation ≠ home.allocation :=
    homeNe nodeAt nodeE
  have sOldN : signatureAt.allocation < nodeAt.allocation := Nat.lt_of_lt_of_le sOld nodeYoung
  have sOldB : signatureAt.allocation < bufferAt.allocation := Nat.lt_of_lt_of_le sOld bufferYoung
  have small3 : (3 : W32).toNat < 2 ^ 31 := by decide
  refine loop_terminates_then
    (layerHeader memory publicKey message signature p digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8 home9
      home10 (leafIndex hash))
    (layerInvariant rest memory publicKey message signature p digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8
      home9 home10 pk sig hash)
    (fun s => 3 - s.values.2.2.1.toNat) (fun outer => ?_)
    (fun s inv recurse => verify_layer_step rest found treeHolds leafHolds heightHolds offsetHolds wotsHolds climbHolds
      memory publicKey message signature p digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8 home9 home10
      publicKeyAt messageAt signatureAt pk mBytes sig hash formed pValid pWidth pReadOnly pAddress pRead sValid sWidth
      sReadOnly sAddress sRead pkLength mLength sigLength pk40 m40 s6772 wotsStack stackMax hashDef nodeYoung bufferYoung
      indicesYoung hashYoung digestNew (fun home member => (homeBounds home member).1) nodeAfter bufferNe nodeNe sOldN
      sOldB s inv recurse)
  · cil_loop_recurse outer (positionTree (leafIndex hash) 0, positionLeaf (leafIndex hash) 0, (0 : W32), (0 : W32),
        (⟨.null, 0, 1, false⟩ : SpanView)) [verifyFrame]
    case invariant =>
      dsimp only [layerInvariant]
      have st := ‹storeLocal mF (.bytes CIL.LocalKind.word32 home9) _ = _›
      exact ⟨by decide, (storeLocal_stackLimit st).trans limitF,
        storeLocal_preserves_static_world _ _ _ _ _ _ worldF st,
        ⟨_, rfl, storeLocal_bytes_read st (nodeNe home9 (by simp)) forsF⟩,
        storeLocal_bytes_read st (bufferNe home9 (by simp)) prefixF, storeLocal_bytes_access st bufferAccF,
        storeLocal_bytes_access st nodeAccF⟩

theorem correctness : HoldsGiven Extracted.program Extracted.ImportsHold
    (fun linked => (withHashStatics linked { verifyContract digestContextDescriptors with
      post := fun c _ _ ok => ok = leanSphincs.Spec.verify (c.pk.map (·.toNat.toUInt8))
        (c.m.map (·.toNat.toUInt8)) (c.sig.map (·.toNat.toUInt8)) }).Holds linked verify) := by
  rintro linked ⟨rest, rfl⟩ keccak
  have forsHolds := fors_holds _ ⟨rest, rfl⟩ keccak
  have wotsHolds := wots_holds _ ⟨rest, rfl⟩ keccak
  have climbHolds := climb_holds _ ⟨rest, rfl⟩ keccak
  have wdHolds := writeDigestInput_holds.extend (linked := Extracted.program ++ rest) ⟨rest, rfl⟩
  have splitHolds := splitDigest_holds.extend (linked := Extracted.program ++ rest) ⟨rest, rfl⟩
  have treeHolds := positionTree_holds.extend (linked := Extracted.program ++ rest) ⟨rest, rfl⟩
  have leafHolds := positionLeaf_holds.extend (linked := Extracted.program ++ rest) ⟨rest, rfl⟩
  have heightHolds := height_holds.extend (linked := Extracted.program ++ rest) ⟨rest, rfl⟩
  have offsetHolds := layerOffset_holds.extend (linked := Extracted.program ++ rest) ⟨rest, rfl⟩
  have keccakHolds : Nethermind.PQ.Hashing.keccak256Contract.Holds (Extracted.program ++ rest) 15 := keccak
  have found : (Extracted.program ++ rest)[verify]? = some verifyBody := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp verify.found).1]; exact verify.found
  rintro c memory ⟨hashWorld, permitted⟩
  obtain ⟨fuel, final, values, ran, framed, out, rfl, post⟩ :=
    verify_runs c memory permitted rest found hashWorld wdHolds splitHolds treeHolds leafHolds heightHolds offsetHolds forsHolds
      wotsHolds climbHolds keccakHolds
  exact MethodContract.Holds.intro final out ⟨fuel, ran⟩ framed
    (Eq.trans post (verify_eq c.pk c.m c.sig))

#print axioms correctness

end LeanSphincsProof.Verify
