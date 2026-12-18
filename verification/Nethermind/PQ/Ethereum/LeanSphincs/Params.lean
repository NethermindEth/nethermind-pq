import Specs.LeanSphincs.Spec

/-!
# Derived sizes

Names for the byte sizes the contracts, the model and the refinement state, each tied to the specification's
parameters by a lemma below.

Each name is a notation for its numeral rather than a definition, so a statement that uses it elaborates to the same
term as one that spells the number: `omega`, `decide` and the simprocs see a literal, and no proof needs to unfold it.
-/

namespace LeanSphincsProof

open leanSphincs.Spec

/-- The bytes of a public key: `P` and the root. -/
scoped notation "pkLen" => 40
/-- The bytes of a message. -/
scoped notation "msgLen" => 40
/-- The bytes of a signature. -/
scoped notation "sigLen" => 6772
/-- The bytes of `P` and an address, which every tweakable hash input starts with. -/
scoped notation "thHeaderLen" => 42
/-- The bytes of a FORS tree's part of the opening: the secret and the path. -/
scoped notation "forsPartLen" => 220
/-- The bytes of the FORS opening: one part per tree. -/
scoped notation "forsOpeningLen" => 3740
/-- The bytes of a layer's WOTS signature: the counter and one value per chain. -/
scoped notation "layerSigLen" => 804
/-- The bytes of `Climb`'s buffer: a hash input over two nodes. -/
scoped notation "climbBufLen" => 82
/-- The bytes of `ForsPublicKey`'s buffer: a hash input over the roots. -/
scoped notation "forsBufLen" => 382
/-- The bytes of `Verify`'s key buffer, which `WotsPublicKey` takes: a hash input over the chain ends. -/
scoped notation "verifyBufLen" => 842

theorem pkLen_eq : pkLen = 2 * N := rfl
theorem msgLen_eq : msgLen = MSG_LEN := rfl
theorem sigLen_eq : sigLen = SIG := rfl
theorem thHeaderLen_eq : thHeaderLen = N + (adrs 0 0 0).length := rfl
theorem forsPartLen_eq : forsPartLen = (A + 1) * N := rfl
theorem forsOpeningLen_eq : forsOpeningLen = K * (A + 1) * N := rfl
theorem layerSigLen_eq : layerSigLen = 4 + V * N := rfl
theorem climbBufLen_eq : climbBufLen = thHeaderLen + 2 * N := rfl
theorem forsBufLen_eq : forsBufLen = thHeaderLen + K * N := rfl
theorem verifyBufLen_eq : verifyBufLen = thHeaderLen + V * N := rfl

end LeanSphincsProof
