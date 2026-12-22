import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# The axiom audit

`#audit_axioms M₁ M₂ …` fails unless every declaration of the named modules depends only on `propext`,
`Classical.choice` and `Quot.sound`. `lake build` runs it over the specification and the proof library, so a `sorry`
or a new axiom anywhere in them fails the build. The gates audit their own conclusions; an assumed contract, such as
`Keccak256`'s, is a hypothesis of those conclusions, not an axiom.
-/

open Lean Elab Command

/-- The axioms a declaration may depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms " modules:ident+ : command => do
  let env ← getEnv
  for module in modules do
    let some index := env.getModuleIdx? module.getId
      | throwErrorAt module "{module.getId} is not imported"
    let mut checked : Nat := 0
    for name in env.header.moduleData[index.toNat]!.constNames do
      let axioms ← liftCoreM <| collectAxioms name
      let extra := axioms.filter (!allowedAxioms.contains ·)
      unless extra.isEmpty do
        throwErrorAt module "{name} depends on {extra.toList}"
      checked := checked + 1
    logInfo m!"{module.getId}: {checked} declarations use only {allowedAxioms}"
