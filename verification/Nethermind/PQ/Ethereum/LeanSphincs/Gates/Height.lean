import Extracted
import CIL.Verification
import CIL.Safety.SymbolicExecution
import CIL.Safety.MethodContract
import CIL.Safety.LocalSnapshotSteps
import CIL.Safety.EntryBinding
import Nethermind.PQ.Ethereum.LeanSphincs.Model
open CIL.Safety

namespace LeanSphincsProof.Height

bind_entry entry (initial : Memory) (layer : BitVec 32) (formed : initial.WellFormed) :=
  Extracted.method0 with [.scalar (.i32 layer)] from initial allocating formed

def contract : MethodContract (BitVec 32) (BitVec 32) where
  args layer := [.scalar (.i32 layer)]
  results r := [.scalar (.i32 r)]
  pre _ memory := memory.WellFormed
  footprint _ := []
  post layer _ _ r := r = height layer

/-- `Height` returns `height`, which `height_eq` relates to the specification's `LAYERS`. -/
theorem correctness : contract.Holds Extracted.program 0 := by
  intro layer memory formed
  dsimp only [contract] at formed ⊢
  obtain ⟨_, setup, _, enter⟩ := entry.checked memory layer formed
  have frame := enter []
  by_cases top : layer = 2#32
  · cil_contract_steps (snapshots := frame.snapshots) [setup, top]
    all_goals exact ⟨Confined.refl _ _, _, rfl, by simp [height, top]⟩
  · cil_contract_steps (snapshots := frame.snapshots) [setup, top]
    all_goals exact ⟨Confined.refl _ _, _, rfl, by simp [height, top]⟩
#print axioms correctness

end LeanSphincsProof.Height
