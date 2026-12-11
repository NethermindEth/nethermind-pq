import Nethermind.PQ.Ethereum.LeanSphincs.Contracts

/-!
# `Height`, `LayerOffset`, `PositionTree` and `PositionLeaf`

`prove_positions` proves the four scalar methods `Verify` calls for each layer, for every gate whose extraction links
them.
-/

open CIL.Safety
open CIL (W32 W64)
namespace LeanSphincsProof

/-- `Height(layer)` returns `height layer` without writing memory. -/
def heightContract : MethodContract W32 W32 where
  args layer := [.scalar (.i32 layer)]
  results r := [.scalar (.i32 r)]
  pre _ memory := memory.WellFormed
  footprint _ := []
  post layer _ _ r := r = height layer

/-- `LayerOffset(layer)` returns `layerOffset layer` without writing memory. -/
def layerOffsetContract : MethodContract W32 W32 where
  args layer := [.scalar (.i32 layer)]
  results r := [.scalar (.i32 r)]
  pre _ memory := memory.WellFormed
  footprint _ := []
  post layer _ _ r := r = layerOffset layer

/-- `PositionTree(index, layer)` returns `positionTree index layer` without writing memory. -/
def positionTreeContract : MethodContract (W32 × W32) W64 where
  args := fun (index, layer) => [.scalar (.i32 index), .scalar (.i32 layer)]
  results r := [.scalar (.i64 r)]
  pre _ memory := memory.WellFormed
  footprint _ := []
  post := fun (index, layer) _ _ r => r = positionTree index layer

/-- `PositionLeaf(index, layer)` returns `positionLeaf index layer` without writing memory. -/
def positionLeafContract : MethodContract (W32 × W32) W32 where
  args := fun (index, layer) => [.scalar (.i32 index), .scalar (.i32 layer)]
  results r := [.scalar (.i32 r)]
  pre _ memory := memory.WellFormed
  footprint _ := []
  post := fun (index, layer) _ _ r => r = positionLeaf index layer

theorem masked_mod (x : Nat) : (x &&& 31) % 32 = x &&& 31 :=
  Nat.mod_eq_of_lt (Nat.and_lt_two_pow x (by decide : 31 < 2 ^ 5))

/-- `prove_position_tree_run run callee` proves `run`, that the method at index `callee` of the gate's extraction,
    `PositionTree`, returns `positionTree` and leaves memory unchanged. -/
syntax "prove_position_tree_run " ident term:max : command

/-- `prove_position_leaf_run run callee` proves `run`, that the method at index `callee` of the gate's extraction,
    `PositionLeaf`, returns `positionLeaf` and leaves memory unchanged. -/
syntax "prove_position_leaf_run " ident term:max : command

open Lean Elab Command in
set_option hygiene false in
elab_rules : command
  | `(prove_position_tree_run $run $callee) => do
    elabCommand (← `(
      theorem $run (memory : Memory) (index layer : BitVec 32) :
          invoke Extracted.program 32 $callee [.scalar (.i32 index), .scalar (.i32 layer)] memory =
            .ok (memory, [.scalar (.i64 (positionTree index layer))]) := by
        by_cases top : layer = 2#32
        · cil_checked_steps [top, masked_mod]
          all_goals simp [positionTree, layerIndex, height, top, masked_mod]
        · cil_checked_steps [top, masked_mod]
          all_goals simp [positionTree, layerIndex, height, top, masked_mod]))
  | `(prove_position_leaf_run $run $callee) => do
    elabCommand (← `(
      theorem $run (memory : Memory) (index layer : BitVec 32) :
          invoke Extracted.program 32 $callee [.scalar (.i32 index), .scalar (.i32 layer)] memory =
            .ok (memory, [.scalar (.i32 (positionLeaf index layer))]) := by
        by_cases top : layer = 2#32
        · cil_checked_steps [top, masked_mod]
          all_goals simp [positionLeaf, layerIndex, height, top, masked_mod]
        · cil_checked_steps [top, masked_mod]
          all_goals simp [positionLeaf, layerIndex, height, top, masked_mod]))

/-- `prove_positions heightHolds offsetHolds treeHolds leafHolds height offset tree leaf` proves the contracts of
    `Height`, `LayerOffset`, `PositionTree` and `PositionLeaf` for the gate's extraction, where the last four idents
    are bound to those methods. The exact runs of `PositionTree` and `PositionLeaf` are `treeHolds_run` and
    `leafHolds_run`. -/
syntax "prove_positions " ident ident ident ident ident ident ident ident : command

open Lean Elab Command in
set_option hygiene false in
elab_rules : command
  | `(prove_positions $heightHolds $offsetHolds $treeHolds $leafHolds $heightCallee $offsetCallee $treeCallee
      $leafCallee) => do
    let treeRun := mkIdent (treeHolds.getId.appendAfter "_run")
    let leafRun := mkIdent (leafHolds.getId.appendAfter "_run")
    elabCommand (← `(
      theorem $heightHolds : heightContract.Holds Extracted.program $heightCallee := by
        intro layer memory _
        have ran : invoke Extracted.program 32 $heightCallee [.scalar (.i32 layer)] memory =
            .ok (memory, [.scalar (.i32 (height layer))]) := by
          by_cases top : layer = 2#32
          · cil_checked_steps [top]
            all_goals simp [height, top]
          · cil_checked_steps [top]
            all_goals simp [height, top]
        exact MethodContract.Holds.intro memory (height layer) ⟨32, ran⟩ (Confined.refl _ _) rfl))
    elabCommand (← `(
      theorem $offsetHolds : layerOffsetContract.Holds Extracted.program $offsetCallee := by
        intro layer memory _
        have ran : invoke Extracted.program 32 $offsetCallee [.scalar (.i32 layer)] memory =
            .ok (memory, [.scalar (.i32 (layerOffset layer))]) := by
          cil_checked_steps []
          all_goals simp [layerOffset, BitVec.add_comm]
        exact MethodContract.Holds.intro memory (layerOffset layer) ⟨32, ran⟩ (Confined.refl _ _) rfl))
    elabCommand (← `(prove_position_tree_run $treeRun $treeCallee))
    elabCommand (← `(
      theorem $treeHolds : positionTreeContract.Holds Extracted.program $treeCallee := by
        rintro ⟨index, layer⟩ memory _
        exact MethodContract.Holds.intro memory (positionTree index layer) ⟨32, $treeRun memory index layer⟩
          (Confined.refl _ _) rfl))
    elabCommand (← `(prove_position_leaf_run $leafRun $leafCallee))
    elabCommand (← `(
      theorem $leafHolds : positionLeafContract.Holds Extracted.program $leafCallee := by
        rintro ⟨index, layer⟩ memory _
        exact MethodContract.Holds.intro memory (positionLeaf index layer) ⟨32, $leafRun memory index layer⟩
          (Confined.refl _ _) rfl))

end LeanSphincsProof
