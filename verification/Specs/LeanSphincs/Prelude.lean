/-!
# What the vendored leanSPHINCS specification takes from Mathlib and its model

`Keccak.lean`, `Shake.lean` and `Spec.lean` are ethereum/lean-sphincs's `formal/Scheme/` at 164608f, which builds
on Mathlib and VCVio (Lean 4.36). This project builds on LeanCIL's Lean 4.35 without either, so this module supplies
the three things the vendored files use from them, each defined as upstream defines it:

* `ℕ`, Mathlib's notation for `Nat` (`Mathlib/Data/Nat/Notation.lean`);
* `List.toChunks`, Batteries' at b4b25a3, which this pin's Mathlib uses (`Batteries/Data/List/Basic.lean`, Apache-2.0);
* `leanSphincs.Model.KeccakState`, the state of the permutation (`formal/Model/RandomPermutationModel.lean`).
-/

notation "ℕ" => Nat

/-
`List.toChunks` below is copied verbatim from Batteries at b4b25a3 (`Batteries/Data/List/Basic.lean`), which carries
this notice; Batteries' LICENSE is the Apache License, Version 2.0:

Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/

namespace List

/--
`xs.toChunks n` splits the list into sublists of size at most `n`,
such that `(xs.toChunks n).join = xs`.
```
[1, 2, 3, 4, 5, 6, 7, 8].toChunks 10 = [[1, 2, 3, 4, 5, 6, 7, 8]]
[1, 2, 3, 4, 5, 6, 7, 8].toChunks 3 = [[1, 2, 3], [4, 5, 6], [7, 8]]
[1, 2, 3, 4, 5, 6, 7, 8].toChunks 2 = [[1, 2], [3, 4], [5, 6], [7, 8]]
[1, 2, 3, 4, 5, 6, 7, 8].toChunks 0 = [[1, 2, 3, 4, 5, 6, 7, 8]]
```
-/
def toChunks {α} : Nat → List α → List (List α)
  | _, [] => []
  | 0, xs => [xs]
  | n, x :: xs =>
    let rec
    /-- Auxliary definition used to define `toChunks`.
    `toChunks.go xs acc₁ acc₂` pushes elements into `acc₁` until it reaches size `n`,
    then it pushes the resulting list to `acc₂` and continues until `xs` is exhausted. -/
    go : List α → Array α → Array (List α) → List (List α)
    | [], acc₁, acc₂ => acc₂.push acc₁.toList |>.toList
    | x :: xs, acc₁, acc₂ =>
      if acc₁.size == n then
        go xs ((Array.mkEmpty n).push x) (acc₂.push acc₁.toList)
      else
        go xs (acc₁.push x) acc₂
    go xs #[x] #[]

end List

namespace leanSphincs.Model

/-- The Keccak-f[1600] state: 25 lanes of 64 bits, lane `x + 5y` at index `x + 5y`. -/
abbrev KeccakState := Vector UInt64 25

end leanSphincs.Model
