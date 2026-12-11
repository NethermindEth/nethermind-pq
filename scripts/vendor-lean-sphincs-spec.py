#!/usr/bin/env python3
"""Vendors the leanSPHINCS specification of ethereum/lean-sphincs into verification/Specs/LeanSphincs.

    python3 scripts/vendor-lean-sphincs-spec.py <lean-sphincs checkout at 164608f>

The specification runs over the random permutation model of VCVio, on Lean 4.36 with Mathlib; the verification
project builds on LeanCIL's Lean 4.35 without either. This script makes the only changes needed to run the
same definitions over the concrete Keccak-f[1600], and fails if an expected line is missing, so that a new upstream
revision is re-vendored on purpose:

* the `module` / `public import` / `@[expose] public section` headers become plain imports of the vendored modules
  and of `Prelude.lean`, which defines `KeccakState`, the `ℕ` notation and `List.toChunks` as Mathlib does;
* `Perm`, the monad of the permutation oracle, becomes `Id`, and `queryPermutation` is Keccak-f[1600], which is
  what formal/Tests/Spec.lean does with `simulateQ keccakF`;
* `scheme`, the scheme as an object of the security model (noncomputable, sampled seeds), is dropped;
* the known answers of formal/Tests/Vectors.lean and formal/Tests/Spec.lean go to verification/SpecTests/, where `run`
  is the identity, as `Perm` is `Id`.

Every other line is copied unchanged."""

import os
import sys

UPSTREAM = sys.argv[1]
HERE = os.path.dirname(os.path.abspath(__file__))
TARGET = os.path.join(HERE, "..", "verification", "Specs", "LeanSphincs")


def edit(text, old, new):
    if old not in text:
        sys.exit(f"expected text not found: {old!r}")
    return text.replace(old, new, 1)


def read(path):
    with open(path, encoding="utf-8") as file:
        return file.read()


def write(path, text):
    with open(path, "w", encoding="utf-8", newline="\n") as file:
        file.write(text)


def vendor(source, target, edits, directory=TARGET):
    text = read(os.path.join(UPSTREAM, "formal", source))
    for old, new in edits:
        text = edit(text, old, new)
    header = f"-- Vendored from ethereum/lean-sphincs formal/{source} by scripts/vendor-lean-sphincs-spec.py.\n"
    write(os.path.join(directory, target), header + text)


SECTION = ("@[expose] public section\n\n", "")

vendor("Scheme/Keccak.lean", "Keccak.lean", [
    ("module\n\npublic import Mathlib.Data.Nat.Notation\npublic import Model.RandomPermutationModel\n",
     "import Specs.LeanSphincs.Prelude\n"),
    SECTION,
])
vendor("Scheme/Shake.lean", "Shake.lean", [
    ("module\n\npublic import Scheme.Keccak\n", "import Specs.LeanSphincs.Keccak\n"),
    SECTION,
])
vendor("Scheme/Spec.lean", "Spec.lean", [
    ("module\n\npublic import Scheme.Shake\npublic import Model.SignatureScheme\n",
     "import Specs.LeanSphincs.Shake\n"),
    SECTION,
    ("open OracleComp OracleSpec\n\n", ""),
    ("/-- A computation that calls the permutation. -/\nabbrev Perm := OracleComp RandomPermutationOracles\n",
     "/-- A computation that calls the permutation, here Keccak-f[1600] itself. -/\nabbrev Perm := Id\n\n"
     "/-- The permutation: Keccak-f[1600]. -/\ndef queryPermutation (x : Model.KeccakState) : Perm Model.KeccakState :=\n"
     "  Keccak.keccakF1600 x\n"),
])
# `scheme` and its section header are the end of Spec.lean; drop them.
path = os.path.join(TARGET, "Spec.lean")
text = read(path)
cut = text.index("/-! ### The scheme in the model -/")
write(path, text[:cut] + "end leanSphincs.Spec\n")

TESTS = os.path.join(HERE, "..", "verification", "SpecTests")
os.makedirs(TESTS, exist_ok=True)


vendor("Tests/Vectors.lean", "Vectors.lean", [
    ("import Scheme.Keccak\nimport Scheme.Shake\n", "import Specs.LeanSphincs.Shake\n"),
], TESTS)
vendor("Tests/Spec.lean", "Spec.lean", [
    ("import Tests.Vectors\nimport Scheme.Spec\n", "import SpecTests.Vectors\nimport Specs.LeanSphincs.Spec\n"),
    ("open leanSphincs leanSphincs.Spec leanSphincs.Model OracleComp OracleSpec\n",
     "open leanSphincs leanSphincs.Spec leanSphincs.Model\n"),
    ("""/-- The model's oracles answered by Keccak-f[1600] (no coin and no inverse call is made). -/
def keccakF : QueryImpl RandomPermutationOracles Id
  | .inl n => (0 : Fin (n + 1))
  | .inr (.forward x) => Keccak.keccakF1600 x
  | .inr (.inverse y) => y

/-- A computation of the scheme, run over Keccak-f[1600]. -/
def run {α : Type} (x : Perm α) : α := Id.run (simulateQ keccakF x)
""", """/-- A computation of the scheme, run over Keccak-f[1600]: `Perm` is `Id` here. -/
def run {α : Type} (x : Perm α) : α := Id.run x
"""),
], TESTS)
