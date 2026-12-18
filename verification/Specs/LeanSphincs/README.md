# leanSPHINCS specification

`Keccak.lean`, `Shake.lean` and `Spec.lean` are `formal/Scheme/` of
[ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs) at 164608f, under its MIT or Apache-2.0 licence
(`LICENSE-MIT`, `LICENSE-APACHE`). Upstream builds on Lean 4.36, Mathlib and VCVio; this project builds on LeanCIL's
Lean 4.35 without either, so `scripts/vendor-lean-sphincs-spec.py` makes these edits and no others:

- the imports become this folder's modules, and the module-system lines (`module`, `public import`,
  `@[expose] public section`) and `open OracleComp OracleSpec` go;
- `Perm`, the random-permutation monad of upstream's security model, is `Id`, and `queryPermutation` is
  `Keccak.keccakF1600`: the scheme runs over the concrete permutation, which is what a node computes;
- `scheme`, the scheme as an object of the security model (noncomputable, with sampled seeds), is dropped;
- `Prelude.lean` supplies what the files use from Mathlib and the model: the notation `ℕ`, `List.toChunks` and
  `KeccakState`, each defined as upstream defines it.

The known answers of `formal/Tests/` are vendored the same way into `../../SpecTests/`, so the build checks the adapted
specification against the official vectors: it accepts the published signatures, rejects altered ones and reproduces
single signing and key-generation steps. No vector signs a message or generates a key end to end.

To move to another commit, run `scripts/vendor-lean-sphincs-spec.py <lean-sphincs checkout>` and update the pin here
and in `../../README.md`.
