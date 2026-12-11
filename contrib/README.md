# Contributing the result to formal-conjectures

[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) keeps long proofs
out of its repository. A solved variant is added as a statement with a `formal_proof` link,
and for research results that link must point to a Palomar registry entry.

1. **Palomar.** Commit the final snapshot of this repository, then submit its full 40-character
   commit SHA at submit.palomar-registry.org. Palomar re-runs the build and `lake comparator`,
   and reviews the statements and `formalization.yaml`.
2. **formal-conjectures.** Fork the repository, apply `formal-conjectures-erdos-242-mordell.patch`
   (`git am`), replace the placeholder Palomar id in the `formal_proof` link with the real
   entry id, and open a pull request.

The patch adds `erdos_242.variants.mordell`, stated exactly like `ErdosStraus.mordell` in
`Challenge.lean`, with Lean core's `Rat` written as Mathlib's `ℚ`.
