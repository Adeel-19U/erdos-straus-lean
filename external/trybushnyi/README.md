# Trybushnyi's Lean proof of the 3/4 exceptional-set bound (external, not vendored)

Third-party work, not part of this project's proofs:

- Paper: V. Trybushnyi, arXiv:2611.14167 (November 2026, unrefereed): for 4 ≤ K ≤ (log N)³/B,
  E_K(N) ≤ N·exp(−c((log N)³/K)^{1/4}); for K = 4 and N in that range,
  E₄(N) ≤ N·exp(−(log N)^{3/4}/8689) (in the Lean form used here: once ⌊log₂ N⌋ ≥ 2⁶⁴).
- Lean supplement: Zenodo record 10.5281/zenodo.24017156 (version 2, 2026-11-06), archive
  `erdos-straus-34-supplement-lean-v2.zip`, 428,567 bytes,
  SHA-256 `5c49ec66c021f0923c4a20611405b2d5ef6e9e6e6f2d1ecf018abcf603f1b7bf`. Apache-2.0.
  Lean 4.22.0, Mathlib v4.22.0; 114 modules, about 25,600 lines.

Nothing of it is copied into this repository. Our own bridge files (`*.lean` here) are compiled inside the package by the workflow; the workflow `.github/workflows/trybushnyi.yml`
(by hand from the Actions tab, and on every push that touches `external/trybushnyi/`) downloads that exact archive on a GitHub runner, checks the SHA-256, builds it
with the package's own `compile.sh --lean4checker`, and keeps the log as an artifact. It runs with a
read-only token and no secrets.

Review so far (Brief 30, `notes/preprints.md` on research-notes): the source scan is clean (no sorry,
axiom, native_decide, unsafe, extern, elaborator tricks), and `ImprovedStatementAudit.lean` states
Theorem 1.1(a), (b) and the barrier from Mathlib definitions. At that time the build had not been
reproduced by us; Brief 35's workflow run (49041222181) has since built the package with our bridge files.

Bridge files here (Brief 35; compiled inside their package by the workflow, standard axioms):

- `Bridge.lean`: our `ES` (copied verbatim from `ErdosStraus/Basic.lean`) is their `MyRep 4`
  (`ES_iff_MyRep`, every n); `MyEK 4 N = #{2 ≤ n ≤ N : ¬ES n}` (`EK4_eq`); Theorem A at K = 4 with our
  `ES` (`main_bound_full_ES'`, `main_bound_ES'`), and `main_bound_8689`:
  #{2 ≤ n ≤ N : ¬ES n} ≤ N·exp(−(log N)^{3/4}/8689) once ⌊log₂ N⌋ ≥ 2⁶⁴.
- `PrimesDensity.lean`: Chebyshev's lower bound N ≤ (⌊log₂ N⌋+1)(π(N)+1)+1 (`chebyshev_lower`; not in
  Mathlib v4.22), and `primes_not_ES_density_zero`: #{p ≤ N prime : ¬ES p}/π(N) → 0
  (`primes_not_ES_isLittleO`: the same as o(π(N))). It repeats Bridge.lean's first part, because the
  workflow compiles each file with `lake env lean` (no .olean), so one cannot import the other.

These rest on Trybushnyi's theorem as formalised in his package (third-party, unrefereed paper; the
Lean proof is kernel-checked in our CI), not on anything proved in this repository.
