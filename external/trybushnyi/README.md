# Trybushnyi's Lean proof of the 3/4 exceptional-set bound (external, not vendored)

Third-party work, not part of this project's proofs:

- Paper: V. Trybushnyi, arXiv:2611.14167 (November 2026, unrefereed): for 4 ≤ K ≤ (log N)³/B,
  E_K(N) ≤ N·exp(−c((log N)³/K)^{1/4}); for K = 4, E₄(N) ≤ N·exp(−(log N)^{3/4}/8689).
- Lean supplement: Zenodo record 10.5281/zenodo.24017156 (version 2, 2026-11-06), archive
  `erdos-straus-34-supplement-lean-v2.zip`, 428,567 bytes,
  SHA-256 `5c49ec66c021f0923c4a20611405b2d5ef6e9e6e6f2d1ecf018abcf603f1b7bf`. Apache-2.0.
  Lean 4.22.0, Mathlib v4.22.0; 114 modules, about 25,600 lines.

Nothing of it is copied into this repository. Our own bridge files (`*.lean` here) are compiled inside the package by the workflow; the workflow `.github/workflows/trybushnyi.yml`
(manual trigger only) downloads that exact archive on a GitHub runner, checks the SHA-256, builds it
with the package's own `compile.sh --lean4checker`, and keeps the log as an artifact. It runs with a
read-only token and no secrets.

Review so far (Brief 30, `notes/preprints.md` on research-notes): the source scan is clean (no sorry,
axiom, native_decide, unsafe, extern, elaborator tricks), and `ImprovedStatementAudit.lean` states
Theorem 1.1(a), (b) and the barrier from Mathlib definitions. The build had not been reproduced by us.

Next step once the build is confirmed: a small bridge inside their toolchain that restates our `ES`
(`ErdosStraus/Basic.lean`) and proves `MyEK 4 N = #{2 ≤ n ≤ N : ¬ES n}`, then the corollary that the
exceptional primes have relative density 0 among primes.
