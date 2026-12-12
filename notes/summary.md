# Erdős–Straus in Lean: where things stand (internal summary)

For Adeel's own review; not for publication. Main at 89fceed (2026-12-13). Claims come from
claude/STATUS.md and claude/ROADMAP.md. Each Lean claim below was checked against the theorem
statement on main, by reading the source (not rebuilt here). Labels: **Lean**, **paper**,
**computed**, **computed-bounded**, **heuristic**. The conjecture is open, and nothing here proves it.

## 1. Proved in Lean

Main package (Lean core only; the eight theorems are compared via Challenge.lean/Solution.lean):

| Claim | Theorem(s) | Label |
|---|---|---|
| Mordell: ES for n > 2 outside 1, 121, 169, 289, 361, 529 mod 840 | `ErdosStraus.mordell` | Lean |
| Ionascu–Wilson: 12 classes mod 1320, 34 mod 9240 | `ionascu_wilson_1320`, `ionascu_wilson_9240` | Lean |
| Outside unit squares + 94 listed classes mod 2,762,760 | `mod_2762760` | Lean |
| Salez sieve: outside unit squares + 9 / 49 / 318 / 2,720 listed classes mod 120,120 / 2,042,040 / 38,798,760 / 892,371,480 | `salez_120120`, `salez_2042040`, `salez_38798760`, `salez_892371480` (list lengths counted: 9, 49, 318, 2720) | Lean |
| Reduction to primes in Mordell's six classes | `reduction_to_primes`; these primes are ≡ 1 mod 24: `EXC_mod24` | Lean |

`optimality/` (Mathlib):

| Claim | Theorem(s) | Label |
|---|---|---|
| Square obstruction: a unit-square class is not polynomially solvable, any modulus | `no_poly_of_square`, `no_poly_of_unit_square` (+ instances `no_poly_hsq_892371480`, `no_poly_mordell840`, `no_poly_iw9240`) | Lean |
| The wall: a finite list of polynomially solvable classes misses a lift of every unit-square class, and misses infinitely many primes | `not_covered_of_unit_square`, `infinite_primes_not_covered`, `Reason.not_covers_all_primes`, `entryOK_infinite_primes_not_covered` | Lean |
| Bright–Loughran constraint for odd primes | `prime_solution_constraint` (also `typeI_constraint`, `typeII_constraint`) | Lean |
| Tree witnesses give polynomial solutions | `solvable_of_witOK`, `solvable_of_famOK`, `solvable_of_entryOK` | Lean |
| Density: #{n ≤ X : ¬ES n} ≤ 145,280·(⌊X/892,371,480⌋ + 1) | `ErdosStrausDensity.card_not_ES_le` | Lean |
| Parity rules for all seven Elsholtz–Tao families (near-square n ≡ 1 mod 8 at odd p) | `Parity.II1_parity` … `I3_parity`, class forms `*_class` | Lean |
| Lemma A: a solvable class containing a near-square class at p has p in its modulus | `Parity.dvd_of_solvable` | Lean |
| Every nonzero-kind tree reason obeys parity (needs 8 ∣ M) | `entryOK_parity`, `entryOK_dvd_ownModulus`, `witI_parity`, `witII_parity` | Lean |
| 1801801 mod 2,042,040 (and 2521 mod 14280) covered by no nonzero-kind tree reason at any dividing modulus | `Lineage.not_covered_1801801`, `Lineage.not_covered_2521` | Lean |
| Reformulation: ES p ⟺ some witness passes `witOK`, with M ≤ 2p³; conjecture ⟺ every prime in Mordell's classes has one | `ES_prime_iff_witness`, `ES_prime_iff_witness_le`, `ES_prime_iff_witSearch`, `conjecture_iff_witnesses`, `conjecture_iff_witSearch` | Lean (all primes, not just odd) |
| ξ₅, ξ₇ lie in no family class with v₁₇(m) ≤ 5 | `Xi5.xi5_not_in_family`, `xi7_not_in_family` (`maxLevel = 5`) | Lean |
| 2521 and 10921 mod 14280 are not finite unions of family classes with v₁₇ ≤ 5; no `witOK` witness on such classes | `not_union_2521`, `not_union_10921`, `Xi5.no_witness` | Lean |

Axioms: the root package and the `Audit.lean` list are checked by CI (standard axioms only);
the Xi5 theorems by the separate xi5.yml job. No `sorry` on main outside Challenge.lean, whose
`sorry`s are the comparator's statement stubs.

## 2. Computed (guides, not proofs)

- ξ₅, ξ₇ in no family class with v₁₇(m) ≤ 9 — **computed** (type ab all levels: **paper + computed**;
  type B none to level 13, type ad none to level 9: **computed-bounded**).
- Type B excluded for drs ≤ 10⁸ to level 22 (Brief 11) — **computed-bounded**; transfer prime 7909457
  blocks congruence arguments for B.
- p = 17 survivors of ξ(u): 2/8, 26/34, 396/442, 6,664/6,732 at levels 1–4 — **computed**.
- The {11,13} slice of X survives (1, 15, 98 points at levels (1,1),(2,2),(3,2)) while U₁₁ = U₁₃ = ∅ — **computed**.
- Every hard-class prime < 10¹¹ has a witness; least e ≤ 71; least ab records ≈ 0.5–0.75·log³p — **computed-bounded**.
- Hard cores |H_p| for p = 11..61 = 4, 4, 4, 5, 12, 28, 13, 37, 54, 54, 30, 56, 68, 114 — **computed**.
- ab ≥ least non-residue — **paper**.

## 3. Heuristic

- About 68% of u ≡ 5, 7 mod 17 is never covered; ξ₅ lies in no family class at all.
- Single-prime slices of X for p = 19..43 have positive measure.

## 4. Open

- ξ₅ at all levels for types B and ad (Pell-type orbits; ad has no congruence proof yet).
- An exact description of X (Track A).
- Per-prime existence (Track C): explicit infinite families of hard primes, a conditional theorem,
  a better density bound, the conjecture itself.

## 5. Claims I could not match to a Lean statement

1. STATUS (Parity.lean bullet): "Not yet linked: Type I witnesses (1, a, b, c) and famOK kinds 5–10."
   This looks stale. `witI_parity` and `entryOK_parity` (all nonzero kinds) are on main (Brief 12).
2. STATUS (Brief 9): at level 9, "α = 9 excluded by the I1/II3/I3 parity rules, now in Lean". The
   parity rules are in Lean, but no Lean theorem states the level-9 exclusion for ξ₅. It is still
   **computed + Lean lemma**, not Lean.
3. ROADMAP §5 says "every tree reason obeys this". `entryOK_parity` also needs 8 ∣ M and a reason
   of nonzero kind. (Kind 0 is the exclusion entry, so the claim is fine in substance.)
4. ROADMAP says the reformulation is for odd p. The Lean version holds for every prime, which is
   stronger and consistent.
5. 142,560 unit squares / 145,280 excluded classes: these are docstring arithmetic. The statement of
   `salez_892371480` uses "unit square or listed", and the 145,280 constant appears only in
   `card_not_ES_le`.
