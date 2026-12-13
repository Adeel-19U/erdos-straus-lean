# Optimality of the square exceptions

A separate Lean project (Mathlib, and [xapqrt/erdos-tracka](https://github.com/xapqrt/erdos-tracka)
for the polynomial obstruction). It is a separate project because the main one keeps to Lean
core and to the module format that the Palomar registry requires; erdos-tracka is not a module.
It requires the main package (the repository root) by path, for `Optimality/Bridge.lean`;
building it builds only the root files that `ErdosStraus.Tree` imports (the checkers and
`Mordell.lean`), not the large certificates.

`Optimality/Squares.lean` proves that none of these classes is solvable by polynomials (in
erdos-tracka's sense, following Elsholtz–Tao, Section 1 before Prop. 1.9; erdos-tracka defines
it for every class, the paper only for primitive ones):

* Mordell's six classes mod 840;
* the 10 squares of units among Ionascu–Wilson's 12 exceptions mod 1320 (not 721, 1201);
* the 30 squares of units among their 34 exceptions mod 9240 (not 2041, 2521, 3361, 5161);
* in general, every class that the square hypothesis `hsq` of a main theorem excludes
  (`no_poly_of_unit_square`, stated in the form of `hsq`), with corollaries
  `no_poly_hsq_2762760`, `no_poly_hsq_120120`, `no_poly_hsq_2042040`, `no_poly_hsq_38798760` and
  `no_poly_hsq_892371480`. The explicit lists above are instances checked class by class.

So the squares of units in each exception list cannot be removed by identities of this kind. The
non-square exceptions are not covered by this obstruction.

`Optimality/Limit.lean` proves the limit of the covering method
(`exists_prime_not_covered`, `infinite_primes_not_covered`): for any finite list of residue
classes, each solvable by polynomials (with any moduli), infinitely many primes lie in none of
them. The primes p ≡ 1 modulo the product of the moduli are the ones left over (Mathlib's
`Nat.exists_prime_gt_modEq_one`).

`not_covered_of_unit_square` (in `Optimality/Limit.lean`) proves the splitting form of the
square obstruction: no finite list of classes solvable by polynomials, with any moduli, covers
a class that is the square of a unit (the unit lift comes from Dirichlet's theorem in Mathlib).

`Optimality/Bridge.lean` proves that every reason the main project uses is such a class, for
the main project's own checkers (this project requires the root package by path, so `witOK`,
`famOK`, `famLinOK`, `entryOK`, `EXC` and `mordell` are imported, not restated):

* `solvable_of_witOK`: a Type I/II witness passing `witOK r M w`;
* `solvable_of_famOK`: an Elsholtz–Tao family passing `famOK M r x y z` (M > 0);
* `solvable_of_famLinOK`: an Elsholtz–Tao family passing the tree checker's `famLinOK M r w`
  (its defining congruences);
* `solvable_of_divisor`: a divisor q ≥ 2 of M and of r with q mod 840 outside `EXC`;
* `solvable_of_entryOK`: any entry the tree checker accepts, other than an exclusion.

The corollaries `Reason.not_covers_all_primes`, `Reason.infinite_primes_not_covered` and
`entryOK_infinite_primes_not_covered` say that no finite set of such certificates, at any
moduli, covers all primes. So no refinement of this method proves the conjecture.

`Optimality/PrimeConstraint.lean` proves a quadratic constraint that every solution for a prime
must satisfy (`prime_solution_constraint`): for an odd prime p and 4/p = 1/x + 1/y + 1/z, take
the two of x, y, z that p does not divide (Type I), or the two that it does, divided by p
(Type II); call them u and v. Then −uv is a quadratic non-residue mod p. This is the explicit
form of Corollary 1.3 of Bright and Loughran (*Brauer–Manin obstruction for Erdős–Straus
surfaces*, Bull. LMS 52 (2020)), going back to quadratic conditions of Yamamoto. Any proof of
the conjecture for all primes has to produce such a pair. The parameter lemmas are adapted
from erdos-tracka (MIT License), and the sign computation is `Optimality/Reciprocity.lean`.

`Optimality/Parity.lean` and `Optimality/NearSquare.lean` prove the parity rules of
`notes/frontier-theory.md` §3 (branch `research-notes`) for all seven Elsholtz–Tao
families, using Mathlib's Jacobi symbol and quadratic reciprocity. Let p ≠ 2 and let n be a
*near-square at p*: J(n | p) = −1, J(n | q) = 1 at the other odd primes q of the family's
modulus, and n ≡ 1 (mod 8) (not needed for II2). If n lies in a family class, then:

| family | conclusion | theorem (integer n) | theorem (class) |
|---|---|---|---|
| II1 | v_p(ab) odd | `II1_parity` | `II1_class`, `witII_parity` |
| I4 | v_p(ab) odd | `I4_parity` | `I4_class` |
| II2 | v_p(f) odd | `II2_parity` | `II2_class` |
| I1 | v_p(d) odd | `I1_parity` | `I1_class` |
| I2 | v_p(a) + v_p(c) + v_p(f) odd | `I2_parity` | `I2_class` |
| II3 | v_p(d) + v_p(e) odd | `II3_parity` | `II3_class` |
| I3 | v_p(d) odd and p ∤ f | `I3_parity` | `I3_class` |

The class versions take a *near-square class* R mod M (`NearSquareClass`: a non-residue at p and
the square of a unit modulo the prime-to-p part of M, the form of `hsq`) lying in a family class
whose modulus divides M. `witII_parity` is the rule for the tree's own Type II witnesses
(`witOK R M (2, a, b, e)`); there (e, 4ab) = 1 is derived, not assumed. Lemma A
(`dvd_of_solvable`): a class solvable by polynomials that contains a near-square class at p has
p in its modulus; `dvd_witness_modulus` is the case of a `witOK` witness. Since each parity
conclusion forces p into the modulus, the seven rules also give Lemma A for the seven families
without the polynomial obstruction, for near-squares n ≡ 1 (mod 8) (II2: any n). The rules fix
the parity of v_p of the product in the table, not of the modulus: for II1, I4, II2 and I2 that
is v_p of the modulus, but for I1 (modulus 4ad), II3 (4ade) and I3 (4cdf) the power of p in a
or c is not constrained. An `example` checks that the hypotheses are satisfiable:
the I2 class (154, 1, 2015), residue 833281 mod 1,241,240, is a near-square class at 13.
All these theorems use only the standard axioms (`#print axioms` at the end of
`NearSquare.lean`).

`Optimality/ParityTree.lean` connects the rules to every reason the tree checker accepts. For a
near-square class R mod M at an odd prime p with 8 | M (so R ≡ 1 mod 8 and gcd(R, M) = 1,
`NearSquareClass.mod_eight`, `NearSquareClass.coprime`):

* `witI_I4`, `witI_parity`: a Type I witness `(1, a, b, c)` passing `witOK R M` has c | a + b and
  is the I4 class (a, b, (a + b)/c); so v_p(ab) is odd.
* `famLinOK_I1` … `famLinOK_II3` (collected in `famLinOK_famConds`): a family of kind 5–10
  passing `famLinOK` (the main package's congruence check) gives the family's
  hypotheses (`FamConds`: kind 5 = I1, 6 = I2, 7 = I3, 8 = I4, 9 = II2, 10 = II3), the
  coprimality conditions being derived from gcd(R, M) = 1. Kind 3 (a divisor) never applies.
* `entryOK_parity`: every reason w of nonzero kind accepted by `entryOK M exc R w` has
  v_p(`w.parityPart`) odd, with `w.parityPart` | `w.ownModulus` | M; `entryOK_dvd_ownModulus`
  (p divides the reason's own modulus) is Lemma A for the tree. The parts are ab (Type I, II, I4),
  d (I1, I3), acf (I2), f (II2), de (II3).

`Optimality/FamLink.lean` (Brief 29) links the tree's encoding to `Xi5.Fam`: `Wit.toFam` is the
family class of a reason (kind 1 ↦ I4 (a, b, (a + b)/c), 2 ↦ II1, 5–10 ↦ I1, I2, I3, I4, II2, II3),
and `famLinOK_fam` (kinds 5–10), `witOK_fam` (kinds 1, 2), `entryOK_toFam` (every nonzero kind)
say that a reason accepted on a residue r prime to M puts r in a `Fam` class with positive
parameters and modulus dividing M. Corollaries: `entryOK_not_of_family` (a point ξ(u) in no family
class is covered by no reason), and `entryOK_not_xi_ab` / `entryOK_not_xi_inv_ab`: for
1 ≤ τ ≤ 7, no reason of type ab (kinds 1, 2, 8, and 6 with 17 ∤ f) covers a class agreeing with
ξ(τ) or ξ(τ⁻¹), at any modulus. `Xi5/TreeLink.lean` (Xi5 library, built by the xi5 workflow):
`entryOK_not_xi5`, `entryOK_not_xi7`: no reason of nonzero kind covers a class agreeing with ξ₅ or
ξ₇ at any modulus with v₁₇ ≤ 5.

`Optimality/Lineage.lean` uses this to explain a listed class: `not_covered_1801801` says that at
every modulus m | 2,042,040 no reason of nonzero kind accepted by `entryOK` covers 1801801 mod m
(the ξ₅ lineage of `notes/frontier-theory.md`), and `not_covered_2521` the same for 2521 mod m,
m | 14,280. The proof moves the reason's hypotheses to 1801801, applies the parity rule at 17
(1801801 ≡ 5 mod 17 is a non-residue, 1801801 ≡ 1 mod 120,120), so 17 divides the parity part,
and then checks the remaining finitely many parameters by `decide` (about one minute, 4.7 GB).
`Optimality/Witness.lean` states the conjecture for primes as a statement about witnesses, with
the main package's own `ES` and `witOK`:

* `ES_prime_iff_witness`: for every prime p, `ES p ↔ ∃ M w, 0 < M ∧ witOK (p % M) M w = true`.
  (←) is `witOK_sound`; (→) sorts a solution into Type I or Type II and turns the
  Elsholtz–Tao parameters (`typeI_params`, `typeII_params`) into a kind-1 witness `(1, a, b, c)`
  mod 4abc or a kind-2 witness `(2, a, b, e)` mod 4ab.
* `ES_prime_iff_witness_le`: the modulus can be taken with `M ≤ 2p³` (Type II: `4ab ≤ 4(p+1)/3`;
  Type I: `e ∣ 4a²d + 1` gives `min(a, b) ≤ p/2`, `max(a, b) ≤ p(min(a, b) + 1)`).
  `ES_prime_iff_witSearch` makes this a finite Boolean check per prime (`witSearch`; a proof of
  decidability, not a practical search).
* `conjecture_iff_witnesses`, `conjecture_iff_witSearch`: the conjecture for all n ≥ 2 holds iff
  every prime in Mordell's six classes mod 840 (all ≡ 1 mod 24, `EXC_mod24`) has a witness
  (via `reduction_to_primes`).

These are reformulations: they prove nothing about any prime that is not already known.

`Optimality/WitnessLower.lean` (Brief 19) bounds witnesses from below by the least quadratic
non-residue n₂(p):

* `witness_neg_ab_nonres`: for an odd prime p, every witness `(k, a, b, c)` passing
  `witOK (p % M) M` has −ab a non-residue mod p (the Bright–Loughran constraint of
  `PrimeConstraint.lean`, read off the witness: kind 2 needs p ∤ a, kind 1 needs p ∤ c, both
  forced by size).
* `witness_ab_nonres`, `witness_prime_nonres`: for p ≡ 1 (mod 4), ab is a non-residue, so some
  prime q | ab is one. `leastNonRes p` is n₂(p) (`leastNonRes_spec`, `leastNonRes_prime`), and
  `leastNonRes_le_witness` gives n₂(p) ≤ q ≤ ab ≤ M.
* `infinite_primes_witness_factor_ge N`: infinitely many primes p ≡ 1 (mod 840) (those
  ≡ 1 mod 840·N!, where every prime below N is a square) have, in every witness, a non-residue
  prime factor q ≥ N of ab. `no_uniform_witness_bound C`: infinitely many primes in Mordell's
  six classes have no witness with 0 < M ≤ C. Uses `Nat.exists_prime_gt_modEq_one` (primes
  ≡ 1 mod k, elementary), not Dirichlet's theorem.

`Optimality/GFamily.lean` (Brief 26) proves Theorem 1 of `notes/hard-primes.md` (branch
research-notes) for every prime ℓ ≥ 5 at once:

* `G_family_II`, `G_family_I`: for k ∈ {1, 2, 3, 6}, a·b = k·ℓ, e ∣ a + b, e ≡ −1 (mod 4k), every
  n ≡ 1 (mod 24) with n ≡ −e (mod ℓ) passes `witOK` with `(2, a, b, e)` at modulus 4ab, and every
  n ≡ 1 (mod 24) with n·e ≡ −1 (mod ℓ) passes with `(1, a, b, (a+b)/e)`; so `ES n`. The
  `…_of_coprime` forms need only gcd(ℓ, 4k) = 1. The note's gcd(e, 4ab) = 1 is not needed.
* `ES_neg_one`, `ES_neg_two`, `ES_neg_three`, `ES_neg_seven`: for c = 1, 2, 3, 7 and every prime
  ℓ with −c a non-residue mod ℓ (`¬ IsSquare (-c : ZMod ℓ)`), `ES n` for every n ≡ 1 (mod 24) with
  n ≡ −c (mod ℓ), with the note's explicit witnesses (`…_of_mod` give the witness and the
  congruence condition on ℓ). −3 and −7 use quadratic reciprocity (`isSquare_neg_prime_iff`).

`Optimality/GTable.lean` (Brief 48) proves the G column of the note's table (§4) for every prime
5 ≤ ℓ ≤ 61 (ℓ = 5, 7 added with the same definition):

* `G_table_ℓ`: for every r in the listed `Finset` and every n ≡ 1 (mod 24) with n ≡ r (mod ℓ),
  `ES n`. The witnesses (`gTable…`) are the note's, checked by `decide` against the hypotheses of
  `G_family_II_witOK_of_coprime` / `G_family_I_witOK_of_coprime` (`gEntryOK`, `gEntry_sound`).
* `gSet_eq_ℓ`: the listed set is exactly G_ℓ by its definition (`gSet`, enumerating all
  k ∈ {1, 2, 3, 6}, a·b = kℓ, e ∣ a + b, e ≡ −1 mod 4k), so no residue is missing or extra.

| ℓ | G_ℓ |
|---|---|
| 5 | 2, 3 |
| 7 | 3, 5, 6 |
| 11 | 7, 8, 10 |
| 13 | 6, 11 |
| 17 | 10, 11, 12, 14 |
| 19 | 8, 12, 14, 15, 18 |
| 23 | 11, 15, 20, 21, 22 |
| 29 | 14, 18, 19, 21, 26, 27 |
| 31 | 15, 22, 24, 29, 30 |
| 37 | 18, 22, 32, 35 |
| 41 | 26, 27, 30, 34, 35, 38 |
| 43 | 20, 28, 32, 39, 42 |
| 47 | 20, 23, 31, 40, 44, 45, 46 |
| 53 | 23, 26, 30, 35, 50, 51 |
| 59 | 39, 42, 44, 47, 52, 54, 55, 56, 58 |
| 61 | 26, 30, 38, 53, 54, 59 |

`Optimality/GGeneral.lean` (Brief 62) proves the same for **every** prime ℓ ≥ 5: `gEnum_ok` (every row of
`gEnum ℓ` passes `gEntryOK ℓ`; the Type I residue exists because ℓ ∤ e), `G_general` (r ∈ `gSet ℓ`,
n ≡ 1 mod 24, n ≡ r mod ℓ ⇒ `ES n`) and `G_general_witOK` (the witness itself).

`Density.lean` (a separate library, `Density`, which imports the main project) proves an
explicit density bound from `ES_salez7` (`card_not_ES_le`): for every X, at most
145,280 · (⌊X / 892,371,480⌋ + 1) integers 1 ≤ n ≤ X have no solution, where 145,280 = 142,560
squares of units mod 892,371,480 (bounded via the Chinese remainder theorem in
`Density/Count.lean`) plus 2,720 listed classes. Density zero is classical (Vaughan 1970); what
is new is only that this explicit bound is formally checked. Building it builds the main
project's certificate mod 892,371,480 too (a few minutes on two cores since Brief 38). It is not imported by
`Optimality` because the main project's `Poly` would clash with Mathlib's `Poly`
(`Mathlib.NumberTheory.Dioph`); `Density` imports only the small part of Mathlib it needs.

`Density/Zero.lean` (Brief 20, in the `Density` library) proves density zero
(`density_not_ES_zero`: #{n ≤ X : ¬ ES n} / X → 0) through one explicit family: if n ≡ 1 (mod 4)
and (n + 3)/4 has a divisor q ≡ 2 (mod 3), then (2, 1, q, 3) is a `witOK` witness mod 4q
(`witOK_family`). With the sieve inequality `card_not_ES_le_sieve` (for any finite set Q of primes
≡ 2 mod 3 with product P, at most φ(P)·((X + 3)/4 / P + 1) + 1 integers n ≤ X fail) and the
divergence of Σ 1/q over primes q ≡ 2 (mod 3) (`not_summable_prime_mod_three_eq_two`, derived from
Mathlib's L-series lower bound behind Dirichlet's theorem), ∏(1 − 1/q) → 0 gives o(X). It does not
need the certificate: `lake build Density.Zero` takes seconds after `lake exe cache get`.

```
cd optimality
lake exe cache get
lake build
```

## ξ₅ and ξ₇ at 17 (`Xi5/`, brief 8)

A separate library, not a default target: `lake build Xi5` (about 35 minutes in CI after Brief 53; see `notes/xi5-lean.md`). ξ(u) is the profinite point that is u at 17 and 1 at every
other prime.

* `Xi5.xi5_not_in_family`, `Xi5.xi7_not_in_family`: no family class of Elsholtz–Tao
  Prop. 1.9 (all seven families, `Xi5.Fam`) whose modulus m has v₁₇(m) ≤ 5 contains ξ₅ (or ξ₇).
* `Xi5.not_union_2521`, `Xi5.not_union_10921`: 2521 mod 14280 (n ≡ 5 mod 17) and
  10921 mod 14280 (n ≡ 7 mod 17) are not finite unions of family classes with v₁₇ ≤ 5.
* `Xi5.no_witness`: the main project's Type I/II witnesses (`witOK`) never pass on such a
  class at a modulus with v₁₇ ≤ 5.

The families are reduced to three cores (`Xi5/Reduce.lean`), each ruled out by a checker with a
soundness lemma (`Xi5/Cores.lean`), run by `decide +kernel` on generated chunks
(`scripts/xi5/gen.py`).

## The easy direction at 17 (`Xi5/LimitCert*.lean`, brief 23)

`notes/limit-set.md` Theorem 5.2, in Lean. Built by the default `lake build` (it imports only
`Xi5.Families`, not the Xi5 certificate chunks; about 15 s).

* `Xi5.LimitCert.easy_direction_17_11`: every n ≡ 1 (mod N₁₁ = 2⁴·3·5·7·13·1069) that is a
  non-residue mod 17 and a unit mod 11 lies in a family class (`Xi5.Fam`, positive parameters)
  whose modulus divides 17·11·N₁₁, unless n ≡ 5 or 7 (mod 17) and n ≡ 1 (mod 11).
* `Xi5.LimitCert.easy_direction_17_13`: the same with 13 and N₁₃ = 2⁴·3·7·11²·19·73·181
  (Theorem 5.2, second bullet).
* `Xi5.Fam.mem_iff_of_modEq`: membership depends only on n mod the class's modulus. So the
  statements for integers are the statements for profinite points ξ ≡ 1 (mod N).

The 78 + 94 certificate entries (`Xi5/LimitCertData.lean`, generated by
`scripts/xi5/gen_limit_cert.py` from `notes/limit-set-data/cert-17-*.txt` on research-notes) are
checked by `decide +kernel`, together with the covering of every pair (u, v). Easy direction
only: no point is shown to lie in X.

### U₁₁ = U₁₃ = ∅ (`Xi5/LimitCertSingle*.lean`, brief 28)

`notes/limit-set.md` Theorem 5.3, in Lean, with the generic `Xi5.LimitCert.mem_of_cert1` (one
prime p; the single-prime analogue of `mem_of_cert`).

* `Xi5.LimitCert.single_prime_11`: every n ≡ 1 (mod 13) that is a non-residue mod 11 lies in a
  family class (positive parameters) whose modulus divides 11·13.
* `Xi5.LimitCert.single_prime_13`: every n ≡ 1 (mod 3·11) that is a non-residue mod 13 lies in a
  family class whose modulus divides 13·3·11.

So every point ξ(u) (u a non-residue at 11 or 13, 1 at every other prime) is covered: no such point is in X.
(For u a square at p, ξ(u) is a square of a unit and lies in X by the square obstruction.) The 5 + 6 II2 entries (`Xi5/LimitCertSingleData.lean`, generated by
`scripts/xi5/gen_limit_cert.py --single` from `notes/limit-set-data/cert-single-11-13.txt`) are
checked by `decide +kernel`.

## 2 is hard at every prime ℓ ≥ 7 (`Xi5/TwoHard.lean`, brief 32)

For a prime ℓ, ξ_ℓ(τ) is the profinite point that is τ at ℓ and 1 at every other prime. The
type-ab reduction of `Xi5/ABAll.lean` (brief 17, written for ℓ = 17) is redone for a general
prime ℓ, and (★) of `notes/xi5-all-levels.md` §3 is checked once for τ = 2 by `decide +kernel`
(its only solutions with μ ∣ a + 2c have (a + 2c)/μ ∈ {3, 5}, and the reduction needs a multiple
of ℓ ≥ 7). Built by the default `lake build` (imports only `Xi5.ABAll`; a few seconds).

* `Xi5.two_not_in_abL`, `Xi5.two_inv_not_in_abL`: for every prime ℓ ≥ 7, no II1, I4, or I2 class
  with ℓ ∤ f (any modulus) contains an n that agrees with ξ_ℓ(2) (resp. ξ_ℓ(2⁻¹)) modulo the
  class's modulus.
* `Xi5.two_not_in_witness`, `Xi5.two_inv_not_in_witness`: for every prime ℓ ≥ 7 and every
  modulus M > 0, no Type I/II witness passes `witOK` on the class of such an n mod M.

About the covering method only: it does not say that any n fails to have a solution.

## 3, 5 and 13 are hard at every prime outside a short list (`Xi5/ThreeFiveHard.lean`, brief 36)

The same reduction (`abL_shape`, which now also records that Z = ℓ^t) for τ = 3, 5, 13. The bounds
of ABAll's `star_bounds` are generalised from τ ≤ 7 to τ ≤ 13 (`star_bounds13`: μ ≤ 7, k ≤ 4,
min(a, c) ≤ 4). `starZCheck` (`decide +kernel`) shows that every solution of (★) with μ ∣ a + τc
has Z = (a + τc)/μ in an explicit list, and each listed Z occurs (`star_sols3/5/13`):
τ = 3: {2, 5, 7, 10}; τ = 5: {2, 3, 6, 7, 8, 12}; τ = 13: {2, 5, 7, 8, 10, 14, 15, 18, 20, 28, 30,
40, 56}. `exCheck` then shows that the only primes with a power in the list are the exceptional
ones. Exceptional primes (ℓ = 2, ℓ ∣ τ, or ℓ^t a value of Z):

| τ | exceptional ℓ | theorem holds for |
|---|---|---|
| 2 (brief 32) | 2, 3, 5 | every prime ℓ ≥ 7 |
| 3 | 2, 3, 5, 7 | every prime ℓ ≥ 11 |
| 5 | 2, 3, 5, 7 | every prime ℓ ≥ 11 |
| 13 | 2, 5, 7, 13 | every prime ℓ ∉ {2, 5, 7, 13} (ℓ = 3 included) |

* `Xi5.three_not_in_abL`, `Xi5.three_inv_not_in_abL`, `five_…`, `thirteen_…`: no II1, I4, or I2
  class with ℓ ∤ f contains an n agreeing with ξ_ℓ(τ) (resp. ξ_ℓ(τ⁻¹)) modulo its modulus.
* `Xi5.three_not_in_witness`, `Xi5.three_inv_not_in_witness`, `five_…`, `thirteen_…`: no Type I/II
  witness passes `witOK` on the class of such an n mod M, for every M > 0.
* General form: `Xi5.tau_not_in_witness` etc. under `TauOK τ ℓ Zs E` (τ ≤ 13 and both checks).

"Exceptional" only means the reduction leaves a solution of (★) with Z a power of ℓ; it is not a
proof that ξ_ℓ(τ) lies in a witness class. About the covering method only.

## Every τ ≤ 13, and primes with large witnesses (`Xi5/PtsToPrimes.lean`, brief 37; `Xi5/HardResidues.lean`, brief 39)

**From points to primes (brief 37).** `NoWitnessAt ℓ τ` says that for every M > 0 no witness
passes `witOK` on the class mod M of any n agreeing with ξ_ℓ(τ) modulo M (`NoWitnessAtInv` for
ξ_ℓ(τ⁻¹)). `Xi5.infinite_primes_no_small_witness`: if ℓ is prime, ℓ ∤ τ, Q > 0, ℓ ∤ Q and
`NoWitnessAt ℓ τ`, then for every X there are infinitely many primes p ≡ τ (mod ℓ), p ≡ 1 (mod Q)
with `witOK (p % M) M w = false` for all 0 < M ≤ X and all w (proof: CRT + Dirichlet modulo
ℓ·Q·X!). The `_modulus` form says every witness that passes for p has modulus > X; `_inv` is the
same for primes with τp ≡ 1 (mod ℓ).

**All τ ≤ 13 (brief 39).** `starZCheck` and `exCheck` of brief 36 are run for every τ = 1, …, 13
(`decide +kernel`; `exCheck` now allows Z < 128, needed for τ = 11), with `divCheck` for the primes
dividing 4τ; `tauOK_of_checks` turns the checks into `TauOK τ ℓ Zs E` for every prime ℓ ∉ E. Each
listed Z occurs (`star_sols*`), so the Z-lists are exact; removing any prime from an exceptional
list makes a check fail (checked by `#eval`, not committed). The same lists serve ξ_ℓ(τ) and
ξ_ℓ(τ⁻¹). Exceptional ℓ: 2, the primes dividing τ, and the primes ℓ with a power ℓ^t (t ≥ 1) in
the Z-list.

| τ | Z-list (exact) | exceptional ℓ | theorems (ξ_ℓ(τ), ξ_ℓ(τ⁻¹): no witness class) |
|---|---|---|---|
| 1 ★ | 2 | 2 | `one_not_in_witness`, `one_inv_not_in_witness` |
| 2 | 3, 5 | 2, 3, 5 | `two_not_in_witness`, `two_inv_…` (brief 32) |
| 3 | 2, 5, 7, 10 | 2, 3, 5, 7 | `three_not_in_witness`, `three_inv_…` (brief 36) |
| 4 ★ | (empty) | 2 | `four_not_in_witness`, `four_inv_…` |
| 5 | 2, 3, 6, 7, 8, 12 | 2, 3, 5, 7 | `five_not_in_witness`, `five_inv_…` (brief 36) |
| 6 | 7, 13, 14, 26 | 2, 3, 7, 13 | `six_not_in_witness`, `six_inv_…` |
| 7 | 2, 5, 10, 11, 15, 18, 22, 23, 30, 44 | 2, 5, 7, 11, 23 | `seven_not_in_witness`, `seven_inv_…` |
| 8 | 3, 5, 11, 19 | 2, 3, 5, 11, 19 | `eight_not_in_witness`, `eight_inv_…` |
| 9 ★ | 2, 10, 14, 30 | 2, 3 | `nine_not_in_witness`, `nine_inv_…` |
| 10 | 7, 11, 17, 21, 23, 33, 63 | 2, 5, 7, 11, 17, 23 | `ten_not_in_witness`, `ten_inv_…` |
| 11 | 2, 3, 6, 12, 13, 14, 15, 17, 23, 26, 34, 47, 58, 69, 102 | 2, 3, 11, 13, 17, 23, 47 | `eleven_not_in_witness`, `eleven_inv_…` |
| 12 | 5, 7, 17, 19 | 2, 3, 5, 7, 17, 19 | `twelve_not_in_witness`, `twelve_inv_…` |
| 13 | 2, 5, 7, 8, 10, 14, 15, 18, 20, 28, 30, 40, 56 | 2, 5, 7, 13 | `thirteen_not_in_witness`, `thirteen_inv_…` (brief 36) |

★: the Z-list has no power of an odd prime (none at all for τ = 4), so the point is hard at every
prime not dividing 2τ. For τ = 1, 4, 9 the points are squares of units at ℓ, so this agrees with the
square obstruction (`Limit.lean`). Every Z-list is finite, so **every τ ≤ 13 is hard at every prime
above a small bound** (the largest exceptional prime is 47, for τ = 11), and **no τ ≤ 13 is covered
at infinitely many ℓ**. At the exceptional ℓ brief 39 claims nothing either way: there the reduction
leaves a (★) solution, which is not a proof that ξ_ℓ(τ) lies in a witness class. For ℓ ≥ 5 brief 43
(next section) shows every exceptional point is in fact covered.

**Primes.** `TauOK.infinite_primes` (and `_modulus`, `_inv`, `'` for Q = 1) apply brief 37 to every
τ above; named for τ = 3, 5, 13: `Xi5.three_infinite_primes_no_small_witness` (every prime ℓ ≥ 11,
every X, every Q > 0 prime to ℓ: infinitely many primes p ≡ 3 (mod ℓ), p ≡ 1 (mod Q) have no
witness of modulus ≤ X), `three_infinite_primes_no_small_witness_modulus`,
`three_infinite_primes_no_small_witness'` (Q = 1), `three_inv_infinite_primes_no_small_witness`
(3p ≡ 1 mod ℓ); the same for `five_` (ℓ ≥ 11) and `thirteen_` (ℓ ∉ {2, 5, 7, 13}).
These primes may still have larger witnesses (`ES_prime_iff_witness`). About the covering method
only: nothing here says that any n fails to have a solution.

## The exceptional pairs are covered: the τ ≤ 13 picture is exact for ℓ ≥ 5 (`Xi5/ExcSmall.lean`, brief 43)

For 1 ≤ τ ≤ 13 and primes ℓ ≥ 5 with ℓ ∤ τ, brief 39's lists leave 26 exceptional pairs (τ, ℓ)
(`Xi5.excPairs`), so 52 points ξ_ℓ(τ), ξ_ℓ(τ⁻¹). Brief 47 found an explicit II1 or I4 witness
for each (`notes/consistency.md` §3 on `research-notes`). Here each is checked by `decide +kernel`.

* `Xi5.exc_covered`: for each of the 52 rows of `Xi5.excRows` and **every** n agreeing with the
  row's point modulo the witness's modulus, `witOK (n % M) M w = true` (so `ES n` for n > 0, by
  `witOK_sound`).
* `Xi5.exc_not_noWitnessAt`, `Xi5.exc_not_noWitnessAtInv`: ¬ `NoWitnessAt ℓ τ` and
  ¬ `NoWitnessAtInv ℓ τ` for every pair in `excPairs`.
* `Xi5.hard_iff_not_exc`, `Xi5.hard_inv_iff_not_exc`: for 1 ≤ τ ≤ 13 and every prime ℓ ≥ 5 with
  ℓ ∤ τ, `NoWitnessAt ℓ τ ↔ (τ, ℓ) ∉ excPairs`, and the same for ξ_ℓ(τ⁻¹). Brief 39 gives one
  direction, the table the other.

Witnesses in `witOK` form: II (a, b, e) is n ≡ −e (mod 4ab) with e ∣ a + b; I (a, b, c) is
4abc ∣ n(a + b) + c (the note's I(a, b, e), ne ≡ −1 mod 4ab, is I (a, b, (a + b)/e)). The residue
is the point's class modulo the witness's modulus M.

| τ | ℓ | ξ_ℓ(τ): witness, modulus, residue | ξ_ℓ(τ⁻¹): witness, modulus, residue |
|---|---|---|---|
| 2 | 5 | II (1, 5, 3), 20, 17 | I (1, 5, 2), 40, 33 |
| 3 | 5 | I (1, 5, 2), 40, 33 | II (1, 5, 3), 20, 17 |
| 3 | 7 | II (1, 21, 11), 84, 73 | I (1, 21, 2), 168, 145 |
| 5 | 7 | I (1, 21, 2), 168, 145 | II (1, 21, 11), 84, 73 |
| 6 | 7 | II (1, 14, 15), 56, 41 | II (1, 14, 15), 56, 41 |
| 6 | 13 | II (1, 13, 7), 52, 45 | I (1, 13, 2), 104, 89 |
| 7 | 5 | II (1, 5, 3), 20, 17 | I (1, 5, 2), 40, 33 |
| 7 | 11 | I (1, 11, 4), 176, 161 | II (1, 11, 3), 44, 41 |
| 7 | 23 | II (2, 115, 39), 920, 881 | I (2, 115, 3), 2760, 1321 |
| 8 | 5 | I (1, 5, 2), 40, 33 | II (1, 5, 3), 20, 17 |
| 8 | 11 | II (1, 11, 3), 44, 41 | I (1, 11, 4), 176, 161 |
| 8 | 19 | I (2, 19, 3), 456, 217 | II (2, 19, 7), 152, 145 |
| 10 | 7 | II (1, 21, 11), 84, 73 | I (1, 21, 2), 168, 145 |
| 10 | 11 | II (1, 22, 23), 88, 65 | II (1, 22, 23), 88, 65 |
| 10 | 17 | II (1, 34, 7), 136, 129 | I (1, 34, 5), 680, 641 |
| 10 | 23 | I (2, 115, 3), 2760, 1321 | II (2, 115, 39), 920, 881 |
| 11 | 13 | I (1, 13, 2), 104, 89 | II (1, 13, 7), 52, 45 |
| 11 | 17 | I (1, 17, 6), 408, 385 | II (1, 17, 3), 68, 65 |
| 11 | 23 | II (1, 69, 35), 276, 241 | I (1, 69, 2), 552, 481 |
| 11 | 47 | II (3, 329, 83), 3948, 3865 | I (3, 329, 4), 15792, 10417 |
| 12 | 5 | II (1, 5, 3), 20, 17 | I (1, 5, 2), 40, 33 |
| 12 | 7 | I (1, 21, 2), 168, 145 | II (1, 21, 11), 84, 73 |
| 12 | 17 | I (1, 34, 5), 680, 641 | II (1, 34, 7), 136, 129 |
| 12 | 19 | II (2, 19, 7), 152, 145 | I (2, 19, 3), 456, 217 |
| 13 | 5 | I (1, 5, 2), 40, 33 | II (1, 5, 3), 20, 17 |
| 13 | 7 | II (1, 14, 15), 56, 41 | II (1, 14, 15), 56, 41 |

ℓ = 2 and 3 are not covered here (`TauOK` needs ℓ ∤ 4τ; at ℓ = 3 brief 47 found the exceptional
τ = 2, 5, 8, 11 covered by II (1, 6, 7) [computed]). About the covering method only.

ℓ = 2 and 3 are not covered here (`TauOK` needs ℓ ∤ 4τ). Brief 47 found [computed] that at ℓ = 3 the
exceptional τ = 2, 5, 8, 11 are covered by II (1, 6, 7); brief 62 (`Xi5/SmallPrimes.lean`, below) now
proves ℓ = 2 and 3 exactly, for every τ [Lean]. About the covering method only.
## Every τ is hard at every large prime (`Xi5/TauGeneral.lean`, brief 45)

`star_bounds13` only covers τ ≤ 13. `Xi5.star_Z_le` bounds (★) for **every** τ, by hand: every
solution has a ≤ τ (`star_a_le`), c ≤ a(μ + b) (`star_c_le`) and, if 2a ≤ c, b ≤ 3μ (`star_b_le`),
so a + τc = Zμ gives **Z ≤ τ(4τ + 1)** (`tauBound τ`). A prime ℓ > τ(4τ + 1) divides neither 4 nor τ
and is too large to have a power in the Z-list, so `abL_shape` applies with no finite check.

* `Xi5.tau_hard_large` (τ ≥ 1, ℓ prime, ℓ > τ(4τ + 1)): `NoWitnessAt ℓ τ ∧ NoWitnessAtInv ℓ τ`;
  also `noWitnessAt_large`, `noWitnessAtInv_large`, `tau_large_not_in_witness`,
  `tau_large_inv_not_in_witness`, and for family classes `tau_large_not_in_abL`,
  `tau_large_inv_not_in_abL`.
* Brief 37 for every τ: `Xi5.tau_infinite_primes_no_small_witness` (every τ ≥ 1, every prime
  ℓ > τ(4τ + 1), every X, every Q > 0 prime to ℓ: infinitely many primes p ≡ τ (mod ℓ),
  p ≡ 1 (mod Q) have no witness of modulus ≤ X), `_modulus`, `'` (Q = 1) and
  `tau_inv_infinite_primes_no_small_witness` (τp ≡ 1 mod ℓ).

The bound is not sharp: for τ ≤ 13 the exact exceptional lists above end at 47 (bound: 689 for
τ = 13), and brief 46's computed Z-lists (τ ≤ 200, research-notes) have largest exceptional ℓ about
τ²/4. Below τ(4τ + 1) these theorems claim nothing; the exact lists for τ ≤ 13 are brief 39's, the
threshold is lowered to (τ + 1)(3τ + 1)/4 by brief 59 and the lists are exact for τ ≤ 100 by brief 58
(both below).
Covering method only, as above.
## Only non-residues are exceptional (`Xi5/NonRes.lean`, `Xi5/NonResWitness.lean`, brief 55)

## Only non-residues are exceptional (`Xi5/NonRes.lean`, `Xi5/NonResWitness.lean`, brief 55)

For every τ: if (★) has a solution with Z = ℓ^t (ℓ an odd prime, t ≥ 1), then t is odd and τ is a
quadratic non-residue mod ℓ (so ℓ ∤ τ). Proof by Jacobi symbols, no bounds and no `decide`: with
e = 4kab − 1 one has c·e = a + bZ and e ≡ −1 (mod 4ab), so J(Z | e) = −1 for every solution
(`Xi5.star_jacobi_Z`); for Z = ℓ^t reciprocity turns this into the statement.

* `Xi5.star_nonres` (J(τ | ℓ) = −1 and t odd), `Xi5.star_not_square`, `Xi5.star_false_of_sq` (the
  hypothesis of `abL_shape` when τ is a square mod ℓ).
* `Xi5.sq_not_in_abL`, `Xi5.sq_inv_not_in_abL`, `Xi5.sq_not_in_witness`,
  `Xi5.sq_inv_not_in_witness`: for every τ and every odd prime ℓ ∤ τ with τ a square mod ℓ,
  ξ_ℓ(τ) and ξ_ℓ(τ⁻¹) lie in no type-ab class and no witness class; `Xi5.square_not_in_witness`
  for τ = s². This agrees with the classical square obstruction (ξ_ℓ(τ) is then a square of a
  unit); it is reached here through the (★) route. Covering method only.

## ℓ = 2 and ℓ = 3 (`Xi5/SmallPrimes.lean`, brief 62)

For every τ (not only τ ≤ 13): ξ₃(τ) and ξ₃(τ⁻¹) (3 ∤ τ) lie in no witness class iff τ ≡ 1 (mod 3)
(`three_iff`, `three_inv_iff`); ξ₂(τ), ξ₂(τ⁻¹) (τ odd) iff τ ≡ 1 (mod 8) (`two_iff`, `two_inv_iff`).
Covered side: explicit witnesses `(2, 1, 6, 7)` mod 24, `(2, 1, 1, 1)` mod 4, `(2, 1, 2, 3)` mod 8.
Square side: `noWitnessAt_of_sqrt` (a square of a unit mod M is not solvable by polynomials,
`Squares.lean`, while a witness class is, `Bridge.lean`), with square roots modulo every power from
Mathlib's Hensel lemma (`sqrt_pow_odd`, `sqrt_pow_two`). By-product: `square_hard_odd`, every non-zero
square τ mod an odd prime ℓ is hard at ℓ. `small_tau_two_three` lists τ ≤ 13.

## The sharp bound for (★) (`Xi5/SharpBound.lean`, brief 59)

With j = 4μka − τ ≥ 1 and D = jb − μ ≥ 1, every solution of (★) has c·D = a(μ + b) (`star_jD`), and a
four-case analysis (j ≤ μ; j > μ with μ ≥ 2; μ = 1 with j = 2 or j ≥ 3) gives

* `Xi5.star_sharp`: 4(a + τc) ≤ μ(τ + 1)(3τ + 1), so **4Z ≤ (τ + 1)(3τ + 1)** (`star_Z_sharp`).
  Attained for every τ ≡ 3 (mod 4) by (μ, k, a, b, c) = (1, 1, s, 2, 3s), τ = 4s − 1
  (`star_sharp_attained`): this is the exact maximum of the Z-list for those τ.
* `Xi5.star_sharp_ne3`: if τ ≢ 3 (mod 4), 4(a + τc) ≤ μ(τ + 2)(2τ + 1); attained for τ ≡ 2 (mod 4)
  by (1, 1, s, 1, 2s), τ = 4s − 2 (`star_sharp_ne3_attained`).
* `Xi5.tau_hard_sharp` (τ ≥ 1, ℓ prime, 4ℓ > (τ + 1)(3τ + 1)): `NoWitnessAt ℓ τ ∧ NoWitnessAtInv ℓ τ`,
  and Brief 37's corollaries `tau_infinite_primes_no_small_witness_sharp`, `tau_inv_…_sharp`.
  The threshold drops from τ(4τ + 1) ≈ 4τ² to (τ + 1)(3τ + 1)/4 ≈ 3τ²/4.
* `Xi5.hard_of_starFree`: the chain (★) → family classes → witnesses for any hypothesis
  `StarFree τ ℓ` (no solution has Z a power of ℓ), so a later bound on prime-power Z plugs in directly.

The largest *prime power* in the Z-list is smaller: see the next section.

## The exceptional-prime bound (`Xi5/ExcBound.lean`, brief 63)

notes/sharp-bound.md Thm 3 (research-notes), now in Lean for every τ ≥ 3 with no finite check:

For every τ (not only τ ≤ 13): ξ₃(τ) and ξ₃(τ⁻¹) (3 ∤ τ) lie in no witness class iff τ ≡ 1 (mod 3)
(`three_iff`, `three_inv_iff`); ξ₂(τ), ξ₂(τ⁻¹) (τ odd) iff τ ≡ 1 (mod 8) (`two_iff`, `two_inv_iff`).
Covered side: explicit witnesses `(2, 1, 6, 7)` mod 24, `(2, 1, 1, 1)` mod 4, `(2, 1, 2, 3)` mod 8.
Square side: `noWitnessAt_of_sqrt` (a square of a unit mod M is not solvable by polynomials,
`Squares.lean`, while a witness class is, `Bridge.lean`), with square roots modulo every power from
Mathlib's Hensel lemma (`sqrt_pow_odd`, `sqrt_pow_two`). By-product: `square_hard_odd`, every non-zero
square τ mod an odd prime ℓ is hard at ℓ. `small_tau_two_three` lists τ ≤ 13.

## The sharp bound for (★) (`Xi5/SharpBound.lean`, brief 59)

With j = 4μka − τ ≥ 1 and D = jb − μ ≥ 1, every solution of (★) has c·D = a(μ + b) (`star_jD`), and a
four-case analysis (j ≤ μ; j > μ with μ ≥ 2; μ = 1 with j = 2 or j ≥ 3) gives

* `Xi5.star_sharp`: 4(a + τc) ≤ μ(τ + 1)(3τ + 1), so **4Z ≤ (τ + 1)(3τ + 1)** (`star_Z_sharp`).
  Attained for every τ ≡ 3 (mod 4) by (μ, k, a, b, c) = (1, 1, s, 2, 3s), τ = 4s − 1
  (`star_sharp_attained`): this is the exact maximum of the Z-list for those τ.
* `Xi5.star_sharp_ne3`: if τ ≢ 3 (mod 4), 4(a + τc) ≤ μ(τ + 2)(2τ + 1); attained for τ ≡ 2 (mod 4)
  by (1, 1, s, 1, 2s), τ = 4s − 2 (`star_sharp_ne3_attained`).
* `Xi5.tau_hard_sharp` (τ ≥ 1, ℓ prime, 4ℓ > (τ + 1)(3τ + 1)): `NoWitnessAt ℓ τ ∧ NoWitnessAtInv ℓ τ`,
  and Brief 37's corollaries `tau_infinite_primes_no_small_witness_sharp`, `tau_inv_…_sharp`.
  The threshold drops from τ(4τ + 1) ≈ 4τ² to (τ + 1)(3τ + 1)/4 ≈ 3τ²/4.
* `Xi5.hard_of_starFree`: the chain (★) → family classes → witnesses for any hypothesis
  `StarFree τ ℓ` (no solution has Z a power of ℓ), so a later bound on prime-power Z plugs in directly.

The largest *prime power* in the Z-list is smaller, (τ² + 6τ + 1)/4 for τ ≡ 3 (mod 4) (paper proof for
odd Z prime to a in `notes/sharp-bound.md` on research-notes; not in Lean).

## Exact Z-lists and exceptional primes for every τ ≤ 100 (`Xi5/ZLists*.lean`, brief 58)

`Xi5/ZLists.lean` gives a search box for (★) valid for **every** τ: every solution has
a·(4μk − 2μ − 1) ≤ τ (`star_a_mul_le`), so 2μ ≤ τ + 1, 4k ≤ τ + 3, a ≤ τ/(4μk − 2μ − 1), and
b ≤ μ(1 + 2a) (`b_bound`); c is then determined. `starZCheckG τ Zs` runs through this box (8,850
cases for τ = 60, 110,982 for τ = 200) and `star_Z_memG` proves it sound for every τ. Prime powers
in the list are handled by a certificate per Z (`exCheckC`: a prime base in E, or two coprime
divisors ≥ 2), primes dividing 4τ by `divCheckG`. `TauOKG τ ℓ Zs E` is the generic `TauOK`.

`Xi5/ZListsTable.lean`: the table `zTable` (rows τ = 1..100 from brief 46's
`notes/zlists-data/zlists.txt`, research-notes) passes every check (`decide +kernel`, in
`Xi5/ZListsData1..5.lean`, each file under 30 s locally). For 1 ≤ τ ≤ 100, with `zZs τ`, `zExc τ`
the lists of row τ:

* `Xi5.zlists_hard`: for every prime ℓ ∉ zExc τ, ℓ ∤ 4τ and `NoWitnessAt ℓ τ ∧ NoWitnessAtInv ℓ τ`;
  in brief 39's form `zlists_not_in_witness`, `zlists_inv_not_in_witness`;
* brief 37: `zlists_infinite_primes`, `zlists_inv_infinite_primes`;
* exactness: `zlists_zs_iff` (Z ∈ zZs τ ↔ some solution of (★) has value Z) and `zlists_exc_iff`
  (for a prime ℓ: ℓ ∈ zExc τ ↔ ℓ ∣ 4τ ∨ some solution has Z = ℓ^t, t ≥ 1);
* `zZs_brief39`: the Z-lists of rows τ ≤ 13 agree with briefs 32, 36 and 39 (`Zs1`…`Zs13`, and [3, 5]
  for τ = 2); `zExc_brief39`: the exceptional lists agree with brief 39's `Exc1`, `Exc4`, `Exc6`…`Exc12`.
  τ = 2, 3, 5, 13 have no named exceptional list in Lean (briefs 32, 36 state them inside the
  theorems); their rows ({2, 3, 5}, {2, 3, 5, 7}, {2, 3, 5, 7}, {2, 5, 7, 13}) match the tables above
  (checked by reading, not by a theorem).

So for τ ≤ 100 the exceptional lists are exactly the primes where `abL_shape` does not apply; at
those primes nothing is claimed. Extending the table is data only (rows from `zlists.txt`); the
box grows like τ⁴ in total (about 7.2·10⁶ cases for all τ ≤ 200, roughly 12 minutes of kernel time).
Covering method only, as above.
* `Xi5.star_exc_bound`: if (★) holds with **Z odd, gcd(a, Z) = 1 and τ ≥ 3, then 4Z ≤ τ² + 6τ + 1**.
  The arithmetic step is `star_mg`: gcd(a, Z) = 1 gives a ∣ μD, μD = am, and m(jc − a) = μ²(j + 1).
  Then j = 1, μ ≤ 2 use g = jc − a ∣ 2μ² and parity; μ = 1, j ≥ 2 uses g ≤ j + 1 (this replaces the
  note's τ ≥ 7 restriction); the other cases use size alone (`exc_case_j1_big`, `exc_case_mu2`).
  τ = 2 is a real exception ((1, 1, 1, 1, 2), Z = 5).
* `Xi5.star_exc_attained`: equality for τ = 4s − 1 at (1, 1, s, 2s + 1, s + 1), Z = 4s² + τ odd and prime to s.
* `Xi5.tau_hard_exc` (τ ≥ 3, ℓ prime, 4ℓ > τ² + 6τ + 1): `NoWitnessAt ℓ τ ∧ NoWitnessAtInv ℓ τ`, with
  Brief 37's corollaries `tau_infinite_primes_no_small_witness_exc`, `tau_inv_…_exc`. The threshold
  drops from (τ + 1)(3τ + 1)/4 ≈ 3τ²/4 to (τ² + 6τ + 1)/4 ≈ τ²/4, and is attained whenever τ ≡ 3 (mod 4)
  and (τ² + 6τ + 1)/4 is prime (that prime is then exceptional for τ).

## (H_e) and the half-dimensional sieve: conditional statements (`Optimality/CondHe.lean`, brief 56; `Optimality/HalfSieve.lean`, brief 61)

Notation of `Optimality/CondFamilies.lean`: `CondII e a n` is 4 ∣ n + e, a ∣ N = (n + e)/4 and N/a has a
divisor d with e ∣ a + d; `CondI e a n` the same with N = (e·n + 1)/4.

* `HypHe B` (an explicit `Prop`, not an axiom): every prime p with p mod 840 in Mordell's six classes has
  some 0 < e ≤ B p with `CondII e 1 p` or `CondI e 1 p`, i.e. (p + e)/4 or (ep + 1)/4 has a divisor
  ≡ −1 (mod e). `conjecture_of_hypHe`: `HypHe B → ErdosStrausConjecture` for **every** B : ℕ → ℕ (brief 31's
  target is B p = (log p)^C). `conjecture_iff_hypHeAny`: with no bound on e and a free (`HypHeAny`), the
  statement is equivalent to the conjecture; so the bound on e (and a = 1) is the whole content of (H_e).
  `hypHe_mod4`: every e in such a condition is ≡ 3 (mod 4). Not proved: conjecture ⇒ `HypHe1Any` (a = 1, e
  unbounded).
* `HalfSieve.lemmaA`: for e ≡ 3 (mod 4), n > 0 with every prime factor q of n having J(q | e) = 1
  (`AllR e n`), no a, b ∣ n have e ∣ a + b. Hence `noKind2_of_allR`, `noKind1_of_allR`: no kind-2 (resp.
  kind-1) witness using e, at any modulus. `lemmaB`: J(n | e) = (−1)^{Ω_P(n)} for n > 0 prime to e.
* `HalfSieve.theorem1`, `theorem2`: for e ≡ 3 (mod 4), **assuming** `SieveKind2 e` (resp. `SieveKind1 e`),
  an explicit `Prop` saying that ≫ x/(log x)^{3/2} hard primes p ≤ x have `AllR e ((p + e)/4)` (resp.
  `AllR e ((ep + 1)/4)`), the same lower bound holds for hard primes with no kind-2 (resp. kind-1) witness
  using e, and there are infinitely many. The sieve bound itself (half-dimensional sieve with
  Bombieri–Vinogradov, brief 57) is paper only; in Lean these theorems are the step from it, one kind at
  a time. Two kinds at once, or several e, need Schinzel's H (`prop3`, brief 33).

Neither file proves anything unconditional about the conjecture beyond the reformulations.
## Lemma 1 and Theorem 2 of Brief 64: where (★) is not silent, the point is covered (`Xi5/NonSq.lean`, brief 67)

(★) is 4μk·abc = μa + μc + ab + τbc with a + τc = μZ; `StarZL τ Z` says Z is such a value (same body
as `StarZ` in `ZLists.lean`).

* `Xi5.starZL_iff` (**Lemma 1**): `StarZL τ Z` ⟺ there are a, c, d ≥ 1 with d ∣ a + c, Z ∣ a + τc and
  4ac ∣ Z + d. The maps are μ = (a + τc)/Z, k = (Z + d)/(4ac), b = (a + c)/d (`star_of_div`) and
  d = 4kac − Z (`div_of_star`, which also gives Z < 4kac).
* `Xi5.star_covered`: for every solution with Z = ℓ^t (ℓ prime, t ≥ 1) and **ℓ ∤ 4abc**, both
  ξ_ℓ(τ) and ξ_ℓ(τ⁻¹) lie in witness classes: ¬`NoWitnessAt ℓ τ` and ¬`NoWitnessAtInv ℓ τ`. The
  witnesses are explicit: Type II (2, a, Zb, 4abk − 1) at modulus 4abZ (`star_witOK`; note
  c·(4abk − 1) = a + Zb) and Type I (1, a, Zb, c) at modulus 4abcZ (`star_witOK_inv`; a + Zb + c = 4abck).
  So `hard_of_starFree` is exact, solution by solution, except at solutions with ℓ ∣ 4abc.
* `Xi5.nonsq_classA` (**Theorem 2**): if τ ≡ 2, 3 (mod 4), τ ≡ 5 (mod 8) or τ ≡ 8, 12 (mod 16), there is
  a prime ℓ with `ExcCovered τ ℓ`: ℓ odd, ℓ ≤ 2τ + 1, ℓ ∤ τ, `StarZL τ ℓ`, ¬`StarFree τ ℓ`,
  ¬`NoWitnessAt ℓ τ` and ¬`NoWitnessAtInv ℓ τ`. The prime is a factor ≡ 3 (mod 4) of τ + 1 (or of
  (τ + 1)/2), resp. ≡ 5, 7 (mod 8) of 2τ + 1 or τ/2 + 1, found with the quadratic characters χ₄ and
  χ₈' (`exists_prime_dvd_neg_one`); pairs (a, c) = (1, 1), (1, 2), (2, 1).

Not in Lean: the remaining classes τ ≡ 1 (mod 8), 4 (mod 16), 0 (mod 16) (open; Brief 68), and the
covering conclusion at solutions with ℓ ∣ 4abc (none occur in Theorem 2). Covering method only, not
the conjecture.
