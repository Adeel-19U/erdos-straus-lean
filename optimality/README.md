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

`Optimality/WitnessLowerGR.lean` (Brief 86) turns lower bounds for n₂(p) into witness lower bounds
for hard primes:

* `exc_iff_leastNonRes`: for a prime p ≡ 1 (mod 4), p mod 840 is in Mordell's six classes iff
  n₂(p) ≥ 11 (2, 3, 5, 7 all squares mod p).
* `HypN2 f` (an explicit `Prop`, not an axiom): for every X some prime p > X, p ≡ 1 (mod 4), has
  n₂(p) ≥ f(p). `hard_witness_lower_of_hypN2`, `hard_modulus_lower_of_hypN2`: if `HypN2 f` holds and
  f ≥ 11 eventually, infinitely many hard primes have every witness with a non-residue prime q | ab,
  f(p) ≤ q ≤ ab ≤ M.
* The shapes `HypN2Log c` (n₂ ≥ c log p), `HypN2GR c` (c log p log log log p) and `HypN2Mont c`
  (c log p log log p), each for primes p ≡ 1 (mod 4), with consequences `hard_witness_lower_log`,
  `hard_witness_lower_GR`, `hard_witness_lower_Mont`. That these hypotheses hold (Linnik /
  Fridlender–Salié for `HypN2Log` with c < 1/5 unconditionally; Montgomery under GRH for `HypN2Mont`;
  Graham–Ringrose for `HypN2GR` expected but not checked) is the paper part of Brief 86 (`notes/witness-lower-gr.md`, research-notes), **not** proved in Lean.

`Optimality/PaleyBridge.lean` (Brief 95) bridges a third-party theorem as a **hypothesis**:

* `PaleyManySquaresThirdParty` is, verbatim, the statement of `Paley.many_squares_unconditional` from
  github.com/amrehan/paley-nonresidue (commit 8f9ddd8; Lean 4.33.1, Mathlib 0df444a): for every X a prime
  p > X, p ≡ 1 (mod 8), with every 1 ≤ n ≤ (log p · log log p)/8 a square mod p. `ManySquares c` is the
  same with c in place of 1/8.
* `manySquares_of_paleyThirdParty`, `hypN2Mont_of_manySquares` (`ManySquares c → HypN2Mont c`),
  `hard_witness_lower_of_manySquares` and `hard_witness_lower_of_paleyThirdParty`: if that theorem holds,
  infinitely many hard primes have every witness with ab ≥ (1/8) log p log log p and M ≥ the same.
* **Status of the hypothesis, plainly:** it is proved in a third-party Lean development that we do not
  build (it needs about 110 GB of disk; we have not built or checked it), and that development rests on
  L. Alpöge's Lean proof of GRH for Dirichlet L-functions (leanprover-community/riemann-hypothesis),
  which is machine-checked but **not refereed**. Nothing in this repository proves the hypothesis, and
  no theorem here is unconditional because of it.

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
* `G_tables` (Brief 78): the conjunction of all 32 statements above, proved by listing them. It is
  the one table theorem in the audit list.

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

A separate library, not a default target: `lake build Xi5` (about an hour on two cores at
level 5; see `notes/xi5-lean.md` on the `research-notes` branch). ξ(u) is the profinite point that is u at 17 and 1 at every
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

## The hard side: which points ξ_ℓ(τ) lie in a witness class (`Xi5/`, briefs 32–63)

One section for the whole hard side (consolidated in Brief 72; the per-brief sections are gone,
every theorem name and statement is unchanged). For a prime ℓ, ξ_ℓ(τ) is the profinite point that
is τ at ℓ and 1 at every other prime; ξ_ℓ(τ⁻¹) likewise. `NoWitnessAt ℓ τ` says that for every
M > 0 no Type I/II witness passes `witOK` on the class mod M of any n agreeing with ξ_ℓ(τ) modulo M
("τ is hard at ℓ"; `NoWitnessAtInv` for ξ_ℓ(τ⁻¹)). Everything here is about the covering method
(the size of witnesses): nothing says that any n fails to have a solution, and at an *exceptional*
prime nothing is claimed either way unless stated. All of it is in the default `lake build`.

**The method.** A witness class through ξ_ℓ(τ) is a type-ab family class at ℓ (II1 or I4;
`no_witness_of_II1_I4`); `abL_shape` (`TwoHard.lean`, any τ, any prime ℓ ∤ 4τ) reduces such a class
to a solution of

  (★) 4μk·abc = μa + μc + ab + τbc, with a + τc = Z·μ and Z = ℓ^t, t ≥ 1.

So τ is hard at ℓ unless some solution of (★) has Z a power of ℓ (or ℓ ∣ 4τ). The Z-list of τ is the
set of values Z; the exceptional primes E(τ) are 2, the primes dividing τ, and the primes with a power
in the Z-list. `hard_of_starFree` turns any proof that no Z is a power of ℓ into hardness.

**From points to primes** (`PtsToPrimes.lean`). `infinite_primes_no_small_witness`: if ℓ is prime,
ℓ ∤ τ, Q > 0, ℓ ∤ Q and `NoWitnessAt ℓ τ`, then for every X infinitely many primes p ≡ τ (mod ℓ),
p ≡ 1 (mod Q) have no witness of modulus ≤ X (CRT + Dirichlet modulo ℓ·Q·X!); `_modulus` (every
witness has modulus > X) and `_inv` (τp ≡ 1 mod ℓ). Every hardness result below has this corollary;
the primes may still have larger witnesses (`ES_prime_iff_witness`).

### Theorems

| Result | Theorems | File (brief) |
|---|---|---|
| **Bounds on (★), every τ.** Z ≤ τ(4τ + 1); sharp: 4Z ≤ (τ + 1)(3τ + 1), attained for τ ≡ 3 (mod 4) by (1, 1, s, 2, 3s); for τ ≢ 3 (mod 4), 4Z ≤ (τ + 2)(2τ + 1), attained for τ ≡ 2 (mod 4) | `star_Z_le`; `star_sharp`, `star_Z_sharp`, `star_sharp_attained`, `star_sharp_ne3`, `star_sharp_ne3_attained` | TauGeneral (45), SharpBound (59) |
| **Prime-power values, every τ ≥ 3.** Z odd with gcd(a, Z) = 1 ⇒ 4Z ≤ τ² + 6τ + 1, attained for τ = 4s − 1 at (1, 1, s, 2s + 1, s + 1); τ = 2 is a real exception (Z = 5) | `star_exc_bound`, `star_exc_attained` | ExcBound (63) |
| **Only non-residues are exceptional.** If Z = ℓ^t (ℓ odd prime, t ≥ 1) then t is odd and J(τ \| ℓ) = −1 (Jacobi symbols, no `decide`) | `star_nonres` | NonRes (55) |
| **Every τ is hard at every large prime**: τ(4τ + 1) < ℓ; 4ℓ > (τ + 1)(3τ + 1); 4ℓ > τ² + 6τ + 1 (τ ≥ 3). The last threshold is attained whenever τ ≡ 3 (mod 4) and (τ² + 6τ + 1)/4 is prime | `tau_hard_large`, `tau_hard_sharp`, `tau_hard_exc`; witness forms `tau_large_not_in_witness`, `tau_large_inv_not_in_witness`; primes: `tau_infinite_primes_no_small_witness` (+ `_modulus`, `'`), `tau_inv_…`, and the `_sharp`, `_exc` versions | TauGeneral, SharpBound, ExcBound |
| **Squares**: τ a non-zero square mod an odd prime ℓ ∤ τ ⇒ hard at ℓ (via (★), and via Hensel + the square obstruction) | `sq_not_in_witness`, `sq_inv_not_in_witness`, `square_not_in_witness`; `square_hard_odd` | NonResWitness (55), SmallPrimes (62) |
| **ℓ = 2, 3 exactly, every τ**: hard at 3 (3 ∤ τ) iff τ ≡ 1 (mod 3); hard at 2 (τ odd) iff τ ≡ 1 (mod 8). Covering witnesses (2, 1, 6, 7) mod 24, (2, 1, 1, 1) mod 4, (2, 1, 2, 3) mod 8 | `three_iff`, `three_inv_iff`, `two_iff`, `two_inv_iff`, `small_tau_two_three` | SmallPrimes (62) |
| **Exact lists, τ ≤ 100.** For every prime ℓ ∉ zExc τ: ℓ ∤ 4τ and hard at ℓ (both points); the Z-lists and exceptional lists are exact | `zlists_hard`, `zlists_not_in_witness`, `zlists_inv_not_in_witness`, `zlists_infinite_primes`, `zlists_inv_infinite_primes`, `zlists_zs_iff`, `zlists_exc_iff`; agreement with brief 39 `zZs_brief39`, `zExc_brief39`; τ ≤ 13 rows `zExc_small` | ZLists, ZListsTable (58), SmallTau (72) |
| **τ ≤ 13 by name** (table below), family classes and witnesses | `two_not_in_abL`, `two_inv_not_in_abL`, `two_not_in_witness`, `two_inv_not_in_witness`; `three/five/thirteen_(inv_)not_in_abL`; `one/…/thirteen_(inv_)not_in_witness`; `noWitnessAt(Inv)_three/five/thirteen`; `three/five/thirteen_infinite_primes_no_small_witness` (+ `_modulus`, `'`, `inv_`) | TwoHard (32), SmallTau (72; first proved in 36, 39) |
| **τ ≤ 13 is exact at ℓ ≥ 5.** For 1 ≤ τ ≤ 13, prime ℓ ≥ 5, ℓ ∤ τ: hard at ℓ ⟺ (τ, ℓ) ∉ `excPairs` (26 pairs, each covered by an explicit witness, table below) | `hard_iff_not_exc`, `hard_inv_iff_not_exc`, `exc_covered` | ExcSmall (43) |
| **Generic packages**: `TauOK` (τ ≤ 13, brief 36's checks) and `TauOKG` (any τ, brief 58's checks) | `tau_not_in_witness`, `tau_inv_not_in_witness`, `TauOK.infinite_primes`; `tauG_not_in_witness`, … | ThreeFiveHard, HardResidues, ZLists |

### τ ≤ 13: Z-lists and exceptional primes

(The rows are exact: `zlists_zs_iff`, `zlists_exc_iff`; brief 39's own lists `Zs*`, `Exc*` and solutions
`star_sols*` are kept as data and checked equal by `zZs_brief39`, `zExc_brief39`.)

| τ | Z-list (exact) | exceptional ℓ | named theorems (both points) |
|---|---|---|---|
| 1 ★ | 2 | 2 | `one_not_in_witness` |
| 2 | 3, 5 | 2, 3, 5 | `two_not_in_witness` (ℓ ≥ 7) |
| 3 | 2, 5, 7, 10 | 2, 3, 5, 7 | `three_not_in_witness` (ℓ ≥ 11) |
| 4 ★ | (empty) | 2 | `four_not_in_witness` |
| 5 | 2, 3, 6, 7, 8, 12 | 2, 3, 5, 7 | `five_not_in_witness` (ℓ ≥ 11) |
| 6 | 7, 13, 14, 26 | 2, 3, 7, 13 | `six_not_in_witness` |
| 7 | 2, 5, 10, 11, 15, 18, 22, 23, 30, 44 | 2, 5, 7, 11, 23 | `seven_not_in_witness` |
| 8 | 3, 5, 11, 19 | 2, 3, 5, 11, 19 | `eight_not_in_witness` |
| 9 ★ | 2, 10, 14, 30 | 2, 3 | `nine_not_in_witness` |
| 10 | 7, 11, 17, 21, 23, 33, 63 | 2, 5, 7, 11, 17, 23 | `ten_not_in_witness` |
| 11 | 2, 3, 6, 12, 13, 14, 15, 17, 23, 26, 34, 47, 58, 69, 102 | 2, 3, 11, 13, 17, 23, 47 | `eleven_not_in_witness` |
| 12 | 5, 7, 17, 19 | 2, 3, 5, 7, 17, 19 | `twelve_not_in_witness` |
| 13 | 2, 5, 7, 8, 10, 14, 15, 18, 20, 28, 30, 40, 56 | 2, 5, 7, 13 | `thirteen_not_in_witness` (ℓ ∉ {2, 5, 7, 13}) |

★: no power of an odd prime in the Z-list, so hard at every prime not dividing 2τ (for τ = 1, 4, 9 the
point is a square of a unit, in line with the square obstruction). Each theorem's hypothesis is "ℓ prime,
ℓ not in the exceptional list" except where shown; each has an `_inv_` twin. At ℓ = 3 brief 47 found the
exceptional τ = 2, 5, 8, 11 covered by II (1, 6, 7) [computed]; `three_iff` now settles ℓ = 3 for every τ prime to 3.

### The 26 exceptional pairs at ℓ ≥ 5 are covered (`exc_covered`)

For each of the 52 rows of `excRows` and **every** n agreeing with the row's point modulo the witness's
modulus, `witOK (n % M) M w = true`, checked by `decide +kernel` (witnesses from brief 47,
`notes/consistency.md` §3 on research-notes). Witnesses in `witOK` form: II (a, b, e) is n ≡ −e (mod 4ab)
with e ∣ a + b; I (a, b, c) is 4abc ∣ n(a + b) + c. The residue is the point's class mod M.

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

### Checking and layout

The finite checks are `decide +kernel`: brief 58's `entryOK` for each row τ ≤ 100 (`ZListsData1..5.lean`,
each under 30 s); `star2Check` for τ = 2 (`TwoHard.lean`); `excRows_check` (`ExcSmall.lean`); `zExc_small`.
The (★) bounds and the large-prime, sharp, exceptional-bound and non-residue theorems use no finite
check. In Brief 72 the τ-by-τ theorems of briefs 36 and 39 became corollaries of the τ ≤ 100 table
(`Xi5/SmallTau.lean`), which removed their 33 per-τ kernel checks (`starZCheckN`, `exCheckN`, `divCheckN`) and the 12
`tauOKN` lemmas; `TauOK`, `tauOK_of_checks`, the check functions and brief 39's data lists stay, since audited
statements and `zZs_brief39`/`zExc_brief39` refer to them. τ = 2 stays in `TwoHard.lean`, because
`PtsToPrimes.lean` and everything after it build on that file.

**Audit list.** `Audit.lean` lists the main results of this section only. Dropped from it in Brief 72
(the theorems all still exist with unchanged statements, and each is used in the proof of a result that
is still audited, checked mechanically, so `#print axioms` still covers them): proof steps of the (★) bounds and of
the exceptional bound, intermediate packaging (`TauOKG` projections, `Entry` lemmas, the halves
of the ℓ = 2, 3 iff statements), and the family-class forms of the square case:
`star_a_le`, `star_c_le`, `star_b_le`, `abL_shape_large`, `tau_large_not_in_abL`, `tau_large_inv_not_in_abL`, `noWitnessAt_large`, `noWitnessAtInv_large`, `star_jD`, `star_c_le_small`, `star_c_le_big`, `starFree_not_mem`, `sharp_starFree`, `star_jc_le`, `star_mg`, `exc_case_j1_big`, `exc_poly_mu1`, `exc_case_mu2`, `exc_starFree`, `star_not_square`, `star_false_of_sq`, `sq_not_in_abL`, `sq_inv_not_in_abL`, `noWitnessAt_of_sqrt`, `sqrt_pow_odd`, `sqrt_pow_two`, `three_hard`, `two_hard`, `three_covered`, `two_covered_3mod4`, `two_covered_5mod8`, `star_Z_memG`, `not_pow_of_exCheckC`, `TauOKG.noWitnessAt`, `TauOKG.noWitnessAtInv`, `TauOKG.infinite_primes`, `Entry.zs_iff`, `Entry.exc_iff`, `zlists_tauOKG`, `exc_not_noWitnessAt`, `exc_not_noWitnessAtInv`, `hard_of_not_exc`. Added: `zExc_small`.

## (H_e) and the half-dimensional sieve: conditional statements (`Optimality/CondHe.lean`, brief 56; `Optimality/HalfSieve.lean`, brief 61; `Optimality/HeAlmostAll.lean`, brief 76)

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
* `HeAlmostAll` (brief 73's upper bound): `condII_of_dvd`, `condI_of_dvd`: an odd q with e ∣ q + 1 dividing
  p + e (resp. ep + 1) gives `CondII e 1 p` (resp. `CondI e 1 p`). `avoids_of_noA1`: for S a finite set of
  e ≡ 3 (mod 4), a hard prime with no a = 1 condition at any e ∈ S (`NoA1 S p`) avoids 0, −e, −e⁻¹ modulo
  every odd prime q ≡ −1 (mod e), q ≠ p (`Avoids S p`; residue form `avoidsZ_iff`). `theorem1`:
  **assuming** `SieveHe S`, an explicit `Prop` (#{hard p ≤ x : `Avoids S p`} ≤ C·x/(log x)^{1+2σ(S)} for
  x ≥ x₀, σ(S) = Σ 1/φ(e); an upper-bound sieve, paper), the same bound holds for #{hard p ≤ x : `NoA1 S p`};
  `theorem1_density_zero`, `theorem1_little_o` (o(x/log x) for S nonempty). `theorem_e3`, `theorem_e3_any`:
  S = {3}, exponent 2, also with any a (`noCond3_iff`, via `cond_three_one`).
* `CondClean` (brief 85): (H_e) split into `HypE B` (every hard p has a prime e ≡ 3 (mod 4), e ≤ B p, with
  `jacobiSym p e = −1`; GRH gives it with B ≍ log² p, paper) and a prime-factor part. `conjecture_of_hypEQ`:
  `HypEQ B` (some such e has a prime factor q ≡ −1 (mod e) of (p + e)/4) ⇒ ES, via `hypHe_of_hypEQ`;
  `hypEQ_iff_select`: `HypEQ` is `HypE` + `HypQ` along one chosen e per prime. `not_hypE_and_hypQ`: the
  two-quantifier form (`HypQ`: *every* such e works) contradicts `HypE` for every B (p = 1201, e = 11), also
  with divisors (`not_hypE_and_allD`). Divisor form `HypED B` (a divisor d ≡ −1 (mod e) instead of a prime):
  `conjecture_of_hypED`. Whether `HypEQ`/`HypED` hold for any B is open (data and heuristics: brief 85 note).

No file here proves anything unconditional about the conjecture beyond the reformulations.

## The square barrier (`Optimality/SquareBarrier.lean`, brief 125)

Elsholtz–Tao (2013), Proposition 1.6, in the project's divisor form, for **every** s (no coprimality, no descent):

* `typeII_square`: a, b > 0 and e ∣ a + b ⇒ ¬ 4ab ∣ s² + e. Proof: with a + b = ef, s² + e = 4abc,
  (4acf − 1)(4bcf − 1) = c(2fs)² + 1, so J(−c | 4acf − 1) = 1, against `jacobi_neg_of_succ_eq` (J(−c | M) = −1
  whenever M ≡ −1 (mod 4c)).
* `typeI_square`: a, b > 0 and e ∣ a + b ⇒ ¬ 4ab ∣ e·s² + 1. Proof: e ≡ 3 (mod 4), and every x with 4x ∣ es² + 1
  has J(x | e) = 1 (`jacobi_eq_one_of_dvd`, via `jacobi_recip_three`); but J(b | e) = −J(a | e).
* `noWitnessWith_square`, `not_condII_square`, `not_condI_square`: no kind-2 `witOK` witness and no kind-1 witness
  with c·e = a + b, at any modulus; no `CondII`/`CondI`. `witOK_nine`: the restriction c·e = a + b is needed
  (9 has the imprimitive kind-1 witness (1, 1, 4, 3)).
* `square_wall`: gcd(s, 210) = 1 ⇒ s² mod 840 ∈ `EXC` and no such witness (`sq_mod_840_mem_EXC`, by `decide`).
  So Type I/II arguments for primes in Mordell's classes must use primality. (Every hard prime < 10¹² has a
  witness: computed, not formalised.)

## The corrected main term M* (`Optimality/MStar.lean`, brief 135)

Brief 131's main term for S_e(N) = #{d ∣ N : d ≡ −1 (mod e)} (prime e ≡ 3 (mod 4), e ∤ N): the principal and the
real character give M_e = (τ(N) − J_e(N))/(e − 1) with J_e(N) = Σ_{d ∣ N} (d/e). Here `Mnum e N = τ − J = (e − 1)·M_e`
(in ℤ) and `S e N`. The full decomposition S = M + Err (non-real characters) is not formalised.

* `J_le_tau`, `J_eq_tau_iff`: J_e ≤ τ, with equality iff every divisor has (d/e) = 1; `J_eq_tau_iff_prime` (N ≠ 0):
  iff every prime q ∣ N has (q/e) = 1 (multiplicativity). `S_eq_zero_of_J_eq_tau`, `S_eq_zero_of_Mnum_eq_zero`:
  for e ≡ 3 (mod 4), M_e = 0 ⇒ S_e = 0. `Mnum_eq_two_mul_card` (e prime, e ∤ N): τ − J = 2·#{d ∣ N : (d/e) = −1}.
* `mstar_square` (the main-term form of `square_wall`): gcd(s, 210) = 1, e prime ≡ 3 (mod 4), e ∤ s ⇒ s² mod 840 ∈
  `EXC`, and M_e = S_e = 0 at N = (s² + e)/4 and at N = (e·s² + 1)/4 whenever 4 divides. General forms:
  `J_eq_tau_typeII_square` (gcd(s, e) = 1) and `J_eq_tau_typeI_square` (no coprimality). So M* passes the square test.
* `mstar_pos_of_admissible`: p mod 840 ∈ `EXC` (p prime) and e ≡ 3 (mod 4) with (e/p) = −1 (Legendre) ⇒
  J_e((p + e)/4) < τ, i.e. M_e > 0. Proof (`exists_divisor_jacobi_neg`, any p ≡ 1 (mod 8)): the odd part y of
  N = (p + e)/4 has (y/e) = (−e/y) = (p/y) = (y/p) = (N/p) = (e/p) = −1. Primality of p is not used in the proof;
  it is what makes an admissible e exist (for p = s² none is).

That S_e follows M* on hard primes is computed (Brief 131); a per-prime bound on Err is open.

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
  So `hard_of_starFree` is exact, solution by solution, except at solutions with ℓ ∣ 4abc; for odd
  ℓ ∤ τ there are none (`star_coprime`, brief 79, below).
* `Xi5.nonsq_classA` (**Theorem 2**): if τ ≡ 2, 3 (mod 4), τ ≡ 5 (mod 8) or τ ≡ 8, 12 (mod 16), there is
  a prime ℓ with `ExcCovered τ ℓ`: ℓ odd, ℓ ≤ 2τ + 1, ℓ ∤ τ, `StarZL τ ℓ`, ¬`StarFree τ ℓ`,
  ¬`NoWitnessAt ℓ τ` and ¬`NoWitnessAtInv ℓ τ`. The prime is a factor ≡ 3 (mod 4) of τ + 1 (or of
  (τ + 1)/2), resp. ≡ 5, 7 (mod 8) of 2τ + 1 or τ/2 + 1, found with the quadratic characters χ₄ and
  χ₈' (`exists_prime_dvd_neg_one`); pairs (a, c) = (1, 1), (1, 2), (2, 1).

Not in Lean: the covering conclusion at solutions with ℓ ∣ 4abc (none occur in Theorem 2). Class B is
partly covered by the next section. Covering method only, not the conjecture.

## Class B: Lemma A, Theorem 4 and Corollary 5 of Brief 68 (`Xi5/NonSqB.lean`, brief 74)

`ExcCov τ ℓ` is `ExcCovered τ ℓ` without the size bound: ℓ an odd prime, ℓ ∤ τ, `StarZL τ ℓ`,
¬`StarFree τ ℓ`, ¬`NoWitnessAt ℓ τ`, ¬`NoWitnessAtInv ℓ τ` (the witnesses of `star_covered`).

* `Xi5.lemmaA` (**Lemma A**): a, b, k ≥ 1, j + 1 = 4abk, c·j = bℓ + a, b ∣ a + c, ℓ an odd prime with
  ℓ ∤ 4ab: every τ with ℓ ∣ τ + j has `ExcCov τ ℓ` (Lemma 1 data (a, c, (a + c)/b)). `lemmaA_inv`: the
  same with ℓ ∣ jτ + 1 (pair (c, a)).
* **The eleven full residues** r = p/q: every prime ℓ with (−pq/ℓ) = −1 and ℓ ∣ qτ + p has `ExcCov τ ℓ`
  (`full_one`, `full_two`, `full_half`, `full_four`, `full_four_inv`, `full_three`, `full_three_inv`,
  `full_seven`, `full_seven_inv`, `full_fifteen`, `full_fifteen_inv`). The Legendre condition is written
  as residue classes: ℓ ≡ 3 (4) for pq = 1, 4; ℓ ≡ 5, 7 (8) for pq = 2; ℓ odd, ≡ 2 (3) for pq = 3;
  ℓ ≡ 3, 5, 6 (7); ℓ ≡ 7, 11, 13, 14 (15). (That these are the classes of (−pq/·) = −1 is quadratic
  reciprocity, not formalised.)
* `Xi5.theorem4` (**Theorem 4**, all eleven forms): if m divides one of τ + 1, τ + 2, 2τ + 1, τ + 4,
  4τ + 1, τ + 3, 3τ + 1, τ + 7, 7τ + 1, τ + 15, 15τ + 1 and lies in the matching non-residue classes
  (`Thm4Hyp`), then m has a prime factor ℓ with `ExcCov τ ℓ`. The note's N* is one such m. Per form:
  `thm4_one`, …, `thm4_fifteen_inv`; engine `exists_prime_dvd_mem` (a residue set whose complement
  contains 1 and is closed under multiplication is met by a prime factor; closure checked by `decide`).
* `Xi5.cor5_classB` (**Corollary 5**): every class-B τ (`ClassB`: τ ≡ 1 (8), 4 (16), 0 (16)) with
  τ ≡ 2 (mod 3), or τ ≡ 3, 5, 6 (mod 7) [(τ/7) = −1], or τ ≡ 7, 11, 13, 14 (mod 15) [(τ/15) = −1], or
  τ ≡ 20 (mod 32) has a prime ℓ ≤ τ + 15 with `ExcCov τ ℓ` (11/15 of class B, paper). Parts:
  `cor5_three` (class B), `cor5_twenty`, and `cor5_seven`, `cor5_fifteen` (these two for every τ).

Not in Lean: the density statements (11/15, ~89%), and class B in general (open; about 10.6% of class B
is outside Theorem 4, including every square).
Not in Lean: the remaining classes τ ≡ 1 (mod 8), 4 (mod 16), 0 (mod 16) (open; Brief 68), and the
covering conclusion at solutions with ℓ ∣ 4abc (none occur in Theorem 2). Covering method only, not
the conjecture.

## The audit list outside the hard side (Brief 78)

`Audit.lean` now lists only main results here too, by the rule of the hard side ("Checking and
layout" above): a theorem leaves the audit only if it is used in the proof of a theorem that is still
audited (checked mechanically: every dropped name lies in the proof closure of the remaining audit list,
so `#print axioms` still covers it) and is not cited by a README or `claude/SUMMARY.md`. All dropped
theorems still exist with unchanged statements (statement dump before vs after: identical).

* **GTable** (32 → 1, plus a helper): `G_table_ℓ` and `gSet_eq_ℓ` for ℓ = 5, 7, 11, 13, 17, 19, 23, 29,
  31, 37, 41, 43, 47, 53, 59, 61, replaced in the audit by `G_tables`, whose proof uses each of them;
  `of_table` (the step from a checked table to `ES`, used in every `G_table_ℓ`). Kept: `gEntry_sound`,
  `gEnum_ok`, `G_general`, `G_general_witOK` (cited above).
* **CondFamilies** (Brief 33), proof steps of `prop3`: `noWitness_of_mod4`, `not_dvd_add`,
  `noWitness_of_cofactors` (used in `prop3` and `prop3_no_cond`).
* **CondHe** (Brief 56): `cond_of_witOK` (the converse step of `conjecture_iff_hypHeAny`).
* **CondA1** (Brief 65), the halves of the a = 1 statements: `condII_one_of_pm1`, `condI_one_of_pm1`,
  `condII_three_one`, `condI_three_one` (used in `cond_three_one`, `cond_three_one_iff`, `hypHe3_iff_any`),
  `condI_one_iff` (used in `condI_one_iff'`), `cond_three_one_iff` (used in `hypHe3_iff_any`).
* **HalfSieve** (Brief 61), proof steps: `lemmaA_mul`, `noWitnessWith_of_allR`, `allR_quarter`,
  `noWitness_of_cofactors_allR` (used in `noKind1/2_of_allR` or `noWitness_of_cofactors'`),
  `tendsto_div_log32`, `LowerBound32.infinite` (used in `theorem1`, `theorem2`).

Nothing dropped from **Witness**, **WitnessLower**, **ParityTree** or **Lineage**: every audited theorem
there is either used by no other audited theorem, or cited in this README (sections above) or SUMMARY.md.

Duplicates: an alpha-equivalence check over every theorem of the `Optimality` and `Xi5` modules that
`Optimality` imports finds one pair with the same statement, `CondFamilies.noWitness_of_cofactors` and
`HalfSieve.noWitness_of_cofactors'`. It is kept on purpose: the second is Brief 33's lemma re-proved
from Lemma A (see the HalfSieve section), and its proof is different.

Not in Lean: the remaining classes τ ≡ 1 (mod 8), 4 (mod 16), 0 (mod 16) (open; Brief 68). Covering
method only, not the conjecture.

## Exceptional = covered at every odd prime (`Xi5/StarCoveredAll.lean`, brief 79)

* `Xi5.star_coprime`: for an odd prime ℓ ∤ τ, **every** solution of (★) with a + τc = μℓ^t, t ≥ 1, has
  ℓ ∤ 4abc. If ℓ ∣ c then ℓ ∣ a, and dividing by ℓ gives the solution (μ, kℓ, a/ℓ, b, c/ℓ) at ℓ^(t−1)
  (`star_descend`): impossible by size for t = 1 (`star_no_one`), and for t ≥ 2 `star_nonres` would make
  both t and t − 1 odd. If ℓ ∣ b then ℓ ∣ a + c and ℓ ∣ a + τc, so τ ≡ 1 (mod ℓ), a residue, against
  `star_nonres`.
* `Xi5.covered_of_not_starFree`: so for odd primes ℓ ∤ τ, ¬`StarFree τ ℓ` (some ℓ^t in the Z-list)
  gives ¬`NoWitnessAt ℓ τ` and ¬`NoWitnessAtInv ℓ τ` via `star_covered`, with its explicit witnesses.
* `Xi5.noWitnessAt_iff_starFree`, `Xi5.noWitnessAtInv_iff_starFree`: with `hard_of_starFree`, for every
  odd prime ℓ ∤ τ and every τ, ξ_ℓ(τ) (resp. ξ_ℓ(τ⁻¹)) is in no witness class **iff** no ℓ^t (t ≥ 1) is
  in the Z-list of τ. "Exceptional" and "covered" are the same thing. (Checked on Brief 46's data first:
  for τ ≤ 200 none of the 1,642 exceptional pairs, and no solution at all, has ℓ ∣ abc; computed.)

Covering method only, not the conjecture.

## The same results with Jacobi symbols (`Xi5/NonSqJ.lean`, brief 81)

New statements only; the residue-class statements above are unchanged. Each condition is now Mathlib's
`jacobiSym`, as the notes write it, and the equivalence with the classes is proved (by
`jacobiSym.mod_right`, which carries quadratic reciprocity, and a finite check of the residues):

* `jac_neg_one_iff`, `jac_neg_four_iff`, `jac_neg_two_iff`, `jac_neg_three_iff`, `jac_neg_seven_iff`,
  `jac_neg_fifteen_iff`: for odd m, (−pq/m) = −1 ⟺ the classes above. `jac_three_iff`, `jac_seven_iff`,
  `jac_fifteen_iff`: (τ/3), (τ/7), (τ/15) = −1 ⟺ τ ≡ 2 (3); 3, 5, 6 (7); 7, 11, 13, 14 (15).
* `fullJ_one`, …, `fullJ_fifteen_inv`: the eleven full residues with hypothesis (−pq/ℓ) = −1.
* `Xi5.theorem4_jacobi`: `Thm4HypJ τ m` (m odd, m ∣ qτ + p, (−pq/m) = −1) gives a prime ℓ ∣ m with
  `ExcCov τ ℓ`; `thm4HypJ_iff`: `Thm4HypJ τ m ↔ m % 2 = 1 ∧ Thm4Hyp τ m`.
* `Xi5.cor5_classB_jacobi`: class B with (τ/3) = −1, (τ/7) = −1, (τ/15) = −1 or τ ≡ 20 (32);
  `cor5_hyp_iff` shows this is `cor5_classB`'s hypothesis. `cor5_seven_jacobi`, `cor5_fifteen_jacobi`.
* `Xi5.nonsq_classA_jacobi` (Theorem 2 of Brief 64 in the note's form): an odd m with (−1/m) = −1
  dividing τ + 1, or with (−2/m) = −1 dividing 2τ + 1 or τ + 2, gives ℓ ∣ m with `ExcCovered τ ℓ`
  (τ ≥ 1). `classA_symbol` produces such an m for every class-A τ, and `nonsq_classA_of_jacobi`
  recovers `nonsq_classA` (for τ ≥ 1) this way.
