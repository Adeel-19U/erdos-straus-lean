# Optimality of the square exceptions

A separate Lean project (Mathlib, and [xapqrt/erdos-tracka](https://github.com/xapqrt/erdos-tracka)
for the polynomial obstruction). It is a separate project because the main one keeps to Lean
core and to the module format that the Palomar registry requires; erdos-tracka is not a module.
It requires the main package (the repository root) by path, for `Optimality/Bridge.lean`;
building it builds only the root files that `ErdosStraus.Tree` imports (the checkers and
`Mordell.lean`), not the large certificates.

`Optimality/Squares.lean` proves that none of these classes is solvable by polynomials (in
erdos-tracka's sense, following Elsholtz–Tao):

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
`famOK`, `entryOK`, `EXC` and `mordell` are imported, not restated):

* `solvable_of_witOK`: a Type I/II witness passing `witOK r M w`;
* `solvable_of_famOK`: an Elsholtz–Tao family passing `famOK M r x y z` (M > 0);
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

`Density.lean` (a separate library, `Density`, which imports the main project) proves an
explicit density bound from `ES_salez7` (`card_not_ES_le`): for every X, at most
145,280 · (⌊X / 892,371,480⌋ + 1) integers 1 ≤ n ≤ X have no solution, where 145,280 = 142,560
squares of units mod 892,371,480 (bounded via the Chinese remainder theorem in
`Density/Count.lean`) plus 2,720 listed classes. Density zero is classical (Vaughan 1970); what
is new is only that this explicit bound is formally checked. Building it builds the main
project's certificate mod 892,371,480 too (about 25 minutes on two cores). It is not imported by
`Optimality` because the main project's `Poly` would clash with Mathlib's `Poly`
(`Mathlib.NumberTheory.Dioph`); `Density` imports only the small part of Mathlib it needs.

```
cd optimality
lake exe cache get
lake build
```

## ξ₅ and ξ₇ at 17 (`Xi5/`, brief 8)

A separate library, not a default target: `lake build Xi5` (about an hour on two cores at
level 5; see `notes/xi5-lean.md`). ξ(u) is the profinite point that is u at 17 and 1 at every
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
