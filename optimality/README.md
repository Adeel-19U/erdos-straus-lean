# Optimality of the square exceptions

A separate Lean project (Mathlib, and [xapqrt/erdos-tracka](https://github.com/xapqrt/erdos-tracka)
for the polynomial obstruction). It is a separate project because the main one keeps to Lean
core and to the module format that the Palomar registry requires; erdos-tracka is not a module.

`Optimality/Squares.lean` proves that none of these classes is solvable by polynomials (in
erdos-tracka's sense, following Elsholtz–Tao):

* Mordell's six classes mod 840;
* the 10 square classes among Ionascu–Wilson's 12 exceptions mod 1320 (not 721, 1201);
* the 30 square classes among their 34 exceptions mod 9240 (not 2041, 2521, 3361, 5161);
* the 1,980 square classes, prime to the modulus, excluded by the main theorem modulo 2,762,760.
* the 180 and 1,440 square classes, prime to the modulus, excluded by the main theorems modulo
  120,120 and 2,042,040 (Salez's moduli);
* in general, every class that the square hypothesis `hsq` of a main theorem excludes
  (`no_poly_of_unit_square`, stated in the form of `hsq`), with corollaries
  `no_poly_hsq_2762760`, `no_poly_hsq_120120`, `no_poly_hsq_2042040`, `no_poly_hsq_38798760` and
  `no_poly_hsq_892371480`. The explicit lists above are instances checked class by class.

So the square part of each exception list cannot be improved by identities of this kind. The
non-square exceptions are not covered by this obstruction.

`Optimality/PrimeConstraint.lean` proves a quadratic constraint that every solution for a prime
must satisfy (`prime_solution_constraint`): for an odd prime p and 4/p = 1/x + 1/y + 1/z, take
the two of x, y, z that p does not divide (Type I), or the two that it does, divided by p
(Type II); call them u and v. Then −uv is a quadratic non-residue mod p. This is the explicit
form of Corollary 1.3 of Bright and Loughran (*Brauer–Manin obstruction for Erdős–Straus
surfaces*, Bull. LMS 52 (2020)), going back to quadratic conditions of Yamamoto. Any proof of
the conjecture for all primes has to produce such a pair. The parameter lemmas are adapted
from erdos-tracka (MIT License), and the sign computation is `Optimality/Reciprocity.lean`.

```
cd optimality
lake exe cache get
lake build
```
