# Optimality of the square exceptions

A separate Lean project (Mathlib, and [xapqrt/erdos-tracka](https://github.com/xapqrt/erdos-tracka)
for the polynomial obstruction). It lives on this branch because the main branch keeps to Lean
core and to the module format that the Palomar registry requires; erdos-tracka is not a module.

`Optimality/Squares.lean` proves that none of these classes is solvable by polynomials (in
erdos-tracka's sense, following Elsholtz–Tao):

* Mordell's six classes mod 840;
* the 10 square classes among Ionascu–Wilson's 12 exceptions mod 1320 (not 721, 1201);
* the 30 square classes among their 34 exceptions mod 9240 (not 2041, 2521, 3361, 5161);
* the 1,980 square classes, prime to the modulus, excluded by the main theorem modulo 2,762,760.
* the 180 and 1,440 square classes, prime to the modulus, excluded by the main theorems modulo
  120,120 and 2,042,040 (Salez's moduli).

So the square part of each exception list cannot be improved by identities of this kind. The
non-square exceptions are not covered by this obstruction.

```
cd optimality
lake exe cache get
lake build
```
