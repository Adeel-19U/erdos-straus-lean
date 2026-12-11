# Erdős–Straus in Lean 4: Mordell's theorem and beyond

[![build](https://github.com/Adeel-19U/erdos-straus-lean/actions/workflows/build.yml/badge.svg)](https://github.com/Adeel-19U/erdos-straus-lean/actions/workflows/build.yml)

The Erdős–Straus conjecture (1948) says that for every integer n ≥ 2,

    4/n = 1/x + 1/y + 1/z

has a solution in positive integers x, y, z. It is still open.

This repository does **not** prove the conjecture. It contains a complete, machine-checked
Lean 4 proof of the largest classical partial result (Mordell's theorem), extensions of it,
a reduction to primes, and a verified range up to about 10^8. Everything builds on Lean core
alone (no Mathlib), with no `sorry`, and depends only on Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## The statement

The headline theorems in `ErdosStraus.lean` are stated exactly in the form used by
[Google DeepMind's formal-conjectures](https://google-deepmind.github.io/formal-conjectures/FormalConjectures/ErdosProblems/242.html)
for Erdős problem 242: n > 2, distinct natural numbers 1 ≤ x < y < z, and fractions in
Lean's rationals (`Rat`, written `ℚ` in Mathlib):

```lean
theorem erdos_242_mordell (n : Nat) (hn : 2 < n) (h : n % 840 ∉ [1, 121, 169, 289, 361, 529]) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z

theorem erdos_242_upto (n : Nat) (hn : 2 < n) (h : n < 100380000) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z
```

`erdos_242_of_primes` reduces the whole conjecture to primes in the six classes, and
`conjecture_iff_erdos_242` shows the conjecture as defined here is exactly that statement.

Internally the proofs use a division-free form that allows repeated denominators:

```lean
def ES (n : Nat) : Prop :=
  ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (y * z + x * z + x * y)
```

Two bridge theorems connect it to the statement above: `ES_iff_rat` (it is exactly the
fraction form) and `ES_iff_distinct` (for n ≥ 3, any solution can be turned into one with
x < y < z, proved in `Distinct.lean`). For example, 4/6 = 1/3 + 1/6 + 1/6 becomes
4/6 = 1/2 + 1/7 + 1/42.

## What is proved

| Theorem | Statement |
|---|---|
| `mordell` | Every n ≥ 2 with n mod 840 ∉ {1, 121, 169, 289, 361, 529} satisfies `ES n` (Mordell's theorem). |
| `ES_covered` | In addition, every n ≥ 2 in one of the proved subclasses of those six classes modulo 840·q (q a prime from 11 to 43), or divisible by one of those primes, satisfies `ES n`. |
| `ES_upto` | Every n with 2 ≤ n < 100,380,000 satisfies `ES n`. |
| `reduction_to_primes` | The full conjecture follows from `ES p` for every prime p in the six hard classes. |
| `ES_iff_distinct` | For n ≥ 3, `ES n` holds iff a solution with x < y < z exists. |
| `conjecture_iff_erdos_242` | The conjecture as defined here is exactly formal-conjectures' `erdos_242`. |
| `ES_typeI`, `ES_typeII` | For all positive a, b, c, d: n(a+b) + c = 4abcd, or nc + a + b = 4abcd, implies `ES n`. |
| `ES_typeI_cong` | If n(a+b) ≡ −c (mod 4abc), then `ES n`. |
| `ES_typeII_cong` | If e divides a + b and n ≡ −e (mod 4ab), then `ES n`. |
| `ES.mul`, `ES_of_easy_divisor` | A solution for m gives one for every multiple of m. |

**Coverage.** `mordell` leaves 6 of every 840 residue classes. `ES_covered` proves about
99.24% of the integers in those six classes (computed exactly by `scripts/coverage.py`).
What remains unproved for infinitely many n is about 5.4 integers in every 100,000.

**What's left, concretely.** Of the 39,391 primes below 20 million in the six hard classes,
334 (0.85%) are not covered by `ES_covered`; the smallest is 21,841. All of them, and every
other n below 100,380,000, are covered by `ES_upto`.

**Why this approach stops.** The six classes are quadratic residues mod 840, and by Mordell's
obstruction identities of these kinds cannot cover a whole such class. Splitting by a new prime
q only helps where n is not a square mod q, so each prime shrinks what is left but never empties
it. Similarly, the single test `ES_typeII_cong` with a·b ≤ 10,000 happens to cover every
hard-class prime below 10^8 (`scripts/typeii_cover.py`), but for any finite bound on a·b some
primes escape. Proving that every prime passes for *some* a, b, e would prove the conjecture
(via `reduction_to_primes`); it is expected to be true, but nobody knows how to prove it.

**Verified range.** `ES_upto` is checked by the Lean kernel. Computer searches (not formal
proofs) have verified the conjecture much further, up to 10^17.

## How it works

* `Basic.lean`: the definition, `ES_iff_rat`, scaling, even n and n ≡ 3 (mod 4).
* `Distinct.lean`: `ES_iff_distinct`, turning any solution into one with distinct denominators.
* `Congruence.lean`: Type I/II identities, the two congruence tests, and `okW_sound`, which
  turns a witness (kind, a, b, x) checked against n mod M into a proof of `ES n`.
* `Mordell.lean`: one congruence witness per class mod 840 (204 classes), all checked by
  a single `decide`.
* `Poly.lean`: a small verified polynomial library. A polynomial family is stored as
  coefficient lists, and `famOK_sound` turns a `decide`-checked polynomial identity into
  `ES (M·k + r)` for every k.
* `Subclasses.lean`: subclasses mod 840·q. Congruence witnesses where they exist (363 classes),
  polynomial families as data for the rest (159 classes); then `ES_covered`.
* `Check.lean`, `Range/`, `Certificates.lean`: the verified range. Each hard n below the bound
  either passes `covB`, a fast Boolean test (bitmasks on n/840 mod q) proved to imply the
  hypothesis of `ES_covered`, or carries a compact certificate (t, u); 5,947 numbers need one.
  Lean rebuilds x = n/4 + 1 + t, y = (nx + u)/(4x − n), z = nxy/u and checks
  4xyz = n(yz + xz + xy) exactly. The checks are split over 12 files to keep memory low.
* `Reduction.lean`: every n ≥ 2 has a prime factor; `reduction_to_primes`.

All witnesses, families and certificates were found by the Python scripts in `scripts/`
and then proved or checked in Lean; the scripts are not trusted.

## Building

Requires Lean 4.35.0-rc2 (pinned in `lean-toolchain`; `elan` installs it automatically).

```
lake build
```

The root file `ErdosStraus.lean` prints the axioms of the main theorems. A clean build takes
about 2½ minutes on one core, almost all of it the range checks, which need a few GB of memory
per file; on a small machine, build with fewer parallel jobs.

## Palomar layout

The repository follows the [Palomar](https://reservoir.lean-lang.org/@PalomarRegistry/PalomarTemplate)
registry's layout. `Challenge.lean` is the short file to audit: three statements in plain
Lean (`ErdosStraus.mordell`, `ErdosStraus.verified_range`, `ErdosStraus.reduction_to_primes`).
`Solution.lean` proves them from the library, `comparator.json` lists them, and
`formalization.yaml` records provenance, including that the formalization was produced with
an AI agent. `lake comparator` confirms that both the Lean kernel and the independent nanoda
kernel accept the solution with only the standard axioms.

## Regenerating

`scripts/regenerate.sh` rebuilds the generated files (`Mordell.lean`, `Subclasses.lean`,
`Range/`, `Certificates.lean`) from scratch, prints the coverage figures above, and runs
`lake build`. It needs Python 3 with `sympy`; the polynomial search takes a few minutes.

| Script | Purpose |
|---|---|
| `congruence.py` | Finds Type I/II congruence witnesses for residue classes. |
| `families.py` | Searches for polynomial families for classes with no witness. |
| `certs.py` | Finds compact certificates (t, u) for individual n. |
| `gen_mordell.py`, `gen_sub.py`, `gen_certs.py` | Write the Lean files. |
| `coverage.py`, `typeii_cover.py` | The statistics quoted above. |

## Related work

* [Google DeepMind formal-conjectures](https://google-deepmind.github.io/formal-conjectures/FormalConjectures/ErdosProblems/242.html): Lean statement of Erdős problem 242.
* [erdosproblems.com/242](https://www.erdosproblems.com/242): problem status and discussion.
* [xapqrt/erdos-tracka](https://github.com/xapqrt/erdos-tracka): Lean proof that the six hard classes admit no polynomial identities.

## Credit

Written with Claude (Anthropic) by Adeel Husain, December 2026.
