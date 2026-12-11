# Erdős–Straus in Lean 4: Mordell's theorem and beyond

The Erdős–Straus conjecture (1948) says that for every integer n ≥ 2,

    4/n = 1/x + 1/y + 1/z

has a solution in positive integers x, y, z. It is still open.

This repository does **not** prove the conjecture. It contains a complete, machine-checked
Lean 4 proof of the largest classical partial result, extensions of it, and a verified range.
Everything builds on Lean core alone (no Mathlib), with no `sorry`, and depends only on
Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## The statement

```lean
def ES (n : Nat) : Prop :=
  ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (y * z + x * z + x * y)
```

For n > 0 this is exactly 4/n = 1/x + 1/y + 1/z (multiply through by n·x·y·z).
x, y, z need not be distinct, as in the usual statement of the conjecture.
Please check this definition yourself: every theorem below is only as meaningful as it.

## What is proved

| Theorem | Statement |
|---|---|
| `mordell` | Every n ≥ 2 with n mod 840 ∉ {1, 121, 169, 289, 361, 529} satisfies `ES n` (Mordell's theorem). |
| `ES_covered` | In addition, every n ≥ 2 lying in one of the proved subclasses of those six classes modulo 840·q (q a prime from 11 to 43), or divisible by one of those primes, satisfies `ES n`. |
| `ES_upto` | Every n with 2 ≤ n < 4,200,840 satisfies `ES n`. |
| `ES.mul`, `ES_of_easy_divisor` | A solution for m gives one for every multiple of m. |
| `reduction_to_primes` | The full conjecture follows from `ES p` for every prime p in the six hard classes. |
| `ES_typeI`, `ES_typeII` | For all positive a, b, c, d: n(a+b) + c = 4abcd, or nc + a + b = 4abcd, implies `ES n`. |
| `ES_typeII_cong` | If e divides a + b and n ≡ −e (mod 4ab), then `ES n`. One test, no tables. |

**What's left, concretely.** Of the 39,391 primes below 20 million in the six hard classes,
442 (1.1%) are not covered by `ES_covered`; the smallest is 21,841, and all below 4,200,840
are covered by `ES_upto` (`scripts/escapes.py`).

The single test `ES_typeII_cong` does much better: with a·b ≤ 10,000 it covers every one of the
179,468 hard-class primes below 10^8 (`scripts/typeii_cover.py`, computation only; not yet a Lean
theorem over that range). It cannot finish the job by itself: for any finite bound on a·b, some
primes are perfect squares modulo every 4ab in range, and those escape. Proving that every prime
passes for *some* a, b, e would prove the conjecture (via `reduction_to_primes`); it is
expected to be true, but nobody knows how to prove it.

**Coverage.** `mordell` leaves 6 of every 840 residue classes. `ES_covered` proves about
99.06% of the integers in those six classes (computed exactly by `scripts/coverage.py`).
What remains unproved for infinitely many n is about 6.7 integers in every 100,000.
Those six classes are quadratic residues mod 840; polynomial identities of this kind provably
cannot cover a whole such class, which is why progress has to come from splitting them further.

**Verified range.** `ES_upto` is checked by the Lean kernel from explicit certificates.
Computer searches (not formal proofs) have verified the conjecture much further, up to 10^17.

## How it works

* `ErdosStraus/Basic.lean`: the definition, scaling lemma, even n and n ≡ 3 (mod 4).
* `ErdosStraus/Mordell.lean`: one polynomial identity per residue class mod 840
  (204 classes), each proved by `grind`, plus the dispatch theorem `mordell`.
* `ErdosStraus/Subclasses.lean`: identities for subclasses mod 840·q and `ES_covered`.
* `ErdosStraus/Check.lean`, `Certificates.lean`: a verified certificate checker and
  certificates (x, y, z) for the six hard classes, checked with `decide +kernel`.

All identities and certificates were found by the Python scripts in `scripts/`
and then proved or checked in Lean; the scripts are not trusted.

## Building

Requires Lean 4.24.0 (pinned in `lean-toolchain`).

```
lake build
```

The root file `ErdosStraus.lean` prints the axioms of the three main theorems.
A full build takes a few minutes, mostly the certificate checks.

## Regenerating

```
python3 scripts/families.py fam.json                 # identities mod 840
python3 scripts/gen_mordell.py fam.json Mordell.lean
python3 scripts/families3.py 11 f11.json 600 600     # repeat for q = 13, 17, ..., 43
python3 scripts/gen_sub.py Sub.lean f11.json f13.json ...
python3 scripts/certs.py 5001 c5001.json             # certificates for n < 840·5001
python3 scripts/gen_certs.py c5001.json Certs.lean 50
python3 scripts/coverage.py
```

The generated files need the `import` line at the top added when copied into `ErdosStraus/`.
`families.py` needs `sympy`.

## Related work

* [Google DeepMind formal-conjectures](https://google-deepmind.github.io/formal-conjectures/FormalConjectures/ErdosProblems/242.html): Lean statement of Erdős problem 242.
* [erdosproblems.com/242](https://www.erdosproblems.com/242): problem status and discussion.
* [xapqrt/erdos-tracka](https://github.com/xapqrt/erdos-tracka): Lean proof that the six hard classes admit no polynomial identities.

## Credit

Written with Claude (Anthropic) by Adeel Husain, December 2026.
