# Erdős–Straus in Lean 4: Mordell's theorem and beyond

[![build](https://github.com/Adeel-19U/erdos-straus-lean/actions/workflows/build.yml/badge.svg)](https://github.com/Adeel-19U/erdos-straus-lean/actions/workflows/build.yml)

The Erdős–Straus conjecture (1948, Erdős problem 242) says that for every integer n > 2 there
are positive integers x < y < z with

    4/n = 1/x + 1/y + 1/z.

It is open. This repository does **not** prove it. It contains complete, machine-checked Lean 4
proofs of Mordell's classical partial result, of Ionascu and Wilson's sharpenings of it, and of
versions of Ionascu and Wilson's and Salez's computer sieves with fewer exceptional classes than
those searches reported, together with further formal results described below. Everything builds on Lean core alone (no Mathlib), with no `sorry` in any proof (the statement
file `Challenge.lean` has them by design; see below), and depends only
on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## The main results

`Challenge.lean` holds the seven statements offered for audit:

```lean
theorem ErdosStraus.mordell (n : Nat) (hn : 2 < n) (h : n % 840 ∉ [1, 121, 169, 289, 361, 529]) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z

theorem ErdosStraus.ionascu_wilson_1320 (n : Nat) (hn : 2 < n)
    (h : n % 1320 ∉ [1, 49, 169, 289, 361, 529, 721, 841, 889, 961, 1081, 1201]) : ...

theorem ErdosStraus.ionascu_wilson_9240 (n : Nat) (hn : 2 < n)
    (h : n % 9240 ∉ [34 classes, listed in Challenge.lean]) : ...

theorem ErdosStraus.mod_2762760 (n : Nat) (hn : 2 < n)
    (hsq : ∀ a : Nat, Nat.gcd a 2762760 = 1 → a * a % 2762760 ≠ n % 2762760)
    (h : n % 2762760 ∉ [94 classes, listed in Challenge.lean]) : ...

theorem ErdosStraus.salez_120120 (n : Nat) (hn : 2 < n)
    (hsq : ∀ a : Nat, Nat.gcd a 120120 = 1 → a * a % 120120 ≠ n % 120120)
    (h : n % 120120 ∉ [9 classes, listed in Challenge.lean]) : ...

theorem ErdosStraus.salez_2042040 (n : Nat) (hn : 2 < n)
    (hsq : ∀ a : Nat, Nat.gcd a 2042040 = 1 → a * a % 2042040 ≠ n % 2042040)
    (h : n % 2042040 ∉ [49 classes, listed in Challenge.lean]) : ...

theorem ErdosStraus.salez_38798760 (n : Nat) (hn : 2 < n)
    (hsq : ∀ a : Nat, Nat.gcd a 38798760 = 1 → a * a % 38798760 ≠ n % 38798760)
    (h : n % 38798760 ∉ [318 classes, listed in Challenge.lean]) : ...
```

In words: for every natural number n > 2 outside the listed classes, there are natural numbers
1 ≤ x < y < z with 4/n = 1/x + 1/y + 1/z.

* **Mordell's theorem** (Mordell, 1969): six exceptional classes mod 840. All six are squares
  mod 840, and an obstruction going back to Mordell shows that no polynomial identity of the
  kinds used here can cover a square class, so this is where the method stops at modulus 840.
* **Ionascu and Wilson, Theorems 2.1 and 2.2** (arXiv:1001.1100, 2010): 12 exceptional classes
  mod 1320, and 34 mod 9240. Their theorems are phrased for primes, with a second part for all
  n; here they are proved for all n > 2. The library's own search found exactly their 34
  classes mod 9240 independently. Two of their 12 classes mod 1320 (721 and 1201) are not
  squares mod 1320; our search found no formula for them either.
* **Modulo 2,762,760 = 840·11·13·23**: Ionascu and Wilson (Section 3) report a computer search
  at this modulus leaving 2,299 exceptional classes, and note that their program may not be
  optimal. Here it is a theorem with fewer exceptions: every n > 2 that is not the square of a unit mod
  2,762,760 and not in 94 listed classes has a solution. Inside Mordell's six classes that
  excludes 2,074 classes: 1,980 squares prime to 11·13·23 and the 94 listed classes. That is
  225 fewer than reported, with a machine-checked proof. We are not aware of a published count
  below 2,299 at this modulus, but have not searched beyond the sources listed below.

  **How far this can go.** No polynomial identity covers the 1,980 square classes: this is
  proved in Lean, using the obstruction formalized in
  [xapqrt/erdos-tracka](https://github.com/xapqrt/erdos-tracka), on the
  [`optimality` branch](https://github.com/Adeel-19U/erdos-straus-lean/tree/optimality). The
  listed classes are different. 157 non-square classes have no identity found with modulus
  dividing 2,762,760, and none of them lies in a single class of Elsholtz and Tao's families
  (Proposition 1.9 of their paper) with modulus dividing 2,762,760 (`scripts/et_families.py`).
  Yet 63 of them are still covered: split into 2, 3, 6 or 17 classes modulo 2, 3, 6 or 17
  times 2,762,760, every piece has its own identity (`Split.lean`). So a single-identity count
  at one modulus is not a hard limit, and we make no optimality claim for the 94 classes still
  listed. (An earlier version of this README called 2,137 best possible; that was wrong in this
  sense. Elsholtz and Tao's Proposition 1.9 places the primes of a solvable class in finitely
  many family classes, not necessarily in one class whose modulus divides the original one.)
  Splitting further found nothing more: on the 94 classes, splitting modulo Q·2,762,760 for
  Q = 4, 5, 9, 10, 12, 15, 18 and 34, and on the original 157 for the primes Q = 7, 11, 13, 19
  and 29 to 47, covered no further class (`scripts/split_search.py`).

* **Salez's sieve** (arXiv:1406.6307, 2014): Salez tabulates the classes his modular equations
  leave, found by computer: 192 mod 120,120 = 840·11·13, 1,507 mod 2,042,040 = 840·11·13·17 and
  13,380 mod 38,798,760 = 840·11·13·17·19, among others. Here all three are theorems, sharpened:
  every n > 2 that is not the square of a unit mod 120,120 and not in 9 listed classes has a
  solution (189 classes excluded inside Mordell's six), and likewise mod 2,042,040 outside 49
  listed classes (1,489 excluded) and mod 38,798,760 outside 318 (13,278 excluded). Before
  splitting, the Lean covers reproduce Salez's 192, 1,507 and 13,380 exactly; splitting some
  classes modulo 2, 3, 6 or 19 times the modulus (`Salez4Split.lean`, `Salez5Split.lean`,
  `Salez6Split.lean`) proves 3, 18 and 102 more. Salez's next modulus, 892,371,480, is not
  attempted. The 180
  and 1,440 square classes have no polynomial identity (proved on the `optimality` branch).

  **Relation to Salez's sieve at 2,762,760.** Salez (2014) lists seven modular equations, which are the
  same congruence conditions as Elsholtz and Tao's families, and tabulates how many classes
  they leave modulo 840·11·13·…·m: 6 mod 840, 34 mod 9240, 192 mod 120,120, 1,507 mod
  2,042,040, 13,380 mod 38,798,760 and 147,348 mod 892,371,480. `scripts/et_families.py`
  reproduces his counts at 840, 9240, 120,120 and 2,042,040 exactly. At Ionascu and Wilson's
  modulus, which is not in Salez's table, the same equations leave 2,137 classes. So most of
  the improvement over the 2,299 Ionascu and Wilson reported comes from applying Salez's
  published equations at their modulus. What is new here is the machine-checked proof, and the
  further step from 2,137 to 2,074 by splitting classes modulo 2, 3, 6 or 17 times
  2,762,760. Salez's sieve at larger moduli is stronger per class than anything proved here.

`Rat` is Lean core's rationals (Mathlib writes it `ℚ`), and `4 / n` is the rational number 4/n.
The form is exactly that of `Erdos242.erdos_242` in
[Google DeepMind's formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/242.lean),
with the residue condition added.

## How the proof works

The Lean proof follows these steps; `Solution.lean` shows the top level.

1. **Even n**: 4/(2m) = 1/m + 1/(2m) + 1/(2m) (`ES_even`).
2. **n ≡ 3 (mod 4)**: with n = 4k + 3 and a = n(k + 1),
   4/n = 1/(k + 1) + 1/(a + 1) + 1/(a(a + 1)) (`ES_mod4_3`).
3. **The other 210 classes with n ≡ 1 (mod 4)**: 204 of them are outside the six exceptions.
   Each gets one witness for one of two classical parametric families (Type I and Type II,
   `Congruence.lean`): positive a, b, c with n(a + b) ≡ −c (mod 4abc), or a, b and a divisor
   e of a + b with n ≡ −e (mod 4ab). The congruence holds for the whole class because the
   modulus divides 840. `ES_typeI_cong` and `ES_typeII_cong` turn a witness into an explicit
   solution, and all 204 witnesses are checked together by the Lean kernel (`decide +kernel`
   in `Mordell.lean`). The witnesses were found by a computer search and need not be Mordell's
   own identities.
4. **Distinct denominators**: steps 1–3 can give repeated denominators (as in step 1).
   `ES_iff_distinct` (`Distinct.lean`) shows that for n ≥ 3 any solution yields one with
   x < y < z: explicit formulas for even n, and for odd n a repeated term 2/y is rewritten as
   1/(y/2) or as 1/p + 1/(yp) with p = (y + 1)/2. The cases where this would create a new
   repeat are shown to be impossible. This equivalence is known (R. L. Graham, Paul Erdős and
   Egyptian fractions, 2013; D. Eppstein, Ten algorithms for Egyptian fractions, 1995); the
   Lean proof is self-contained.
5. **Ionascu–Wilson** (`IonascuWilson.lean`): mod 1320, each remaining class ≡ 1 (mod 4)
   is covered by a divisor 3, 5 or 11 (a solution for a divisor scales up), by one of 146
   congruence witnesses, or (classes 601 and 1129) by a polynomial family checked as a
   polynomial identity. Mod 9240, classes outside Mordell's six are Mordell's theorem; inside
   them, each class outside the list is divisible by 11 or is one of the subclasses proved in
   `Subclasses.lean`. Both reductions are single kernel checks over all residues.
6. **Large moduli as trees** (`Tree.lean`, `Packed.lean`; `Big/`, `Salez4/`–`Salez6/`):
   Mordell's six classes are refined one prime at a time (840·11, then ·13, then ·17 or ·23,
   then ·19), as in Salez's sieve. Each child class either has a reason or stays open: a divisor
   of the class, a Type I/II congruence witness, one of Elsholtz and Tao's families given by its
   three parameters (Lean builds the polynomial identity from them and checks it), or, at the last
   level, an exclusion (a listed class, or a square of a unit with its square root). A class
   settled at a coarse modulus is checked once for all of its lifts, so 38,798,760 needs 32,411
   checks instead of 277,134. The classes left open at each level are exactly the published
   counts: 34 mod 9240, 192 mod 120,120, 1,507 mod 2,042,040, 13,380 mod 38,798,760. Entries are
   packed into single numbers that the kernel unpacks with `/` and `%`. `levelOK_sound` proves a
   level correct for any data, so only the generated data is checked per modulus. At 2,762,760
   (840·11·13·23) 157 classes remain besides the squares; 63 of them are then proved
   by splitting them modulo Q·2,762,760 for Q = 2, 3, 6 or 17 (`Split.lean`, found by
   `scripts/split_search.py`, built by `split_build.py` and `gen_split.py`), each piece by a
   congruence witness or a polynomial identity; `BigFinal.lean` combines the two.
7. **Fractions**: internally the proofs use the division-free form
   4xyz = n(yz + xz + xy). `eq_iff_rat` (`Basic.lean`) proves it equivalent to the fraction
   form for positive n, x, y, z.

## Further results in the library

These are proved in the same library but are not part of the submitted statement.

| Theorem | Statement |
|---|---|
| `ES_covered` | Extends Mordell: every n ≥ 2 in one of 522 proved subclasses of the six classes modulo 840·q (q prime, 11 ≤ q ≤ 43), or divisible by one of those primes, has a solution. |
| `erdos_242_upto` | Every 2 < n < 100,380,000 has a solution with x < y < z, checked by the Lean kernel. |
| `erdos_242_of_primes` | The conjecture follows from its case for primes in the six classes. |
| `conjecture_iff_erdos_242` | The conjecture as defined here is exactly formal-conjectures' `erdos_242`. |
| `ES_iff_distinct` | For n ≥ 3, repeated denominators make no difference. |
| `ES_typeI_cong`, `ES_typeII_cong` | The two congruence tests, for all parameters. |

Notes on these, so none is read as more than it is:

* **`ES_covered`** splits each exceptional class mod 840·q and proves a subclass whenever a
  Type I/II witness or a polynomial family is found (`Subclasses.lean`). Together these cover
  about 99.24% of the integers in the six classes, leaving about 5.4 integers in every 100,000
  unproved for infinitely many n (`scripts/coverage.py`). For q = 11 this gives Ionascu and
  Wilson's theorem mod 9240; they also searched much larger moduli by computer, so the other
  primes are a formal check of results of that kind rather than new mathematics. Of the 39,391 primes below 20 million in the six classes, 334 are not covered;
  the smallest is 21,841.
* **The verified range** is far below the computer verifications in the literature (Salez,
  2014, to 10^17; Mihnea and Dumitru, 2025, primes to 10^18). Its point is that it is checked
  by the Lean kernel, not that it is large.
* **The reduction to primes** is standard: a solution for m scales to every multiple of m.

## Literature and previous formalizations

**Sources.**

* L. J. Mordell, *Diophantine Equations*, Pure and Applied Mathematics 30, Academic Press,
  London and New York, 1969, pp. 287–290. Some sources date it 1967. Mordell largely reports
  identities due to others.
* K. Yamamoto, On the Diophantine equation 4/n = 1/x + 1/y + 1/z, *Mem. Fac. Sci. Kyushu
  Univ. Ser. A* 19 (1965), 37–47.
* R. C. Vaughan, On a problem of Erdős, Straus and Schinzel, *Mathematika* 17 (1970),
  193–198. Possible counterexamples have density zero.
* C. Elsholtz and T. Tao, Counting the number of solutions to the Erdős–Straus equation on
  unit fractions, *J. Aust. Math. Soc.* 94 (2013), 50–105. The Type I/II classification and
  the obstruction for square classes.
* E. J. Ionascu and A. Wilson, On the Erdős–Straus conjecture, arXiv:1001.1100 (2010).
* S. E. Salez, The Erdős–Straus conjecture: new modular equations and checking up to
  N = 10^17, arXiv:1406.6307 (2014); S. Mihnea and B. C. Dumitru, Further verification and
  empirical evidence for the Erdős–Straus conjecture, arXiv:2509.00128 (2025).
* Recent preprints we read and that do not overlap with the results here: A. Ventas, Modular
  inversion in Mordell classes, arXiv:2610.41027 (2026); B. Dahan, Sieve dimension and search
  depth for the Erdős–Straus conjecture, n ≡ 1 (mod 24), arXiv:2608.24035 (2026);
  M. Bello-Hernández, M. Benito and E. Fernández, A divisor parametrization for the
  Erdős–Straus conjecture, arXiv:2606.10922 (2026).

**Previous formalizations.** A search of public Lean projects on the conjecture (December
2026) found the following. One (domainus/math) proves the prime form of Mordell's reduction;
none proves Mordell's theorem for all n, Ionascu and Wilson's theorems, Salez's counts, or a
result modulo 2,762,760.

* [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/242.lean)
  states the conjecture; our main result uses its exact form.
* [xapqrt/erdos-tracka](https://github.com/xapqrt/erdos-tracka) proves the obstruction (no
  polynomial identities for square classes, following Elsholtz–Tao) and states that the
  constructive direction is not formalized there. This repository supplies that direction
  for the classes mod 840, so the two are complementary.
* [pottertech/erdos-straus-conjecture](https://github.com/pottertech/erdos-straus-conjecture)
  formalizes a reduction to primes ≡ 1 (mod 24) and some classical identities.
* [derekblair/math-proofs](https://github.com/derekblair/math-proofs) proves that infinitely
  many primes in the six classes escape given finite families of progressions.
* [sushaan-k/erdos-straus-lean](https://github.com/sushaan-k/erdos-straus-lean) formalizes an
  exceptional-set bound that depends on cited results stated as hypotheses.
* [domainus/math](https://github.com/domainus/math) (Lean 4.19 with Mathlib, December 2026)
  proves that the conjecture is equivalent to its case for primes in Mordell's six classes mod
  840, with further classical congruence families for those primes; it notes that it does not
  supersede the literature.
* Analytic bounds on the exceptional set have been formalized by Kandukoori, Ramesh and Kumar
  and by Trybushnyi (arXiv:2611.14167, Lean with Mathlib); they do not overlap with the
  residue-class results here.
* [planicrand/erdos-straus-depth-lean](https://github.com/planicrand/erdos-straus-depth-lean)
  proves conditional bounds on Type II search depth.

Novelty beyond this search is not established.

## How this was made

The work was done by an AI agent (Claude, Anthropic) directed by Adeel Husain, who chose the
problem and the goals and is responsible for the repository. The agent wrote the Lean proofs
and the Python search scripts and ran the builds. The statements were checked against
formal-conjectures and the sources above. No mathematician has independently reviewed the
work yet. `formalization.yaml` records these details in structured form.

## Checking it

Requires Lean 4.36.0 (pinned in `lean-toolchain`; `elan` installs it automatically).

```
lake build
```

`ErdosStraus.lean` prints the axioms of the main theorems. A clean build takes about
6 minutes on two cores, almost all of it the kernel checks of the generated certificates. The repository follows the
[Palomar](https://reservoir.lean-lang.org/@PalomarRegistry/PalomarTemplate) registry's layout:
`Challenge.lean` (statement), `Solution.lean` (proof), `comparator.json` and
`formalization.yaml`. `Challenge.lean` is the statement-only surface that Palomar compares
against: its seven theorems end in `sorry` on purpose, as the registry's format requires, and the
`sorry` count in `formalization.yaml` excludes them by the same convention. The proofs are the
identically stated theorems in `Solution.lean`. `lake comparator` checks that the two match and
reports that both the Lean kernel and the independent nanoda kernel accept the solution with only
the standard axioms. CI also prints the axioms of the seven theorems in `Solution.lean` and fails
on `sorryAx` or any other axiom.

What to read first: `Challenge.lean`, then `Basic.lean` and `Distinct.lean`, which connect the
internal definition to the statement. All witnesses, families and certificates were found by
the scripts in `scripts/` and are re-checked by Lean, so the scripts need not be trusted.

## Files

* `Basic.lean`: the internal definition `ES`, `eq_iff_rat`, scaling, even n and n ≡ 3 (mod 4).
* `Distinct.lean`: `ES_iff_distinct`.
* `Congruence.lean`: Type I/II identities, their congruence tests, and `okW_sound`, which turns
  a witness checked against n mod M into a proof for n.
* `Mordell.lean`: the 204 witnesses mod 840 and `mordell`.
* `IonascuWilson.lean`: Ionascu and Wilson's theorems mod 1320 and mod 9240.
* `BigCheck.lean`, `Packed.lean`, `Tree.lean`: the cover checkers and their soundness proofs.
* `Big/`, `Big.lean`: the tree cover modulo 2,762,760; `Split.lean` proves 63 more classes by
  splitting, and `BigFinal.lean` combines the two.
* `Salez4/`, `Salez4.lean`, `Salez4Split.lean`, `Salez4Final.lean` and the same for `Salez5`
  and `Salez6`: Salez's moduli 120,120, 2,042,040 and 38,798,760, built the same way.
* `Poly.lean`: a small verified polynomial library; a polynomial family is data checked by
  `decide`.
* `Subclasses.lean`: subclasses mod 840·q and `ES_covered`.
* `Check.lean`, `Range/`, `Certificates.lean`: the verified range. Each hard n either passes a
  fast test proved to imply `ES_covered`'s hypothesis or carries a compact certificate
  (5,947 in all), split over 12 files to keep memory low.
* `Reduction.lean`: every n ≥ 2 has a prime factor; the reduction to primes.

## Regenerating

`scripts/regenerate.sh` rebuilds the generated files from scratch, puts them in Lean's module
format, prints the coverage figures above and runs `lake build`. It needs Python 3.13 with
the versions in `scripts/requirements.txt`; it takes about five minutes. The searches are
heuristic: `big_pipeline.py` keeps at most `FAMCAP` (default 64) candidate families per class
and reports any class whose candidates all fail. A cap can leave a class unproved; it cannot make
a proof wrong, because Lean checks every family it is given. `scripts/check_reproducible.sh`
regenerates everything in a clean checkout and fails unless the result is identical to the
committed files.

| Script | Purpose |
|---|---|
| `congruence.py` | Type I/II congruence witnesses for residue classes. |
| `families.py` | Polynomial families for classes with no witness. |
| `certs.py` | Compact certificates for individual n. |
| `big_modulus.py`, `big_families.py` | Classes mod 2,762,760 needing families, and the family search. |
| `et_families.py`, `et_construct.py` | Elsholtz–Tao families: which classes they reach, and explicit identities for them. |
| `big_pipeline.py`, `split_fast.py` | Witnesses, family tags, squares and splits for large moduli (numpy). |
| `gen_tree.py` | Writes the tree covers (`Big/`, `Salez4/`–`Salez6/`). |
| `gen_mordell.py`, `gen_sub.py`, `gen_iw.py`, `gen_split.py`, `gen_certs.py` | Write the other Lean files. |
| `gen_big.py`, `gen_packed.py` | Earlier flat cover formats, kept for comparison. |
| `modulize.py` | Lean module headers, as Palomar requires. |
| `coverage.py`, `typeii_cover.py` | The statistics quoted above. |

## License

Apache License 2.0 (`LICENSE`). Cited works keep their own licences.
