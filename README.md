# Erdős–Straus and Erdős Problem 7 in Lean 4

[![build](https://github.com/Adeel-19U/erdos-straus-lean/actions/workflows/build.yml/badge.svg)](https://github.com/Adeel-19U/erdos-straus-lean/actions/workflows/build.yml)

How the repository fits together (packages, trust boundaries, CI, branches): [ARCHITECTURE.md](ARCHITECTURE.md).

This repository holds Lean 4 work on two open problems of Erdős. **Neither is proved here, either way.** What is
here are machine-checked partial results, each using only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`) and checked by an axiom audit in CI.

## Overview

| | Erdős–Straus (Erdős problem 242) | Erdős Problem 7 (odd covering systems) |
|---|---|---|
| Question | For every n > 2, is 4/n = 1/x + 1/y + 1/z with positive integers x < y < z? | Is there a covering system whose moduli are distinct odd integers > 1? |
| Where | repository root (Lean core, no Mathlib) and [`optimality/`](optimality/) (Mathlib) | [`erdos7/`](erdos7/) (Mathlib), independent of the rest |
| Headline | the **eight compared theorems** of `Challenge.lean` (below): Mordell's theorem and its sharpenings, up to 2,720 classes mod 892,371,480 | **every odd covering has lcm ≥ 4,583,103,525** (`odd_covering_lcm_ge_4583103525`; BFF's frontier 218,243,025 extended by Theorem B); every odd covering's lcm has ≥ 6 distinct prime factors (`odd_covering_omega_ge_six`); McNew–Setty's Lemma 4.10 for sets refuted (`not_MSLemma410`) |
| Audit | `build` workflow: the eight theorems, then `scripts/audit_optimality.sh` (323 theorems in `optimality/Audit.lean`); [REVIEW.md](REVIEW.md) | `erdos7` workflow: `scripts/audit_erdos7.sh` (207 theorems in `erdos7/Audit.lean`); [erdos7/README.md](erdos7/README.md) |

### Erdős–Straus

The conjecture (1948) says that for every integer n > 2 there are positive integers x < y < z with

    4/n = 1/x + 1/y + 1/z.

It is open. This repository does **not** prove it. It contains complete, machine-checked Lean 4 proofs of Mordell's
classical partial result, of Ionascu and Wilson's sharpenings of it, and of versions of Ionascu and Wilson's and
Salez's computer sieves with fewer exceptional classes than those searches reported. The main package (the
repository root, with the eight statements) builds on Lean core alone (no Mathlib), with no `sorry` in any proof (the
statement file `Challenge.lean` has them by design; see below); the eight theorems are also replayed in two
independent kernels (`lake comparator` with nanoda, and con-ron). The separate [`optimality/`](optimality/) project
(Mathlib and erdos-tracka) proves, around the eight statements and not among them:

* the reduction to primes in Mordell's six classes (`erdos_242_of_primes`) and the equivalence with Type I/II
  witnesses (`ES_prime_iff_witness`, `conjecture_iff_witnesses`);
* density zero of possible counterexamples (`density_not_ES_zero`, classical) and an explicit count
  (`card_not_ES_le`);
* the exact limits of the covering method: squares of units are never covered (`not_covered_of_unit_square`), no
  finite list of polynomial classes covers all primes (`infinite_primes_not_covered`), no bound on witness size
  works (`no_uniform_witness_bound`), and the τ results in the tables below;
* a conditional result under Schinzel's Hypothesis H, taken as a stated hypothesis (`prop3`), and a bridge to
  Trybushnyi's third-party theorem (`primes_not_ES_density_zero`, in `external/trybushnyi/`).

Computations beyond the Lean development (for example, every hard prime below 10¹² has a solution) are recorded in
the research notes on the branch `research-notes` (`notes/README.md`); they are computed, not proved.

### Erdős Problem 7

[`erdos7/`](erdos7/) states the problem (`OddCoveringExists`, not proved either way) and proves, from the density
lemma up: every odd covering has lcm ≥ 945 (`odd_covering_lcm_ge_945`), then > 100,000 (`odd_covering_lcm_gt_100000`), then ≥ 6,891,885 (`odd_covering_lcm_ge_6891885`, BFF 1986 condition I checked by a kernel search), then ≥ 218,243,025 (`odd_covering_lcm_ge_218243025`, BFF 1987 condition II certified per n, which is BFF's computed frontier;
by Shearer's bound on the coprimality graph and kernel-checked certificates); Berger–Felzenbaum–Fraenkel's 1986
condition I in full (`bff1`), with per-n certificates (`not_covers_lcm_4729725`); core lemmas of their 1987 paper;
the product formula for the independence polynomial (`Z_union_coprime`); and a counterexample to McNew and Setty's
Lemma 4.10 stated for sets (`not_MSLemma410`). Beyond BFF's frontier, Theorem B (slab removal + Shearer, certified per
leaf) and a split kernel range search give lcm ≥ 4,583,103,525 (`odd_covering_lcm_ge_4583103525`, Briefs 140–150). File-by-file table, build and audit
commands: [erdos7/README.md](erdos7/README.md).

The rest of this README is about Erdős–Straus.

## Erdős–Straus: the main results

`Challenge.lean` holds the eight statements offered for audit:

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

theorem ErdosStraus.salez_892371480 (n : Nat) (hn : 2 < n)
    (hsq : ∀ a : Nat, Nat.gcd a 892371480 = 1 → a * a % 892371480 ≠ n % 892371480)
    (h : n % 892371480 ∉ [2,720 classes, listed in Challenge.lean]) : ...
```

In words: for every natural number n > 2 outside the listed classes, there are natural numbers
1 ≤ x < y < z with 4/n = 1/x + 1/y + 1/z.

**For a reviewer: start with [REVIEW.md](REVIEW.md)**, which states what is claimed, the
mathematics behind each step, what has to be trusted and what is new.

In brief:

* **Mordell's theorem** (1969): six exceptional classes mod 840, all squares of units. No
  polynomial identity of the kinds used here covers a square of a unit, so at modulus 840 these
  six cannot be removed; finer moduli only split them further.
* **Ionascu and Wilson** (arXiv:1001.1100): 12 classes mod 1320 and 34 mod 9240, proved here for
  all n > 2. The search found exactly their 34 classes independently.
* **Modulo 2,762,760 = 840·11·13·23**: Ionascu and Wilson report 2,299 classes left by a
  computer search, which they note was not optimal. Here 2,074 are excluded inside Mordell's
  six classes: 1,980 squares of units and 94 listed classes. The same sieve that reproduces
  Salez's counts (below) leaves 2,137 classes here; 63 of them are proved by splitting them by a
  factor 2, 3, 6 or 17. Further splits (Q = 4, 5, 9, 10, 12, 15, 18, 34 on the 94; the primes 7, 11, 13, 19 and 29 to 47 on the original 157)
  proved nothing more (`scripts/analysis/split_search.py`). No optimality is claimed for the 94.
* **Salez's sieve** (arXiv:1406.6307): his sieve leaves 192 classes mod 120,120, 1,507 mod
  2,042,040, 13,380 mod 38,798,760 and 147,348 mod 892,371,480 (his Section 4.1). The
  certificates here leave open exactly those counts; refining some classes once more (by 2, 3 or 6,
  which his sieve never does, or by 19, his next prime, ahead of time) proves a few more, so the theorems exclude 189, 1,489, 13,278 and
  145,280. These are his counts made into theorems, plus that one refinement.
* **Squares of units**: no polynomial identity covers a class that is the square of a unit,
  however finely it is split (REVIEW.md, section 1). This is proved in Lean in
  [`optimality/`](optimality/), a separate Mathlib project in this repository: at each modulus,
  for every class the square hypothesis excludes, and under every finite splitting
  (`not_covered_of_unit_square`). It uses the obstruction formalized in
  [xapqrt/erdos-tracka](https://github.com/xapqrt/erdos-tracka).

`Rat` is Lean core's rationals (Mathlib's `ℚ`). The form is exactly that of `Erdos242.erdos_242`
in [Google DeepMind's formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/242.lean),
with the residue condition added.

## Further results in the library

These are proved in the same library but are not among the eight statements in `Challenge.lean`.

| Theorem | Statement |
|---|---|
| `ES_covered` | Extends Mordell: every n ≥ 2 in one of 522 proved subclasses of the six classes modulo 840·q (q prime, 11 ≤ q ≤ 43), or divisible by one of those primes, has a solution. |
| `erdos_242_of_primes` | The conjecture follows from its case for primes in the six classes. |
| `conjecture_iff_erdos_242` | The conjecture as defined here is exactly formal-conjectures' `erdos_242`. |
| `ES_iff_distinct` | For n ≥ 3, repeated denominators make no difference. |
| `ES_typeI_cong`, `ES_typeII_cong` | The two congruence tests, for all parameters. |
| `card_not_ES_le` (in `optimality/`) | For every X, at most 145,280 · (⌊X / 892,371,480⌋ + 1) integers 1 ≤ n ≤ X have no solution. |
| `density_not_ES_zero` (in `optimality/`) | #{n ≤ X : n has no solution} / X → 0 (classical, Vaughan 1970). |
| `conjecture_iff_witnesses` (in `optimality/`) | The conjecture holds iff every prime in Mordell's six classes has a Type I/II congruence witness (`ES_prime_iff_witness`: for each prime, a solution exists iff a witness does). |
| `ES_neg_one`, `ES_neg_two`, `ES_neg_three`, `ES_neg_seven` (in `optimality/`) | For every prime ℓ with −c a non-residue mod ℓ (c = 1, 2, 3, 7), every n ≡ 1 (mod 24) with n ≡ −c (mod ℓ) has a solution. |
| `erdos_242_lt_1e10`, `ES_lt_1e10`, `ES_lt_10010080080` (library `ErdosStrausRange`, not a default target) | Every 2 < n < 10¹⁰ (indeed every n < 10,010,080,080) has a solution with 1 ≤ x < y < z, checked by the kernel (`decide +kernel`, no `native_decide`): the sieve of `ES_covered` leaves 543,243 such n, each certified by a divisor that the sieve solves or by a Type I/II witness (`ES_lt_of_range`; data from `scripts/es_range_gen.py`, 5.5 MB of Lean; about 25 min to build; audit `scripts/audit_range.sh`). |
| `erdos_242_lt_2e10`, `ES_lt_2e10`, `ES_lt_20020160160` (library `ErdosStrausRange`, `ErdosStrausRange/E11/`, not a default target) | Every 2 < n < 2·10¹⁰ (indeed every n < 20,020,160,160) has a solution with 1 ≤ x < y < z, checked by the kernel with the cheaper design of Brief 142 (`ES_lt_of_rangeU`): the open classes mod 892,371,480 after the 23-mask and the Salez lemma (`ES_salez7`), kernel trial division by `gcd` with prime products below 10⁵, and data only for what is left (about 7,600 entries per 10⁹; generator `scripts/es_range3_gen.py`; about 70 s of build per 10⁹). |
| `primes_not_ES_density_zero` (in `external/trybushnyi/`, third-party) | The primes with no solution have relative density 0 among the primes, from Trybushnyi's theorem as formalized in his package (see the notes below). |

Results about the limits of the covering method (`optimality/`, all stated for Type I/II witnesses
or Elsholtz–Tao family classes, none about whether any n has a solution):

| Theorem | Statement |
|---|---|
| `infinite_primes_not_covered`, `Reason.not_covers_all_primes` | No finite list of classes solvable by polynomials, at any moduli, covers all primes; every reason the certificates use is such a class. |
| `no_uniform_witness_bound` | For every C, infinitely many primes in the six classes have no witness of modulus ≤ C. |
| `two_not_in_witness`, `three_not_in_witness`, `five_not_in_witness`, `thirteen_not_in_witness` | For τ = 2 (every prime ℓ ≥ 7), τ = 3, 5 (ℓ ≥ 11) and τ = 13 (ℓ ∉ {2, 5, 7, 13}), no witness passes on any class agreeing with the point that is τ at ℓ and 1 at every other prime (also for τ⁻¹). |
| `one_not_in_witness` … `thirteen_not_in_witness` (`Xi5/SmallTau.lean`) | The same for every τ = 1, …, 13, at every prime ℓ outside an explicit exceptional list (largest entry 47, for τ = 11); nothing is claimed at the listed ℓ. |
| `two_infinite_primes_no_small_witness` | For every prime ℓ ≥ 7 and every X, infinitely many primes p ≡ 2 (mod ℓ) have no witness of modulus ≤ X. |
| `TauOK.infinite_primes`, `three_infinite_primes_no_small_witness` (and `five_infinite_primes_no_small_witness`, `thirteen_infinite_primes_no_small_witness`) | The same for τ = 3, 5 (ℓ ≥ 11) and 13 (ℓ ∉ {2, 5, 7, 13}), and for every τ ≤ 13 at its non-exceptional ℓ. |
| `prop3` | Assuming Schinzel's Hypothesis H for explicit linear forms (a stated hypothesis, not an axiom): for every finite set E, infinitely many primes in the six classes have no witness using any e ∈ E. |

Notes on these, so none is read as more than it is:

* **`ES_covered`** splits each exceptional class mod 840·q and proves a subclass whenever a
  Type I/II witness or a polynomial family is found (`Subclasses.lean`). Together these cover
  about 99.24% of the integers in the six classes. Since the six classes are 6/840 of all
  integers, the integers not covered have density about 5.4·10⁻⁵, and there are infinitely many
  of them (`scripts/coverage.py`). For q = 11 this gives Ionascu and
  Wilson's theorem mod 9240; they also searched much larger moduli by computer, so the other
  primes are a formal check of results of that kind rather than new mathematics. Of the 39,391 primes below 20 million in the six classes, 334 are not covered;
  the smallest is 21,841.
* **The reduction to primes** is standard: a solution for m scales to every multiple of m.
* **The density bound** (`optimality/Density.lean`, Mathlib) is counting on top of the theorem
  mod 892,371,480: a possible counterexample lies in one of its 142,560 classes of squares of units
  or 2,720 listed classes, and each class has at most ⌊X / 892,371,480⌋ + 1 members up to X. That
  possible counterexamples have density zero is classical (Vaughan 1970), with far stronger
  bounds since; the fraction here, about 1.63·10⁻⁴, does not even tend to zero. What is new is
  only that this explicit bound is checked by the Lean kernel from the certificate. (Density zero
  itself, #{n ≤ X : ¬ES n} = o(X), is proved separately in `optimality/Density/Zero.lean` through
  one explicit family; it does not use the certificate.) The
  subclasses of `ES_covered` would give a smaller constant (about 5.4·10⁻⁵, computed, not
  proved); this one is simply the one `ES_salez7` gives directly.
* **The witness results** (`optimality/Optimality/Witness.lean`) are reformulations: they prove
  nothing about any prime that is not already known.
* **The third-party result** rests on V. Trybushnyi's unrefereed theorem (arXiv:2611.14167) as
  formalized in his own Lean package (Lean 4.22, Mathlib v4.22), which is not copied here. The
  `trybushnyi` workflow downloads it pinned by SHA-256, builds it, and compiles our bridge files
  `external/trybushnyi/*.lean` inside it; the bridge proves that his `MyRep 4` is our `ES`
  (`ES_iff_MyRep`). See [`external/trybushnyi/README.md`](external/trybushnyi/README.md).
* **The limits of the method** say that this way of proving the conjecture (finitely many
  identities, or witnesses of bounded size) cannot cover all primes; the primes they leave may
  still have solutions, and by `ES_prime_iff_witness` they do iff they have a witness of some
  larger modulus. Details in [`optimality/README.md`](optimality/README.md).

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
  the obstruction for squares of units.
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
  polynomial identities for squares of units, following Elsholtz–Tao) and states that the
  constructive direction is not formalized there. This repository supplies that direction,
  and its `optimality/` project uses erdos-tracka for the squares of units excluded here.
* [pottertech/erdos-straus-conjecture](https://github.com/pottertech/erdos-straus-conjecture)
  formalizes a reduction to primes ≡ 1 (mod 24) and some classical identities.
* [derekblair/math-proofs](https://github.com/derekblair/math-proofs) proves that infinitely
  many primes in the six classes escape given finite families of progressions, under explicit
  local quadratic hypotheses on each progression (`es_crt_escape`).
* [sushaan-k/erdos-straus-lean](https://github.com/sushaan-k/erdos-straus-lean) (S. Kandukoori,
  S. Ramesh and P. Kumar, [An improved bound for the exceptional set of the Erdős–Straus
  equation](https://sushaan-k.github.io/erdos-straus/)) formalizes an exceptional-set bound that
  depends on cited results stated as hypotheses.
* [domainus/math](https://github.com/domainus/math) (Lean 4.19 with Mathlib, December 2026)
  proves that the conjecture is equivalent to its case for primes in Mordell's six classes mod
  840, with further classical congruence families for those primes; it notes that it does not
  supersede the literature.
* Trybushnyi (arXiv:2611.14167, Lean with Mathlib) formalizes analytic bounds on the exceptional
  set; like the previous entry, it does not overlap with the residue-class results here.
  `external/trybushnyi/` (not vendored; built inside his package by a CI workflow) connects his
  statement to our `ES` and derives that the primes failing ES have relative density 0 among
  primes; that rests on his unrefereed theorem as formalised in his package.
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

`ErdosStraus.lean` prints the axioms of the main theorems. A clean build takes about 100 seconds
on two cores (1 min 44 s on a two-core sandbox and 1 min 37 s on a GitHub runner, December 2026),
almost all of it the kernel checks of the generated certificates, about four fifths of the CPU time
for the certificate mod 892,371,480. The repository follows the
[Palomar](https://reservoir.lean-lang.org/@PalomarRegistry/PalomarTemplate) registry's layout:
`Challenge.lean` (statement), `Solution.lean` (proof), `comparator.json` and
`formalization.yaml`. `Challenge.lean` is the statement-only surface that Palomar compares
against: its eight theorems end in `sorry` on purpose, as the registry's format requires, and the
`sorry` count in `formalization.yaml` excludes them by the same convention. The proofs are the
identically stated theorems in `Solution.lean`. `lake comparator` checks that the two match and
reports that both the Lean kernel and the independent nanoda kernel accept the solution with only
the standard axioms. CI also prints the axioms of the eight theorems in `Solution.lean` and fails
on `sorryAx` or any other axiom.

GitHub Actions runs six workflows (`.github/workflows/`; table in section 4 of
[REVIEW.md](REVIEW.md)): `build` (every push except to `research-notes`: root build, the axiom audit of the eight
theorems, the `optimality/` build and its axiom audit; about 2–4 minutes with the build cache), `independent-kernels`
(`replay.yml`: `lake comparator` and con-ron, on pushes that touch the compared package; about 4 minutes), `xi5` (the
Xi5 certificate library of `optimality/`, about 15–25 minutes, on pushes that touch it), `trybushnyi` (the
third-party package and our bridge, on pushes that touch `external/trybushnyi/`), `erdos7` (the `erdos7/` package and
its axiom audit, about 8 minutes, on pushes that touch it) and `reproducible` (weekly regeneration check).

What to read first: `Challenge.lean`, then `Basic.lean` and `Distinct.lean`, which connect the
internal definition to the statement. All witnesses, families and certificates were found by
the scripts in `scripts/` and are re-checked by Lean, so the scripts need not be trusted.

## Files

See section 6 of [REVIEW.md](REVIEW.md) for a map of the Lean files, and
[`optimality/README.md`](optimality/README.md) for the theorems of `optimality/`. In short:

| Path | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean`, `ErdosStraus.lean`, `ErdosStraus/` | The main package (Lean core): the eight statements, the checkers and the generated certificates. |
| `optimality/` | A separate Mathlib project: limits of the method, density, witnesses, parity rules, and the `Xi5` library. |
| `external/trybushnyi/` | Bridge files compiled inside Trybushnyi's third-party package by the `trybushnyi` workflow. |
| `erdos7/` | Erdős Problem 7, a separate Mathlib project; see [erdos7/README.md](erdos7/README.md). |
| `contrib/` | A patch offered to formal-conjectures (not submitted); see `contrib/README.md`. |
| `scripts/` | Generators and searches; `scripts/xi5/` writes the Xi5 certificates. |
| `attic/` | Retired files kept for history (one-off scripts, duplicate tools, Palomar checks); nothing builds or runs them. See `attic/README.md`. |

## Regenerating

`scripts/regenerate.sh` rebuilds the generated files from scratch, puts them in Lean's module
format, prints the coverage figures above and runs `lake build`. It needs Python 3.13 with the
versions in `scripts/requirements.txt`. All stages take about 20 minutes, most of it the
search mod 892,371,480. A single stage can be rerun by name, for example
`NOBUILD=1 scripts/regenerate.sh tree`; the header of the script lists each stage with its
inputs and outputs.

The searches are heuristic: `big_pipeline.py` keeps at most `FAMCAP` (default 64) candidate
families per class and reports any class whose candidates all fail. A cap can leave a class
unproved; it cannot make a proof wrong, because Lean checks every family it is given.
`scripts/check_reproducible.sh` regenerates everything in a clean checkout and fails unless the
result is identical to the committed files.

| Script | Purpose |
|---|---|
| `regenerate.sh` | The single regeneration path: runs the scripts below in named stages, then `lake build`. |
| `congruence.py`, `families.py` | Congruence witnesses and polynomial families. |
| `big_pipeline.py` | Witnesses, Elsholtz–Tao families and square roots for large moduli (numpy). |
| `gen_tree.py`, `sync_statement.py` | Write the tree certificates, and copy each list of listed classes into the statements. |
| `gen_mordell.py`, `gen_sub.py`, `gen_iw.py` | Write the other generated Lean files. |
| `modulize.py`, `coverage.py` | Lean module headers (Palomar); the coverage figures quoted above. |
| `check_reproducible.sh` | Regenerate in a clean checkout and compare. |
| `analysis/` | Searches behind statistics quoted in the text (Elsholtz–Tao reach, split searches); older one-off searches are in `attic/scripts/analysis/`. |
| `audit_optimality.sh`, `audit_erdos7.sh` | Axiom audits of the theorems listed in `optimality/Audit.lean` and `erdos7/Audit.lean` (run in CI). |
| `stmtdump/` | Dump the elaborated statements of the audited theorems (and the eight compared ones), to check that a change leaves them identical. |
| `xi5/` | Generators of the Xi5 certificates (`gen.py`) and of the limit-set certificates (`gen_limit_cert.py`); CI checks both regenerate identically. |

## License

Apache License 2.0 (`LICENSE`). Cited works keep their own licences.
