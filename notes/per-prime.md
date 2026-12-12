# Scouting the per-prime attack (Brief 15)

Branch `delegate/per-prime`. Track C of `claude/ROADMAP.md`: from "each prime p has its own
witness" towards a proof. Nothing here proves the conjecture or any new case of it.

Labels: **[Lean]** proved in this repository; **[paper]** an argument written out here, not
checked in Lean; **[lit]** a published or preprint result, as read (I have not checked the
proofs); **[computed]** exhaustive computation in the stated range; **[computed, bounded]** a
bounded search; **[heuristic]** not a proof.

## 0. Answer, in short

* **Data [computed].** Every prime p < 10¹¹ with p mod 840 in Mordell's six classes
  (128,671,219 primes) has a `witOK` witness of both kinds. Two quantities behave very differently:
  * the **least e** is tiny and barely grows: it is 3 for most primes (80% in the decade
    10¹⁰), its maximum is 59 below 10⁹ (p = 118,801) and 71 below 10¹¹ (p = 2,927,257,369), and the share of primes needing e > 3 *falls* slowly with p;
  * the **least ab** (so least modulus 4ab of a Type II witness, or 4ab of the Type I condition) has
    a stable mean (≈ 39 from 10⁶ to 10¹¹) but records that keep growing: 3,657 (p = 278,893,729), 5,777 (1.8·10⁹), 7,181 (1.2·10¹⁰), 11,730 (p = 81,861,605,281).
* **Lower bound [paper, from Lean pieces + lit].** For a prime p ≡ 1 (mod 4), every witness of either
  kind has ab a quadratic non-residue mod p, so ab has a prime factor q ≥ n₂(p), the least
  quadratic non-residue of p (§4). By Graham–Ringrose, infinitely many primes in the hard classes
  need ab ≫ log p · log log log p. So the least witness is unbounded, and no bound on the witness
  better than the least non-residue can hold. In the data, ab ≥ n₂(p) always (0 exceptions), and
  ab = n₂(p) for about a third of the primes.
* **Which primes are hard, and X [computed].** Large witnesses go with (1) a large least
  non-residue ℓ = n₂(p) and, more sharply, (2) p mod ℓ lying in S_ℓ, the residues mod ℓ of the
  hard core H_ℓ of Brief 6. For ℓ = 11, 19, 29, 41, 43 the top 5% of primes by least ab all have
  p mod ℓ ∈ S_ℓ, and for ℓ = 11, 19, 29 every prime with p mod ℓ ∉ S_ℓ has ab ≤ 6ℓ. At ℓ = 17,
  S₁₇ = {5, 7}: these are exactly the residues of ξ₅, ξ₇ (Brief 3). So the hardest primes are the
  ones that sit near the near-squares of Track A, i.e. near X.
* **Literature [lit].** No per-prime lower bound for f(p) is known (only averages, a density-one
  bound f(p) ≫ (log p)^0.549, and lower bounds for infinitely many primes). No conditional proof of
  Erdős–Straus under GRH or Elliott–Halberstam was found. Recent unrefereed preprints (Nov 2026)
  claim better exceptional-set exponents (5/7, 3/4).
* **Assessment.** Target 1 (explicit infinite families) is within reach, and largely classical.
  Target 2 (a conditional theorem under a standard hypothesis) is **not** within reach: standard
  hypotheses control averages or one character, while ES(p) is a statement about the divisors of
  the particular integers p + e and ep + 1. Target 3 (density) is where the literature is moving.
  The first concrete theorem I propose is the **witness lower bound** of §4 in Lean (small, uses
  existing files), then **density zero of the exceptions** in Lean (§5).

## 1. Setting

For a prime p, a `witOK` witness (Congruence.lean) is

* kind 2, (2, a, b, e): e | a + b and 4ab | p + e (Type II; modulus 4ab);
* kind 1, (1, a, b, c): p(a + b) + c ≡ 0 (mod 4abc) (Type I; modulus 4abc). For a prime this is
  e | a + b, c = (a + b)/e and 4ab | ep + 1 [paper: p(a+b) + c = c(ep + 1)].

Both need e ≡ 3 (mod 4) when p ≡ 1 (mod 4). Every solution for a prime gives such parameters
(`typeI_params`, `typeII_params`, `optimality/Optimality/PrimeConstraint.lean`) [Lean], and each
witness gives a solution (`witOK_sound`) [Lean]; Brief 14 joins the two.

For each prime p in Mordell's six classes {1, 121, 169, 289, 361, 529} mod 840 I computed:

| name | meaning |
|---|---|
| eII, eI | least e with a Type II / Type I witness (any a, b) |
| PII, PI | least ab with a Type II / Type I witness (any e) |
| least e, least ab | min over the two kinds |
| Mmin | least `witOK` modulus over both kinds (4ab, or 4abc) |
| n₂, q₂ | least and second least prime that is a non-residue mod p |

## 2. Data [computed]

### 2.1 Method and checks

`scripts/analysis/least_witness.c` (C, 2 cores). Primes by a segmented sieve. Least ab: scan
P = ab = 1, 2, … and all a ≤ b with ab = P; Type II needs e = (−p mod 4P) to divide a + b, Type I
needs a divisor e ≡ 3 (mod 4) of a + b with 4P | ep + 1. Only P that are non-residues mod p are
scanned (justified by §4, a theorem whose ingredients are in Lean). Least e: for e = 3, 7, 11, …
factor (p + e)/4 and (ep + 1)/4 (trial division + Pollard rho, Miller–Rabin with 12 bases, exact
for 64-bit) and test all pairs a ≤ b with ab | m. Every witness found is re-checked from the
definition before it is printed.

Checks:
* `scripts/analysis/check_least_witness.py`: a plain Python brute force (no non-residue
  pruning, no tables, trial-division divisors) reproduces eII, eI, PII, PI exactly for 397 primes
  sampled evenly below 10⁹ and for all 20 record primes below 10⁹. 0 mismatches.
* p < 10⁹: full output (1,587,581 primes, 20 s on 2 cores).
* 10⁹ ≤ p < 10¹¹: same program, streamed through `aggregate_witness.awk` (histograms per decade
  and all primes with least ab ≥ 1500, least e ≥ 39, Mmin ≥ 20000 or n₂ ≥ 67), 36 min on 2 cores.

Caps: least-ab search to P ≤ 200,000 and least-e search to e ≤ 100,000; never reached.

### 2.2 Per decade

`notes/per-prime-data/decades.tsv` (decade d means 10^d ≤ p < 10^(d+1)):

| decade | primes | meanP | medP | P99 | maxP | meanE | maxE | share_e3 | mean_n2 | max_n2 |
|---|---|---|---|---|---|---|---|---|---|---|
| 3 | 27 | 23.22 | 17 | 69 | 69 | 5.370 | 15 | 0.6296 | 12.04 | 17 |
| 4 | 246 | 32.98 | 22 | 220 | 318 | 5.634 | 31 | 0.5894 | 12.93 | 29 |
| 5 | 2097 | 38.01 | 23 | 226 | 610 | 5.381 | 59 | 0.6285 | 13.42 | 37 |
| 6 | 18143 | 37.32 | 23 | 217 | 1133 | 4.789 | 35 | 0.6906 | 13.62 | 53 |
| 7 | 158955 | 38.40 | 23 | 230 | 2388 | 4.500 | 47 | 0.7281 | 13.72 | 67 |
| 8 | 1408113 | 38.69 | 23 | 230 | 3657 | 4.279 | 51 | 0.7585 | 13.77 | 83 |
| 9 | 12628126 | 38.80 | 23 | 230 | 5777 | 4.109 | 71 | 0.7835 | 13.79 | 97 |
| 10 | 114455512 | 38.87 | 23 | 233 | 11730 | 3.978 | 71 | 0.8039 | 13.79 | 107 |

(P = least ab, E = least e; P99 = 99th percentile; share_e3 = share with least e = 3.)

Records of the least ab and the least e: `notes/per-prime-data/records.tsv`. Plot:
`notes/per-prime-data/least-witness.png` (least ab and least e against log p).

### 2.3 Growth

* **Least e stays small.** Its maximum is 59 below 10⁹ (p = 118,801) and 71 below 10¹¹ (p = 2,927,257,369). The share of primes with least e = 3 rises with p (0.69, 0.73, 0.76, 0.78, 0.80 for the decades 10⁶ to 10¹⁰) and the mean falls (4.79 to 3.98). This fits the heuristic that e = 3 fails only when
  (p + 3)/4 has no prime factor ≡ 2 (mod 3) (Type II with a = 1, b = q; probability ≍ (log p)^(−1/2),
  Landau) and the Type I analogue fails too; the failures for different e are close to
  independent [heuristic]. The share with least e > 3 is 0.31, 0.27, 0.24, 0.22, 0.20 for the
  decades 10⁶ to 10¹⁰, falling steadily, as such a sieve heuristic predicts.
* **Least ab: bounded on average, unbounded at the top.** The mean stays near 39 and the median
  at 23 from 10⁶ to 10¹¹, but the record grows: records 3,657, 5,777, 7,181, 7,366, 11,730 at p = 2.8·10⁸, 1.8·10⁹, 1.2·10¹⁰, 6.5·10¹⁰, 8.2·10¹⁰. Divided by log³p these are 0.50, 0.60, 0.57, 0.48, 0.74, so in this range the records grow roughly like log³p, while the 99th percentile stays at 217–233. Below 10⁹ the ratio of the least ab
  to n₂² has median 0.12 and maximum 19.9 (to n₂·q₂: median 0.09, maximum 16.8); below 10¹¹ the
  maximum of ab/n₂² is 44.2, so this ratio is not bounded by a fixed small constant in the data.
* **Least `witOK` modulus.** Mmin ≤ 37,848 for p < 10⁹ (at p = 938,327,329) and 79,748 (p = 56,459,111,809) below 10¹¹,
  far below the 4p² of Brief 14.

### 2.4 Which primes need the largest witnesses

Below 10⁹ (full data):

* **ab ≥ n₂(p) always** (0 exceptions among 1,587,581 primes; this is the theorem of §4), with
  equality for 32.6%. Mean least ab rises with n₂: 27.6 (n₂ = 11), 39 (13), 47 (17), 63 (19),
  71 (23), 85 (29), 104 (31), 117 (37), 121 (41), 134 (43), 140 (47).
* But the largest n₂ do **not** give the largest witnesses: p = 898,716,289 has n₂ = 83 (the
  record below 10⁹), least e = 3 and least ab = 89 = q₂. The record ab = 3657 (p = 278,893,729)
  has n₂ = 23.
* **The residue mod n₂ decides.** Take ℓ = n₂(p) and compare p mod ℓ with S_ℓ, the residues mod ℓ
  of the hard core H_ℓ (classes mod 840ℓ, near-square at ℓ, with no reason at a modulus dividing
  840ℓ; `notes/hard-cores.json` on research-notes). Primes with n₂ = ℓ, top 5% by least ab:

| ℓ | primes with n₂ = ℓ | S_ℓ | top-5% share in S_ℓ ÷ base share | outside S_ℓ |
|---|---|---|---|---|
| 11 | 794,792 | {2, 6} | 2.50 | 0.00 |
| 13 | 396,771 | {2, 7} | 1.06 | 0.97 |
| 17 | 198,747 | {5, 7} | 2.67 | 0.44 |
| 19 | 99,633 | {2, 3, 10, 13} | 2.25 | 0.00 |
| 23 | 49,664 | {5, 14} | 2.10 | 0.76 |
| 29 | 24,740 | 8 residues | 1.75 | 0.00 |
| 31 | 12,215 | 8 residues | 1.74 | 0.18 |
| 37 | 5,899 | 10 residues | 1.13 | 0.84 |
| 41 | 2,820 | 14 residues | 1.42 | 0.00 |
| 43 | 1,318 | 16 residues | 1.32 | 0.00 |

  For ℓ = 11, 19, 29, 41, 43 the top 5% lie entirely in S_ℓ. For ℓ = 11, 19, 29 every prime with
  p mod ℓ ∉ S_ℓ has least ab ≤ 2ℓ, 6ℓ, 3ℓ respectively, and 50–67% have ab = ℓ (witness with
  (a, b) = (1, ℓ) or similar); for p mod ℓ ∈ S_ℓ, ab = ℓ never occurs. At ℓ = 13, 17, 23 the
  separation is weaker: there H_ℓ removes classes by polynomial families (kinds 5–10) whose
  Type I/II witness depends on p and can be large. ℓ = 13 shows no enrichment, which fits the
  different nature of the 13-lineage (STATUS: the 3361 survivors sit in one I2 class with 31).
* **At 17 this is ξ₅, ξ₇.** Among primes with n₂ = 17 and least ab ≥ 200 (3,844 primes), p mod 17
  is 5 or 7 for 75% (base rate 25%), 3 or 6 for the rest, and never 10, 11, 12 or 14. The level-1
  survivors of ξ(u) at 17 are exactly u ≡ 5, 7 (Brief 3). So the primes that need large witnesses
  are the integers closest (in the profinite sense) to the points of X found in Track A: a
  non-residue only at ℓ for all small primes, with the residue at ℓ in the surviving set.
* Weaker signals: among the top 0.1% by least ab, p ≡ 1 (mod 840) has share 0.285 against 1/6,
  and the least prime q ≠ n₂ with p ≢ 1 (mod q) is 11 or 13 for 25% (against 15%). Being 1 at
  more small primes ("1 elsewhere", like ξ₅) makes witnesses larger.

**10⁹ ≤ p < 10¹¹ (extremes file, primes with least ab ≥ 1500: 4,113).** Still ab ≥ n₂ in every
case. Of the 4,091 whose n₂ has a hard-core table (ℓ ≤ 61), 3,362 (82%) have p mod ℓ ∈ S_ℓ, and
for ℓ = 11, 19, 29, 41, 43, 61 all of them do. With n₂ = 17 the residues mod 17 are 7 (171),
5 (163), 3 (88), 6 (72), and again never 10, 11, 12, 14. The largest n₂ is 107
(p = 40,094,470,441), with least e = 3 and least ab = 197.

## 3. Literature [lit, as read; proofs not checked]

### (i) The number of solutions f(p), per prime

* Elsholtz and Tao, *Counting the number of solutions to the Erdős–Straus equation on unit
  fractions*, J. Aust. Math. Soc. 94 (2013) 50–105, https://arxiv.org/abs/1107.1010. Average:
  N log²N ≪ Σ_{p ≤ N} f(p) ≪ N log²N log log N; f(p) = O(log³p log log p) for a set of primes of
  density close to 1; f(p) ≪ p^(3/5 + o(1)) for all p. Lower bound for a density-one set of primes:
  f(p) ≫ (log p)^0.549 (as cited by Elsholtz–Planitzer). **No lower bound for every p.** Their key
  remark: a method that proves f_I(p) > 0 or f_II(p) > 0 must fail when p is replaced by an odd
  square, which rules out finite covering congruences and the circle method. This is the
  per-prime form of our wall, and §4 is its quantitative version.
* Elsholtz and Planitzer, *The number of solutions of the Erdős–Straus equation and sums of k unit
  fractions*, Proc. Roy. Soc. Edinburgh A, https://arxiv.org/abs/1805.02945 (2018). In every reduced
  class e mod f there are infinitely many primes with
  f(p) ≫ exp((5 log 2/(12·lcm(4, f)) + o(1)) log p / log log p). Construction: choose k, primes
  q₁, …, q_r ≡ −M/m (mod k), and a prime p ≡ −k modulo M·q₁⋯q_r by a Linnik-type theorem
  (Chang's exponent for smooth moduli); then p + k has many divisors of the right shape.
* Pomerance and Weingartner, *Exceptions to the Erdős–Straus–Schinzel conjecture*, preprint (Nov
  2025), https://arxiv.org/abs/2511.16817. For m/n with m large there are exceptions
  n > exp(m^(1/3−ε)); heuristic: model f(p) as Poisson with mean ≍ log³p/m, so a given prime fails
  with "probability" exp(−log³p/m). Remark: every prime below 10¹³ has a Type II solution for m = 4.
  (Our data agree: Type II always exists below 10¹¹.)
* Mihnea and Dumitru, *Further verification and empirical evidence for the Erdős–Straus
  conjecture*, preprint (2025), https://arxiv.org/abs/2509.00128: verification to 10¹⁸ and data on
  f(p). (A review notes the claim rests on an under-documented primality step.)

### (ii) Divisors of shifted primes in residue classes

What the Type II condition needs is a divisor of p + e in a class (4ab | p + e with e | a + b);
for Type I, of ep + 1. Averages over p of such divisor counts are the Titchmarsh divisor problem:

* Titchmarsh (1930, under GRH), Linnik, Rodriquez (1965), Halberstam (1967): Σ_{p ≤ x} τ(p − a)
  ~ C(a) x (cited in Wang, https://arxiv.org/abs/2406.12283).
* Fouvry, *Sur le problème des diviseurs de Titchmarsh*, J. reine angew. Math. 357 (1985); and
  Bombieri, Friedlander and Iwaniec, *Primes in arithmetic progressions to large moduli*, Acta Math.
  156 (1986) 203–251: secondary terms and level of distribution beyond 1/2 for fixed residue.
* Fiorilli, *On a theorem of Bombieri, Friedlander and Iwaniec*, https://arxiv.org/abs/1108.0439:
  a Bombieri–Vinogradov theorem for the Titchmarsh divisor problem in progressions.
* Drappeau, *Sums of Kloosterman sums in arithmetic progressions, and the error term in the
  dispersion method*, Proc. LMS 114 (2017); Drappeau and Topacogullari, *Combinatorial identities and
  Titchmarsh's divisor problem for multiplicative functions*, Algebra Number Theory 13 (2019),
  https://arxiv.org/abs/1807.09569; Assing, Blomer and Li, *Uniform Titchmarsh divisor problems*,
  Adv. Math. 393 (2021), https://arxiv.org/abs/2005.13915.

All of these are **averages over p**. They give the size of Σ_p f(p) and bounds for exceptional
sets (Elsholtz–Tao use them), but by their nature they say nothing about a single p.

### (iii) Conditional results

* I found **no** proof of Erdős–Straus, or of the case of primes, conditional on GRH,
  Elliott–Halberstam or a similar standard hypothesis (searches for GRH/EH with Erdős–Straus found
  only unrelated or non-research pages).
* The relevant conditional facts are about the obstruction: the least non-residue satisfies
  n₂(p) ≤ 2 log²p under GRH (Ankeny, Bach), n₂(p) ≪ p^(1/(4√e)+ε) unconditionally (Burgess), and
  n₂(p) ≥ c log p log log log p for infinitely many p (Graham–Ringrose 1990), Ω(log p log log p)
  under GRH (Montgomery). Sources: *Quadratic non-residues in short intervals*, https://arxiv.org/abs/1311.7016;
  *Vinogradov's conjecture and beyond*, https://arxiv.org/abs/2111.05219; Treviño, *The Burgess
  inequality and the least k-th power non-residue*, https://arxiv.org/abs/1412.3062.
* Bright and Loughran, *Brauer–Manin obstruction for Erdős–Straus surfaces*, Bull. LMS 52 (2020)
  746–761: the quadratic condition (Yamamoto 1965) is the Brauer–Manin obstruction to strong
  approximation; it explains which classes cannot be covered, not whether integers have solutions.

### (iv) Infinite families of hard-class primes with a solution, beyond polynomial families

* Classical (implicit in Mordell, Vaughan, Elsholtz–Tao): for each e ≡ 3 (mod 4), every prime p
  such that (p + e)/4 has a divisor b ≡ −1 (mod e) has a Type II solution with a = 1. For e = 3:
  every p such that (p + 3)/4 has a prime factor ≡ 2 (mod 3). This is an infinite union of
  congruence classes (one per prime q), not a finite union of polynomial families, and it contains
  all but O(x (log x)^(−3/2)) of the primes up to x (standard upper-bound sieve of dimension 1/2
  on shifted primes; I have not written the proof out). In the data, 49% of hard primes below 10⁹ use e = 3 with Type II.
* Elsholtz–Planitzer (above): primes p ≡ −k modulo a growing product of primes, in every residue
  class, with many solutions.
* Dahan, *Sieve dimension and search depth for the Erdős–Straus conjecture, n ≡ 1 (mod 24)*,
  preprint (Nov 2026), https://arxiv.org/abs/2608.24035: the witness system "s | an + u,
  s ≡ −1 (mod 4ua)" at depth J; |E₂(N; J)| ≪_J N/(log N)^(1 + 𝔄(J)/2) where 𝔄(J) counts coprime
  pairs in [1, J]²; it lists 14 primes below 5·10⁹ with no witness with a = 1.
* No paper I found gives an explicit infinite family of hard-class primes that is not, in the end,
  a union of congruence classes (with fixed or growing moduli).

### Density (Track C target 3)

* Vaughan, *On a problem of Erdős, Straus and Schinzel*, Mathematika 17 (1970) 193–198: at most
  N exp(−c log^(2/3) N) integers n ≤ N fail.
* Dahan, *Composite witness sieves, Kneser–Plancherel containers, and the exponent 5/7 for the
  Erdős–Straus conjecture*, preprint (Nov 2026), https://arxiv.org/abs/2611.08717: claims exponent
  5/7 unconditionally (composite witnesses, Bombieri–Vinogradov).
* Trybushnyi, *The exponent 3/4 for the exceptional sets of the equations K/n = 1/x + 1/y + 1/z*,
  preprint (Nov 2026), https://arxiv.org/abs/2611.14167: claims N exp(−c((log N)³/K)^(1/4)) for
  4 ≤ K ≪ (log N)³, by a sieve over Type II classes with cluster expansions; says the proof is
  checked in Lean 4 (I did not find the repository link in the part of the paper I read).

These two are three to five weeks old and unrefereed.

## 4. The witness lower bound [paper; ingredients in Lean]

**Claim.** Let p ≡ 1 (mod 4) be prime and w a `witOK` witness for p (kind 1 or 2, any M). Then
ab is a quadratic non-residue mod p. Hence ab has a prime factor q with (q/p) = −1, so
q ≥ n₂(p), and the modulus of w is at least 4·n₂(p).

*Proof.* Kind 2, (a, b, e): `ES_typeII` builds x = abd, y = acdp, z = bcdp with c = (a+b)/e,
d = (p+e)/(4ab). Then (y/p)(z/p) = ab(cd)². Kind 1, (a, b, c): `ES_typeI` builds x = abdp,
y = acd, z = bcd, so yz = ab(cd)². By `typeII_constraint` / `typeI_constraint` [Lean], the
Legendre symbol of −ab(cd)² mod p is −1; in particular p ∤ cd. Since p ≡ 1 (mod 4), (−1/p) = 1,
so (ab/p) = −1. By multiplicativity some prime q | ab has (q/p) = −1. ∎

(The quadratic condition is Yamamoto's; stating it as "witness ≥ least non-residue" I have not
seen in the literature, but it is an immediate reformulation and is probably folklore.)

**Corollaries.**
1. [paper, Lean-ready] For every N there are infinitely many primes p ≡ 1 (mod 840) all of whose
   witnesses have a prime factor of ab that is ≥ N. Take p ≡ 1 (mod 4·∏_{q<N} q) (Dirichlet,
   `Nat.infinite_setOfPred_prime_and_modEq` in Mathlib); by reciprocity every q < N is a residue.
2. [lit + paper] By Graham–Ringrose, infinitely many primes have n₂(p) ≥ c log p log log log p.
   Their primes are residues mod every small prime, so they lie in Mordell's six classes (the six
   classes are exactly the unit squares mod 840). So infinitely many hard-class primes need
   ab ≥ c log p log log log p, and (Montgomery) ab ≫ log p log log p under GRH.
3. For Brief 14: a bound "M ≤ B(p)" valid for all p must have B(p) ≥ 4 n₂(p), so B cannot be
   O(log p). Nothing rules out B(p) = O(log⁴ p) or similar, and the data (§2.3) are far below.

**What it does not give.** The least e is not constrained: e = 3 works for primes with huge n₂
(p = 898,716,289: n₂ = 83, e = 3, ab = 89). The obstruction lives in a and b only.

## 5. Assessment of the Track C targets

**Target 1, explicit infinite families: within reach; mostly classical.** Families like
F_e = {p : (p + e)/4 has a divisor ≡ −1 (mod e)} are explicit, infinite, not finite unions of
polynomial families, and cover a proportion 1 − O((log p)^(−1/2)) of hard primes each. Their
solvability is one line from `ES_typeII_cong`. What would be new: (a) the Lean statements; (b)
families aimed at the hard residues S_ℓ of §2.4, e.g. a parametric family in ℓ covering every
class mod 840ℓ that is a near-square at ℓ and outside H_ℓ with ab ≤ Cℓ (the data suggest
C = 6 works for ℓ = 11, 19, 29, but not for 13, 17, 23, where polynomial families are needed).

**Target 2, a conditional theorem: not within reach in any honest form.** GRH, EH and their
relatives control averages over p (Titchmarsh-type sums, exceptional sets) or one character mod
p (least non-residue). ES(p) is a statement about the multiplicative structure of the specific
integers p + e and ep + 1 for e ≤ some bound; no standard conjecture controls that for every p.
The only conditional input I can see is the necessary side: under GRH the obstruction prime
(§4) can be taken ≤ 2 log²p. To turn this into a sufficient condition one would need, for
example, "(C) every hard prime has a witness with ab ≤ C·n₂(p)²" [data: the largest ratio is
19.9 below 10⁹ and 44.2 below 10¹¹, so a fixed C is doubtful; an extra log factor may be
needed]; GRH + (C) would give witnesses with 4ab ≪ log⁴ p. But (C) is as hard as the
conjecture, so this is a reformulation, not a theorem. A heuristic in the Poisson model
(Elsholtz–Tao, Pomerance–Weingartner) says a counterexample is "probability" exp(−c log³ p),
consistent with all data.

**Target 3, density: where progress is being made.** The classical bound is Vaughan's
N exp(−c log^(2/3) N); two November 2026 preprints claim exponents 5/7 and 3/4 (one with a Lean
proof). The project's own Lean bound (`card_not_ES_le`) is linear in X. A Lean theorem that the
exceptions have density 0 would be stronger than anything the project has, and is classical
mathematics: Type II with (1, q, 3) solves every n ≡ 1 (mod 4) for which (n + 3)/4 has a prime
factor q ≡ 2 (mod 3), and the integers with no such factor have density ∏_{q ≡ 2 (3)} (1 − 1/q) = 0.
The missing ingredient in Mathlib is the divergence of Σ 1/q over primes q ≡ 2 (mod 3): Mathlib
has Dirichlet's theorem and the non-summability of Λ(q)/q in a class
(`ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div`), not of 1/q. (For q ≡ 2
mod 3 an elementary route exists through the character mod 3.)

**The first concrete theorem.** In order:

1. *(Lean, small: days.)* The witness lower bound of §4, stated against `witOK`:
   for p prime, p % 4 = 1, `witOK (p % M) M w = true` → ∃ q prime, q ∣ w.a * w.b ∧
   legendreSym p q = −1; and Corollary 1 (∀ N, infinitely many primes p ≡ 1 mod 840 whose every
   witness has such a q ≥ N). Uses `prime_solution_constraint`, `witOK_sound`'s construction,
   and Mathlib's Dirichlet. New as a Lean theorem; this is the quantitative per-prime form of the
   wall and gives the lower limit for Brief 14's bound on M.
2. *(Lean, medium: weeks.)* Density 0 of {n : ¬ES n}, via F₃ and Σ_{q ≡ 2 (3)} 1/q = ∞. New in
   Lean, classical in mathematics; strictly stronger than `card_not_ES_le`.
3. *(Research, open.)* Explain §2.4: show that a hard prime with p mod n₂(p) ∉ S_{n₂(p)} has a
   witness with ab ≤ C·n₂(p) for a uniform C (or find the parametric families needed for ℓ = 13,
   17, 23). That would split the per-prime problem into "small n₂" (handled) and the primes near
   X, the residues S_ℓ, which is exactly where Track A says moduli must grow.

## 6. Reproduce

```
gcc -O3 -march=native -o /tmp/lw scripts/analysis/least_witness.c -lm
/tmp/lw 2 500000000 > a.tsv & /tmp/lw 500000000 1000000000 > b.tsv; wait   # 20 s
(cat a.tsv; tail -n +2 b.tsv) > w9.tsv
python3 scripts/analysis/check_least_witness.py w9.tsv 4000                 # brute-force check
/tmp/lw 1000000000 50500000000 | awk -v XF=x0.tsv -v HF=h0.tsv -f scripts/analysis/aggregate_witness.awk
/tmp/lw 50500000000 100000000000 | awk -v XF=x1.tsv -v HF=h1.tsv -f scripts/analysis/aggregate_witness.awk
python3 scripts/analysis/summarize_least_witness.py w9.tsv h0.tsv,h1.tsv x0.tsv,x1.tsv notes/per-prime-data
```

The extreme primes of 10⁹–10¹¹ are in `notes/per-prime-data/extremes.tsv` (columns as
least_witness.c). The full table below 10⁹ (100 MB) is not committed; it is regenerated in 20 s.
