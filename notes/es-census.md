# A census of all solutions of the hardest primes (Brief 137)

Branch `delegate/es-census` from `research-notes`. Labels as in RULES.md. Data and code: `es-census-data/` (README there;
all numbers below are in `summary.txt`, from `analyse.py`).

## Summary

* **Complete enumeration [paper + computed].** Every solution of 4/p = 1/x + 1/y + 1/z (x ≤ y ≤ z) is labelled by its type
  and canonical parameters (a ≤ b, c, d, e; gcd(a, b, c) = 1) (§1). Type II is enumerated completely at every size in
  about 1 s per prime near 10¹⁰. A complete Type I enumeration costs about p^{2/3} factorisations, so Type I is complete
  below 10⁶ and only for e ≤ 20,000 at 10¹⁰. **So f(p) is exact for all 2,370 hard p < 10⁶; for the 200 hardest primes
  and the 2,000 controls, f_II is exact and f_I is exact for e ≤ 2·10⁴.** Checks: 0 mismatches against an independent
  classical search for all 273 hard p < 10⁵ (17,137 solutions); least e and least a = 1 e agree with `he-records-data`
  for 200/200.
* **Counts [computed].** For p < 10⁶, f(p) = 30–145 on average, with about 2/3 Type I, 3/4 with a > 1 and half with
  composite e. f/log³ p rises slowly (0.050 → 0.058); the fitted exponent of log p over [10⁴, 10⁶) is 3.44. f is strongly
  over-dispersed: var/mean = 7.0 in [6·10⁵, 10⁶) (f_II 2.6, f_I 5.4; corr(f_I, f_II) = 0.72), and f_II has var/mean 5.7
  among controls in [4.5·10⁹, 5.5·10⁹].
* **The hardest primes have fewer solutions overall, not just a late first one [computed].** f_II is 137 on average for
  the top 200, against 192 for their matched controls (f_II/log³ p 0.0146 vs 0.0208). 72% of the top 200 have fewer
  Type II solutions than all 10 of their controls (mean percentile 0.05). Below 10⁶, Spearman(e₁, f) = −0.27.
* **Rescue [computed].** At its least e, a top-200 prime is rescued by **a > 1 in 188 of 200** cases (median least a = 5;
  45 primes need a ≥ 20, max 17,189). The witness is Type II alone for 134, Type I alone for 56 and both types for 10;
  e is prime for 148 and composite for 52. For the controls, the least e has an a = 1 solution in 1,993 of 2,000 cases.
  That is the selection effect: the top 200 are ranked by e₁, the least a = 1 e.
* **Generalised main term [paper + computed].** With a free and e composite, the real-character part M^R of the witness
  count passes both filters. It is **0 on all 2,995 squares** of Brief 131 for every e ≤ 9,999, both kinds (W = 0 there
  too). For primes it carries the count up to E: E[W]/E[M^R] = 0.97–0.99 at E = 103, Spearman(M^R, W) = 0.92–0.99, and
  AUC 0.95–0.997 for the bottom decile. The hardest primes sit below their main term (W/M^R = 0.88 vs 0.99 for
  controls). It explains f(p) only partly (Spearman 0.61–0.84 after dividing by log³ p), because most solutions have
  e ≫ E.
* **Nothing contradicts CORE.** Two details are worth recording. Twelve hard p < 10⁶ have no a = 1 Type II solution
  with prime e. Two of them, **2521 and 66529, have no a = 1 Type II solution at all**: they are rescued at a = 1 by
  Type I (e = 15 and e = 3), and in Type II only with a > 1. Both are below Brief 114's range [10⁵, 10⁸), and CORE §1
  allows N_I.

## 1. Parametrisation and complete enumeration [paper; every identity asserted in the code]

For prime p, exactly one or exactly two of x, y, z are divisible by p (Type I, Type II); three is impossible (4 > 3).
Multiplying out gives the forms (Elsholtz–Tao §2; our `ES_prime_iff_witness`):

* Type II: (x, y, z) = (abd, acdp, bcdp) with 4abcd = cp + a + b. Then c | a + b; put e = (a + b)/c, so 4abd = p + e.
* Type I: (x, y, z) = (abdp, acd, bcd) with 4abcd = c + (a + b)p. Here p ∤ c, else y and z would also be divisible by
  p; so c | a + b, e = (a + b)/c and 4abd = ep + 1. We need p ∤ b (otherwise the triple is Type II); this is checked.

Since p ≡ 1 (mod 4), e ≡ 3 (mod 4). **Canonical labels:** the ratio a/b = y/z is fixed by the triple. The other
representations are (ka₀, kb₀, kγ, d/k²·…), and exactly one has gcd(a, b, c) = 1; it also has the least a. We take a ≤ b,
so swapping y and z is not counted twice. "a = 1" is the project's a = 1 condition (d ≡ −1 mod e with d | N).

**Two identities** do the work:

* Type II: e·(4acd − 1) = p + 4a²d.
* Type I: e·(4acd − p) = 4a²d + 1, where the least denominator is y = acd = (p + m)/4 with m = 4acd − p.
* Also (4acd − p)(4bcd − p) = p² + 4c²d for Type I.

**Type II, complete.** For e ≤ E_B, factorise N = (p + e)/4. These are consecutive integers, so a segmented sieve does
it, and we list all a ≤ b with ab | N, e | a + b. For e > E_B we have e ≤ a + b ≤ 2b, so ad = N/b < 2N/e and
ad ≤ T = ⌈p/E_B⌉ + 2. For each such (a, d), the divisors D ≡ −1 (mod 4ad) of p + 4a²d give c = (D + 1)/(4ad), e = P/D and
b = (cp + a)/D. Check: f_II is identical for E_B = 4·10⁵, 10⁶ and 3·10⁶.

**Type I, complete.** The least denominator y = acd ≤ 2p/3. With L³ ≥ (2p/3)², one of the following holds:
* ad ≤ L: divisors e of 4a²d + 1;
* ac ≤ L: divisors m ≡ −p (mod 4ac) of ap + c;
* cd ≤ L: divisors of p² + 4c²d.

Each solution is assigned to the first case that applies. The cost is about p^{2/3} factorisations, which is fine
below 10⁶ but about 10 s per prime near 10¹⁰. **Type I for e ≤ E_I** factorises (ep + 1)/4 directly. Check: below 10⁶,
the complete enumeration and the e ≤ 10⁴ enumeration agree on that range for all 2,370 primes.

Type I with e > 2·10⁴ is 30% of Type I in [6·10⁵, 10⁶) and grows with p. So at 10¹⁰, the "f" of §2–4 is f_II plus a
truncated f_I (labelled computed-bounded); f_II is exact.

**Independent check:** `direct.c` loops over the least denominator x and the divisors δ ≤ px of (px)² with
δ ≡ −px (mod 4x − p). It uses no parametrisation. All 273 hard p < 10⁵: f_I and f_II agree for every prime (17,137
solutions).

## 2. f(p) and its distribution [computed]

| p range (hard, all) | n | mean f | f_I / f_II | min f | f/log³ p | var/mean | Type I | a > 1 | e composite |
|---|---|---|---|---|---|---|---|---|---|
| [10³, 10⁴) | 27 | 30.4 | 19.8 / 10.6 | 9 | 0.050 | 5.0 | 0.65 | 0.66 | 0.44 |
| [10⁴, 10⁵) | 246 | 66.3 | 43.6 / 22.7 | 23 | 0.053 | 5.5 | 0.66 | 0.72 | 0.51 |
| [10⁵, 3·10⁵) | 492 | 100.0 | 66.4 / 33.7 | 45 | 0.055 | 5.9 | 0.66 | 0.74 | 0.54 |
| [3·10⁵, 6·10⁵) | 704 | 125.5 | 83.6 / 41.9 | 52 | 0.057 | 6.1 | 0.67 | 0.76 | 0.56 |
| [6·10⁵, 10⁶) | 901 | 145.4 | 97.8 / 47.6 | 73 | 0.058 | 7.0 | 0.67 | 0.77 | 0.58 |

* **Average.** Elsholtz–Tao give Σ_{p≤x} f(p) ≍ x log² x, i.e. log³ p on average. The ratio drifts up slowly and a
  log–log fit gives exponent 3.44 over [10⁴, 10⁶). This is consistent with log³ p plus lower-order terms at this size
  [heuristic].
* **Smallest f:** 2521 (9 solutions: 6 Type I, 3 Type II), 1201 (11), 3361 (15; only 2 Type II).
* **Over-dispersion.** var/mean is 5–7 at p < 10⁶ and 5.7 for f_II among controls near 5·10⁹. This is far above Poisson,
  and above Brief 114's 1.8 (which was for a = 1 large witnesses only). f_I and f_II are positively correlated (0.72):
  primes with many solutions have many of both types.
* **Top 200 vs controls (Type II exact):**

| set | n | f_II mean / median / min | f_II/log³ p | f_I (e ≤ 2·10⁴) mean / min | Type II a = 1 share | Type II e composite share |
|---|---|---|---|---|---|---|
| 200 hardest < 10¹⁰ | 200 | 137.4 / 144 / 11 | 0.0146 | 110.5 / 13 | 0.22 | 0.66 |
| matched controls | 2,000 | 192.3 / 199 / 15 | 0.0208 | 172.4 / 22 | 0.26 | 0.59 |

  Within its own 10 controls, a top-200 prime has mean f_II percentile 0.05, and 72% are below all ten. So hardness
  (late e₁) goes with a low total count. Below 10⁶ the same holds more weakly: Spearman(e₁, f) = −0.27 and
  Spearman(e₁, f/log³ p) = −0.36.
* **Where the solutions are.** Most Type II solutions of the top 200 have large e. By digits of e: 1 digit 4, 2 digits
  2,603, 3 digits 7,466, 4 digits 6,789, 5 digits 5,291, 6 digits 3,127, 7–9 digits 2,210. Only 22% have a = 1. The
  witnesses studied so far (least e, a = 1) are a thin slice of f.

## 3. Which (type, a, e) rescue the hardest primes [computed]

**First solution** means all solutions at the least e (Type I counted for e ≤ 2·10⁴, which covers every least e here).

| set | least e = least a = 1 e | least e (max) | rank of least e in 3, 7, 11, … (median / max) |
|---|---|---|---|
| all hard p < 10⁶ | 2,328 / 2,370 | 59 | 1 / 15 |
| 2,000 controls | 1,993 / 2,000 | 27 | 1 / 7 |
| 200 hardest < 10¹⁰ | **12 / 200** | 71 | 6 / 18 |

For the top 200, the least e carries the following solutions (exactly as tabulated by `analyse.py`):

* 110: Type II only, e prime, a > 1 only
* 30: Type I only, e prime, a > 1 only
* 22: Type I only, e composite, a > 1 only
* 21: Type II only, e composite, a > 1 only
* 17: the remaining mixed patterns

**In total:** a > 1 only in 188; Type II alone in 134, Type I alone in 56, both types in 10; e composite in 52. The least
a at the least e has median 5: 12 primes have a = 1, 44 have a = 2, 32 have a = 3, 27 have a = 5, and 45 have a ≥ 20
(max 17,189).

When a = 1 is not available at the least e, it comes at e larger by a factor of 2.6 (median; max 12.3). This is why e₁
reaches 143 while the least e stays ≤ 71.

So the hardest primes are rescued **mostly by a > 1**, with prime e and Type II as the most common single pattern.
Composite e and Type I each rescue about a quarter to a third of them. This is largely by construction: the list is
ranked by e₁.

Among the 100 primes below 10⁶ with the largest e₁, the least e has an a = 1 solution for 72 of them. The a > 1 effect
sharpens with hardness.

**Fine print [computed]:** every hard p < 10⁶ has a Type II solution (min f_II = 2, at 3361). Twelve have no a = 1
Type II solution with prime e. Two of them, **2521 and 66529**, have **no a = 1 Type II solution at all**. They are
rescued by a = 1 in Type I (least a = 1 e = 15 and 3) and by Type II with a > 1. The other ten have a = 1 Type II
solutions only at composite e (e.g. 21841: e = 135, 327). None of this contradicts CORE §1, which allows N_I.

## 4. The main term for the general witness [paper + computed]

**Identity [paper].** Let T be the kind and N = N_T(e), with N′ its e-free part. Let W_T(e) be the number of ordered
pairs (a, b) with ab | N′ and a + b ≡ 0 (mod e), with no gcd condition. This is the project's witness count C(T, e, a)
summed over a.

By orthogonality, W = (1/φ(e)) Σ_{χ mod e} χ(−1) Σ_{ab | N′} χ(a) χ̄(b). For real χ, χ(a)χ(b) = χ(ab), and
Σ_{ab | N′} χ(ab) = Σ_{k | N′} χ(k) τ(k). Hence W = M^R + Err with

* M^R_e = (1/φ(e)) Σ_{χ² = χ₀} χ(−1) Π_{q^α ∥ N′} Σ_{j ≤ α} (j + 1) χ(q)^j
  = (2^{ω(e)}/φ(e)) · #{(a, b) : ab | N′, −ab a square mod e};
* Err = the non-real characters (the subset effect).

A coarser version keeps only χ₀ and the Jacobi symbol: M^J_e = (1/φ(e)) Σ_{k | N′} τ(k)(1 − (k/e)). For prime e,
M^R = M^J. Restricted to a = 1 (weight 1 instead of τ(k)), this is Brief 131's M_e. Both are ≥ 0.

* **Squares.** M^J vanishes at n = s² [paper]. Every prime r | N′ has (−e/r) = 1, hence (r/e) = 1 by Jacobi reciprocity
  (e ≡ 3 mod 4; r = 2 occurs only for e ≡ 7 mod 8, where (2/e) = 1). So (k/e) = 1 for every k | N′.
  **M^R also vanished in every case tested** [computed, no proof attempted]: 2,995 squares in [10⁹, 2·10⁹), every
  e ≡ 3 (mod 4) up to 9,999, prime and composite, both kinds. W = 0 there as well. One caveat: the e-free part matters.
  Using N instead of N′ gives M^J > 0 at some squares with gcd(s, e) > 1 (first seen at e ≤ 499).
* **Primes** (M\* = Σ over both kinds and e ≤ E):

| set | E | ΣW / ΣM^R | Spearman(M^R, W) | AUC: bottom 10% of W by M^R | Spearman(M^R, f), both / log³ p | AUC: bottom 10% of f/log³ p |
|---|---|---|---|---|---|---|
| hard p < 10⁶ | 103 | 0.97 | 0.97 | 0.985 | 0.71 | 0.87 |
| hard p < 10⁶ | 1999 | 0.82 | 0.92 | 0.975 | 0.68 | 0.83 |
| 200 hardest | 103 | **0.88** | 0.92 | 0.953 | 0.41 | 0.62 |
| 200 hardest | 1999 | 0.89 | 0.94 | 0.978 | 0.61 | 0.73 |
| controls | 103 | 0.99 | 0.99 | 0.997 | 0.79 | 0.91 |
| controls | 1999 | 0.94 | 0.98 | 0.992 | 0.84 | 0.92 |

  (f here is f_II + f_I with f_I truncated at e ≤ 2·10⁴ for the last two sets.)

  The ratio drops at E = 1999 for p < 10⁶ because e approaches p there. W counts with τ-weights and no gcd condition,
  so it is not the solution count.

**Reading.** The corrected main term extends exactly to a > 1 and composite e and keeps both properties:

* it is 0 on squares (proved for M^J, observed for M^R);
* it tracks the witness count for primes at the level of Brief 131's a = 1 test.

The hardest primes fall 12% below their main term at small e, against 1% for the controls. This matches Brief 114's
0.90 vs 1.09. So hardness is a negative Err, not a small main term alone. As a predictor of the whole f(p), M\*_E is
only fair, because most solutions have e far beyond any E one can sum to. The open step (a per-prime bound on Err)
is unchanged.

## 5. Status

Done:
* §1 enumeration (complete for Type II at every size; complete for Type I below 10⁶);
* §2–3 census;
* §4 identity and tests.

Not done:
* complete Type I at 10¹⁰ (about p^{2/3} per prime, i.e. 10 s × 2,200 primes; a sieve over (c, d) for p² + 4c²d
  would be the way);
* a proof that M^R vanishes on squares for composite e;
* f for the top 200 below 10⁸ with full Type I (30 primes, feasible in about 10 minutes).
