# The corrected main term M\* at scale (Brief 134)

Branch `delegate/es-mstar` (from `research-notes` 6134ac2). Follows `es-scout.md` §3 (C2). Labels as in RULES.md:
[paper] argued here, not in Lean; [computed] exhaustive on the stated inputs; [computed-bounded]; [heuristic];
[memory] quoted from memory, not re-checked. Data and scripts: `es-mstar-data/` (README there). Nothing was published.

Notation. p a hard prime (Mordell's six classes mod 840), e ≡ 3 (mod 4), kind II N = (p + e)/4, kind I N = (ep + 1)/4,
gcd(N, e) = 1. S_e = #{d | N : d ≡ −1 (mod e)} (a = 1). J_e(N) = Σ_{d|N} (d/e) (Jacobi). M_e = (τ(N) − J_e(N))/φ(e).
M\*_E = Σ_{e ≤ E} M_e over both kinds; S_E likewise. "Admissible": (p/e) = −1.

## 0. Answer, in short

* **Kill criterion not met [computed].** No hard prime tested has S_E = 0 with M\*_E ≥ 15. Largest M\* with S = 0
  (prime e, a = 1): 6.4 (6,793 random hard p near 10¹⁰), 5.3 and 5.9 (51,411 and 47,292 random hard p near 10¹¹ and
  9·10¹¹), 8.26 (the 10,349 hardest < 10¹¹), **12.72** (p = 981,794,817,361, first success at e = 107; among the 94,923
  extremes of 10¹¹–10¹²). On the random samples P(S_T = 0 | M\*_T > 4) is 0–0.82 × Poisson at every T ≤ 103.
* **But the tail is not quite Poisson [computed].** On the extremes, *given* failure up to T₀, the next failures come
  1.2–1.5 × more often than exp(−ΔM\*) for ΔM\* ∈ (2, 6] (e.g. 75 vs 57.9 and 17 vs 12.0 at 10¹¹–10¹², T₀ = 31 →
  103; z ≈ 2.2 and 1.4). Hardness carries over a little from small e to larger e beyond what M\* predicts. Any Err
  conjecture should be stated with a constant (P ≤ C·exp(−M\*)), not with C = 1.
* **Per-prime lower bound (§1) [paper].** At admissible e, J_e = 0, so M_e = τ(N)/φ(e) ≥ 2/φ(e), for prime *and*
  composite e. Over prime e this gives only M\*_E ≥ ½(log log E − log log y) under GRH — vacuous at every E tested.
  **Over all e ≡ 3 (mod 4)** it gives M_E ≥ 0.324·log(E/y) − O(1) with y = p^{1/4+ε} unconditionally (Burgess) and
  y = (log p)^{A}, A → ∞ slowly, under GRH. At E = p^{1/2}: **≥ 0.081·log p unconditional, ≥ 0.162·log p under GRH**,
  per prime. The constant 0.324 = 2 · ½ · A₃, A₃ = Σ_{e≡3(4)} 1/φ(e) / log E → 0.3239 (computed), matches the data.
* **What would prove ES (§2) [paper].** A Poisson-type Err conjecture needs M above the Borel–Cantelli scale
  (1 + ε)·log p, and the provable lower bounds are 6–12 times too small. The missing factor is τ(N): the bound uses
  τ(N) ≥ 2, and in that worst case its whole mass sits on the single divisor d = N, where d = N ≡ −1 (mod e) ⟺ e | p + 4.
  So the lower bound by itself is realised by one arithmetic event that fails whenever p + 4 has only prime factors ≡ 1
  (mod 4). A route needs either a τ-weighted per-prime lower bound (§1.4, sketch: log² p looks reachable for the
  untruncated M, but not for the truncated one that S actually follows) or an Err bound that is not Poisson-type.
  Both are per-integer statements about divisors in residue classes; nothing known reaches them (§2.3).
* **Composite e and large e (§3.3) [computed].** S follows the Jacobi main term restricted to divisors d ≥ e − 1
  (M^T) with S/M^T = 0.78–1.0 for e up to 10⁵; the untruncated M drifts to S/M = 0.55 at e ≈ 10⁵. The 150 primes with the
  largest M\*_fail at 10¹¹–10¹² recover at larger e (S/M^T = 0.70–0.81 against 0.78–0.94 for random), and every one of
  303 random and 150 extreme primes has ≥ 40 divisors ≡ −1 over e ≤ 10⁵.
* **Structure of Err on failures (§4) [computed].** No small-order character carries it, and no factorisation shape
  separates failing from succeeding cells at equal M_e. Failures at large M_e are *not* the "one inert prime" shape
  (10% of failing cells with M_e > 1 against 34% in the bin (0, 0.1]). Err is the subset effect spread over all orders.
* **General a [computed].** The τ₃-weighted main term Mg = Σ_{n|N} τ(n)(1 − (n/e))/(e − 1) is **not** a usable
  Poisson parameter: failures with Mg up to 110 (1e12 extremes) and 31 (random 1e11). It counts ordered pairs (a, d) with
  multiplicity, and they repeat residues. For a > 1 the a = 1 statistic M\* stays the right one.
* **Squares [computed].** M\*, Mg, M^J and the all-real-character term vanish on all 2,995 squares, composite e
  included (§1.3 proves it).

## 1. Per-prime lower bounds for M\* [paper]

### 1.1 The local fact (prime and composite e)

Let e ≡ 3 (mod 4), gcd(e, p) = 1, (p/e) = −1 (Jacobi), kind II. Since 4N ≡ e (mod p) and p ≡ 1 (mod 4),
(N/p) = (e/p) = (p/e) = −1. So some prime q | N with odd exponent has (q/p) = −1. For q | N, p ≡ −e (mod q), hence
(q/p) = (p/q) = (−e/q) = (−1/q)(e/q) = (−1/q)(q/e)(−1)^{((q−1)/2)·((e−1)/2)} = (q/e), because (e − 1)/2 is odd. So
(q/e) = −1 with odd exponent, the factor 1 + (q/e) + … + (q/e)^α of J_e vanishes, and

  **M_e = τ(N)/φ(e) ≥ 2/φ(e)**,   and for general a: Mg_e = τ₃(N)/(e − 1) ≥ 3/(e − 1) (prime e).

(Brief 131 stated this for prime e; the Jacobi version is the same computation.) Kind I gives nothing forced:
(N_I/p) = (1/4 / p) = 1.

### 1.2 Summing over e

*Prime e.* M\*_E(p) ≥ 2·Σ_{e ≤ E prime, admissible} 1/(e − 1). Writing the indicator as (1 − χ₋₄(e))(1 − χ_p(e))/4 with
χ_p = (·/p): under GRH, Σ_{y < e ≤ E} χ(e)/e = O((log pE)²/√y) for χ = χ_p, χ₋₄ₚ, so with y = (log p)^{4+ε}

  M\*_E(p) ≥ ½·(log log E − log log y) − o(1)   [paper, standard; GRH].

At p = 10¹², log log y > log log E for every E ≤ 10⁵, so the bound says nothing in the tested range. Unconditionally the
first admissible prime is ≪ p^L (Linnik for the coset {χ₋₄ = −1, χ_p = −1} mod 4p) and nothing is known about the count
below p^{1/4}: a Siegel zero of χ_p would make admissible primes rare. (CORE §5: e_adm ≪ log² p under GRH,
Lamzouri–Li–Soundararajan [cited via Brief 85, constant not re-derived].)

*All e ≡ 3 (mod 4).* Now the weight is over integers, where character sums are easier:

  M_E(p) ≥ LB_E(p) := 2·Σ_{e ≤ E, e ≡ 3 (4), (p/e) = −1} 1/φ(e) = ½·Σ_{e≤E, odd} (1 − χ₋₄(e))(1 − χ_p(e))/φ(e).

The main term is ½·Σ_{e ≤ E odd} 1/φ(e) = 0.324·log E + O(1) (Σ_{n odd ≤ x} 1/φ(n) ~ (A/3)·log x, A = ζ(2)ζ(3)/ζ(6);
A/3 = 0.64787, checked numerically to 6 digits). The χ₋₄ term converges. For χ = χ_p, χ₋₄ₚ write
1/φ(e) = (1/e)·Σ_{d|e} μ²(d)/φ(d) and use Burgess on each progression: Σ_{y<e≤E} χ(e)/φ(e) = O(p^{−δ}) for
y = p^{1/4+ε} [paper, sketch]. The head e ≤ y is at least −(main term up to y). Hence

  **LB_E(p) ≥ 0.324·log(E/y) − O(1)**, y = p^{1/4+ε} (unconditional), y = (log p)^{A(p)} with A(p) → ∞ (GRH;
  Granville–Soundararajan: Σ_{n≤x} χ(n) = o(x) once log x/log log p → ∞ [memory]).

The range that matters is e ≤ √N ≈ √p (for larger e almost no divisor of N is ≥ e, §3.3), so per prime
**LB_{√p}(p) ≥ (0.081 − ε)·log p unconditionally and (0.162 − ε)·log p under GRH.** [computed check: on 303 random hard
p near 10¹¹ the summed LB per bucket [3·10⁴, 10⁵) is 0.387 per prime against 0.324·log(10/3) = 0.390.]

### 1.3 Squares (why both choices of main term for composite e pass the square test)

For n = s², gcd(s, 210) = 1, every prime q | N has (−e/q) = 1, i.e. (q/e) = 1 (Jacobi, as in §1.1 with (s²/q) = 1),
so J_e(N) = τ(N) and M^J_e = 0. The all-real-character term M^full_e = (2^{ω(e)}/φ(e))·#{d | N : −d is a square mod
every prime ℓ | e} is also 0: such a d would have (−d/e) = 1, while (−d/e) = (−1/e)(d/e) = −1. The same argument with
Σ_{n|N} τ(n)χ(n) gives Mg = 0. [computed: 2,995 squares in [10⁹, 2·10⁹), all four terms 0 for every e ≤ 200.]

### 1.4 Where the lower bound's mass sits, and the τ-weighted version [paper + heuristic]

* With τ(N) = 2 (N prime) the bound's mass at e is the single divisor d = N, and N ≡ −1 (mod e) ⟺ p + e ≡ −4 ⟺
  **e | p + 4**. So the "provable chances" of §1.2 are, in the worst case, chances that p + 4 has a divisor ≡ 3 (mod 4)
  below E, which is false for every p with p + 4 composed of primes ≡ 1 (mod 4) (a sum-of-two-squares set; for p = s²,
  s² + 4 is of that kind, consistent with the square test). The lower bound cannot be turned into S > 0 by any argument
  that only uses it.
* At admissible e the main term is exactly τ(N)/φ(e), so a stronger per-prime bound is Σ_{admissible e ≤ E}
  τ((p + e)/4)/φ(e). Dropping divisors above D = E·p^{−1/4−ε} (all terms are ≥ 0) and swapping sums gives
  Σ_{d ≤ D} Σ_{e ≡ −p (mod 4d), e ≤ E} (weights) with Burgess applicable to each progression; heuristically
  ≫ log D·log(E/y), i.e. **≍ log² p at E = p^{1/2}** [heuristic sketch, not checked]. This would clear the
  Borel–Cantelli scale. **But it is the untruncated M**, and those small divisors d ≤ D < e are exactly the divisors
  that cannot be ≡ −1 (mod e). For the truncated M^T (divisors ≥ e − 1, the term S follows, §3.3), the guaranteed
  mass is #{d | N, d small, (d/e) = +1} (each complementary pair {d, N/d} has exactly one non-residue, since
  (N/e) = −1), and for prime d | N, (d/e) = (d/p): a count of small divisors of p + e that are **residues mod p**.
  Hard primes have many small residues, but a per-prime unconditional lower bound needs Burgess below p^{1/4}, which
  is not available. Under GRH it looks feasible [heuristic].

## 2. The Err conjecture [paper]

### 2.1 What is needed

ES at p follows from S_E(p) > 0 for one E, i.e. from Err_E(p) := S_E(p) − M_E(p) > −M_E(p). Two forms:

* **(EC-det)** For every large hard p there is E ≤ p^{1/2} with |Σ_{e≤E} (S_e − M^T_e)| ≤ (1 − η)·M^T_E(p), sum over
  all e ≡ 3 (mod 4), a = 1. With any per-prime M^T_E(p) > 0 this gives ES. It is a deterministic statement on the
  equidistribution, inside the non-residue coset, of the divisors of the integers (p + e)/4 and (ep + 1)/4 mod e,
  uniformly in e ≤ √p, for each p.
* **(EC-P)** S_E(p) = 0 ⇒ M_E(p) ≤ C·log p for all large p and all E ≤ p^{1/2}. With a per-prime lower bound
  M_{√p}(p) > C·log p this gives ES. The data give C ≥ 12.72/log(9.8·10¹¹) = 0.46 already (prime e ≤ 107), and the
  Poisson model with ≈ x/log x hard primes predicts that the largest M at failure grows like log x, so **C ≥ 1 is
  forced in the limit** [heuristic]. §1.2 gives 0.081 (unconditional) and 0.162 (GRH). **So EC-P plus §1.2 cannot
  prove ES**; it needs the τ-weighted truncated bound of §1.4 at size > log p per prime, which is itself open.

### 2.2 Composite e, kind I, a > 1

* Composite e: S_e = (1/φ(e)) Σ_χ χ(−1)Σ_{d|N} χ(d). The Jacobi pair {χ₀, (·/e)} gives M^J; all 2^{ω(e)} real characters
  give M^full ≤ 2^{ω(e)−1}·M^J. Both vanish on squares (§1.3). Only M^J has the per-prime lower bound (§1.1): (N/p) = −1
  forces one Jacobi non-residue, not a non-residue mod each ℓ | e. On data the two agree within 2% (§3.3), so the
  difference is not where failures come from.
* Kind I: no forced positivity; it contributes to M but not to the lower bound.
* a > 1: replace S by Sg = #{(a, d) : ad | N, a + d ≡ 0 (mod e)}; the real part is Mg = Σ_{n|N} τ(n)(1 − (n/e))/(e − 1).
  It vanishes on squares and is ≥ 3/(e − 1) at admissible e, but it overcounts repeated residues and is not a Poisson
  parameter (§0). A usable a > 1 main term would count distinct ratios d/a; not done.

### 2.3 How far from known results

* No known theorem bounds Σ_{d|N} χ(d) for a single N better than the trivial τ(N) in general; equidistribution of
  the divisors of a fixed n in classes mod q is known only on average over n (Erdős–Hall–Tenenbaum type, [memory]).
* Here both the integer and the modulus vary together (N = (p + e)/4), so averaging over e is not averaging over a
  fixed sequence: the single-prime large sieve fails (es-scout C4) and the exact second moment gives no saving.
* EC-det over e ≤ √p is a per-prime statement of the same strength as "(p + e)/4 has a divisor in a prescribed class mod
  e for some e" — the core itself (CORE §1, §7); the subset effect (Brief 113) is its length-problem form. Known results
  give it for almost all p (Briefs 73, 77) and nothing for an individual p.
* So C2 identifies the term that a proof must bound and shows that, unconditionally, the "main" side reaches
  0.081·log p per prime. It does not give a proof route on its own.

## 3. Tests at scale [computed]

Program `k5.c` (Pollard rho; prime and composite e ≡ 3 mod 4; both kinds; a = 1 and general a). For each p: the least
prime e with S_e > 0 and M\*_fail = Σ of M_e over prime e below it (the largest M\* with S = 0), the same for general a
and for all e, and cumulative (S, M\*) at T = 11 … 103. Program `k6.c`: all e ≡ 3 (mod 4) up to 10⁵ in buckets.

### 3.1 Failure frontier (prime e, a = 1)

| sample | n | max e₁ | largest M\* with S = 0 | # with M\*_fail ≥ 8 / 10 / 15 |
|---|---|---|---|---|
| random hard, [10¹⁰, 1.005·10¹⁰), every 10th | 6,793 | 103 | 6.40 | 0 / 0 / 0 |
| random hard, [10¹¹, 1.005·10¹¹), every 12th | 51,411 | 79 | 5.33 | 0 / 0 / 0 |
| random hard, [9·10¹¹, 9.005·10¹¹), every 12th | 47,292 | 71 | 5.87 | 0 / 0 / 0 |
| the 10,349 hardest < 10¹¹ (`per-prime-data/extremes.tsv`) | 10,349 | 311 | 8.26 | 1 / 0 / 0 |
| extremes of 10¹¹–10¹² (`per-prime-data/1e12/extremes.tsv.gz`) | 94,923 | 479 | 12.72 | 19 / 4 / 0 |
| record-e and record-ab primes (`records.tsv`, + 126,356,967,361) | 26 | 103 | 3.22 (p ≥ 10⁵) | 0 / 0 / 0 |

(e₁ here is over prime e only; for p = 2,521 and 21,841 no prime e ≤ 2,000 works; e₁(21,841) = 135 is composite, and
for p this small most large e give N with very few divisors.) The top four at 10¹¹–10¹²: 12.72 (p = 981,794,817,361, e₁ = 107), 11.17 (559,857,014,641,
239), 10.23 (192,683,607,601, 239). Over all e (composite included, M^J), the largest M with S = 0 is 10.41
(379,389,391,921, e = 51). E[S]/E[M\*] on the random samples: 0.98–0.995 (T = 11–103), as in Brief 131.

### 3.2 Poisson tail

* Random samples, P(S_T = 0 | M\*_T > 4) against the mean of exp(−M\*): 10¹¹: 2 vs 26.6 (T = 11), 1 vs 5.7 (31),
  2 vs 2.4 (47), 0 vs 0.4 (103); 9·10¹¹: 0 vs 20.3, 1 vs 3.2, 1 vs 1.4, 0 vs 0.1. At M\* > 8: 0 failures anywhere.
  **Below Poisson: the kill criterion is not met.**
* Extremes of 10¹¹–10¹² (selected for failing at small e, so the unconditional ratio is biased upward: 1.11 at T = 47,
  1.36 at T = 103): the selection-free version is the increment test (`increments.py`). Among the 4,060 extremes with
  S₃₁ = 0, failure up to 103 against exp(−(M\*₁₀₃ − M\*₃₁)): ΔM\* ∈ (2, 4]: 75 vs 57.9; (4, 6]: 17 vs 12.0; (6, 8]: 1
  vs 1.0; > 8: 0 vs 0.1. Among the 8,756 with S₁₉ = 0, to T = 47: 191 vs 178, 21 vs 13.8, 0 vs 1.0. Below 10¹¹ the
  same test gives 21 vs 17.0 and 3 vs 2.7. **A mild positive dependence (1.1–1.5×) across e, only at ΔM\* ≤ 6.**

### 3.3 Composite e and large e (k6, e ≤ 10⁵)

S against M^J, M^full, M^T (M^J restricted to divisors d ≥ e − 1) and LB, summed over 303 random hard p near 10¹¹:

| e | S/M^J | S/M^T | M^full/M^J |
|---|---|---|---|
| [3, 100) | 0.973 | 0.995 | 0.999 |
| [10², 3·10²) | 0.867 | 0.945 | 0.995 |
| [3·10², 10³) | 0.825 | 0.941 | 0.989 |
| [10³, 3·10³) | 0.750 | 0.901 | 0.989 |
| [3·10³, 10⁴) | 0.685 | 0.869 | 0.988 |
| [10⁴, 3·10⁴) | 0.603 | 0.808 | 0.987 |
| [3·10⁴, 10⁵) | 0.550 | 0.781 | 0.987 |

Per prime over e ≤ 10⁵: S ≥ 59 (median 105) for the random primes and S ≥ 40 (median 68) for the 150 primes with the
largest M\*_fail at 10¹¹–10¹², whose S/M^T is 0.54 in [3, 100) (where they were selected) and 0.70–0.81 above. The
remaining 20% deficit at large e against M^T is not explained here [open; candidates: divisors just above e, and the
pairing d ↔ N/d].

## 4. Structure of Err on the failures [computed]

`err.py`. For prime e, m = (e − 1)/2 is odd and every character is ψ·η^ε with ψ on the odd-order group G_m of
squares. Exactly: S_e = #{non-residue d | N with −d = 1 in G_m}, M_e = #NR/m, Err_e = (1/m)Σ_{ψ≠1}Σ_{d NR} ψ(−d).
Cells with M_e > 0, e ≤ 103, both kinds:

| | 40 primes with the largest M\*_fail (1e12) | 60 random hard p near 9·10¹¹ |
|---|---|---|
| failing cells | 484 (of 531) | 501 (of 1,081) |
| share of −Err on ψ of order 3 / 5–23 / > 23 | 0.16 / 0.57 / 0.27 | 0.14 / 0.43 / 0.44 |
| failing cells with an index-ℓ obstruction, ℓ ∈ {3, 5, 7} | 30% | 27% |
| no subgroup obstruction at all (pure length) | 27% | 27% |

Shape against M_e (random primes; fail | ok within the same bin): for M_e ∈ (0.4, 1], #NR primes 1.80 | 1.70, "one NR
prime to the first power" 0.26 | 0.35, ω 4.32 | 4.40, log(largest prime)/log N 0.55 | 0.60; the other bins are as
close. So given M_e, the factorisation shape carries no further signal. In the hard set, failing cells with M_e > 1 have
*more* non-residue primes (2.19) and fewer one-inert-prime shapes (0.10) than the bin average: the large-M failures are
many small factors whose residues miss −1, not one large inert prime. (The per-cell over-failure of the hard set,
101 of 114 cells with M_e > 1 against 23.9 expected, is the selection on M\*_fail, not evidence.)

**Where a proof would have to act:** on the non-residue divisors' images in G_m — that −1·G_m's identity is hit,
for some e ≤ √p. No order of ψ and no shape of N is singled out; it is the subset effect of Brief 113 in full.

## 5. Verdict and follow-ups

C2 survives its kill test at 10¹²: M\* stays the right main term (unbiased, zero on squares, failures at or below
Poisson on unbiased samples, largest failure M\* = 12.7 < 15). But §1–2 show what it cannot do: the per-prime lower bound
reaches 0.081·log p (0.162 under GRH) using all e ≤ √p, the Poisson scale needs > log p, and the bound's guaranteed mass
can collapse onto the single event e | p + 4. The route is now: (i) a τ-weighted, truncated per-prime lower bound for
M^T above log p (§1.4; needs small residues mod p dividing p + e, Burgess below p^{1/4} or GRH), and (ii) EC-det, which
is the core. Suggested: (a) §1.4 under GRH on paper, with a computed check of the constant; (b) explain the 20% deficit
of S against M^T at large e (§3.3); (c) an a > 1 main term counting distinct ratios.
