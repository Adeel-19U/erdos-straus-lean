# How fast must e grow? A random model for (H_e) with a = 1 (Brief 66)

Branch `delegate/he-model` (from `research-notes`). Labels: **[computed]** exhaustive in the stated range;
**[model]** Monte Carlo output of the random model below (a heuristic, not a proof); **[heuristic]**
argument. Nothing here is a theorem.

Notation as in `a-one.md`: for a hard prime p (p mod 840 in Mordell's six classes) and e ≡ 3 (mod 4),
N_II = (p + e)/4, N_I = (ep + 1)/4; C(T, e, 1) ⟺ N_T has a divisor d ≡ −1 (mod e). e1(p) = least e with
C(II, e, 1) or C(I, e, 1). f(e) = P(neither holds at e), S(E) = P(e1 > E).

## 0. Answer, in short

* **The model fits the data.** Its per-e failure rates at x = 10¹⁰ agree with the real rates on a window of 14,955
  hard primes at 10⁹ to about ±0.02 for every e ≤ 199 (§2). Its survival curve S(E) agrees with the full
  10⁹–10¹⁰ decade (12.6 M primes, Brief 60) within a factor ≤ 1.9 for all E, and almost exactly for 35 ≤ E ≤ 59.
* **Predicted max e1 over p ≤ x** [model]:

  | x | 10¹⁰ | 10¹⁵ | 10²⁰ | 10³⁰ | 10⁵⁰ (coarse) |
  |---|---|---|---|---|---|
  | max e1 (K = 1 … 4) | 87–107 | 135–151 | 191–215 | 331–351 | ≈ 580–590 |
  | E / ln x | 3.8–4.7 | 3.9–4.4 | 4.2–4.7 | 4.8–5.1 | ≈ 5.0 |

  Observed below 10¹⁰ [computed, Brief 60]: 143 (below 10⁹), 103 (on [10⁹, 10¹⁰)). The empirical
  marginals themselves give 91–111 for p ≤ 10¹⁰.
* **Growth.** Over 10¹⁰–10⁵⁰ the prediction is ≈ 4–5 · ln x, but E/ln x keeps rising. The local exponent
  d ln E / d ln ln x is 1.13 (10¹⁰→10²⁰), 1.20 (10¹⁵→10²⁰), 1.36 (10²⁰→10³⁰).
  * The heuristic of §3 predicts **max e1 = (ln x)^{2 ln 2 + o(1)} ≈ (ln x)^{1.39}**.
  * So the model is **consistent with e1 ≤ (log p)^C for every C > 2 ln 2**, in particular with (H_e) as stated
    (some C).
  * It is **not consistent with e1 = O(log p)**: the ratio e1/log p should drift up slowly, like (log p)^{0.39}.
  * It gives **no hint of anything faster** (e.g. exp((log p)^c)).
  * In any range we can compute, (ln x)^{1.39} and 4–5 ln x are numerically indistinguishable.
* **Unbounded, but slowly.** The model predicts that max e1 → ∞ (as Brief 31/57 expect under H). At fixed e the
  failure probability decays only like (ln x)^{−1/2} per kind, as Brief 57 proved for a single e.

## 1. The model [heuristic]

For one random hard prime p of size x (`scripts/analysis/he_joint.c`):

1. **Residue profile of p.**
   * p mod 2²⁰ with p ≡ 1 (mod 8), p mod 3^k with p ≡ 1 (mod 3), p mod 5^k with p ≡ ±1, p mod 7^k with
     p ∈ {1, 2, 4} (mod 7), each a uniform lift.
   * p mod q^k is a uniform unit for 11 ≤ q < 200, and p mod q for 200 ≤ q ≤ EMAX.
   * This is the "forced small-prime structure": v_q(N_T) for q < 200 is read off the profile exactly.
     For example, 3 | N_II ⟺ e ≡ 2 (mod 3), 2 | N ⟺ e ≡ 7 (mod 8), and 5 | N with probability ½ when e ≡ ±1 (mod 5).
2. **Rough part.** N = S·r, where S is the 200-smooth part (from 1) and r is a random 200-rough integer in [1, X/S].
   * X = x/4 (II) or ex/4 (I).
   * r is generated with its factorisation by Kalai's algorithm, in log space above 10⁶ with "prime"
     probability 1/ln s.
   * The residues of r's prime factors mod e are uniform units.
3. **Forced residue (the parity input of Brief 57).** N_I ≡ 1/4 (mod e) always, and N_II ≡ p/4.
   * The model imposes this by setting the residue of r's largest prime factor.
   * Without it the model is badly wrong: at e = 3 it gives f = 0.33 instead of 0.59. Conditioning on χ(N)
     for every character χ mod e is what makes "all prime factors in an index-2 subgroup H ∌ −1"
     twice as likely when N ∈ H. That is exactly Lemma A/B of `half-sieve.md`.
4. **Event.** Success at e ⟺ some divisor of N_II or N_I is ≡ −1 (mod e), checked on all divisor residues.

Different e are independent given the profile. All dependence between e comes from the shared residues of p:
q | N_e ⟺ p ≡ −e (mod q), and p mod e for composite e. The prediction (`he_model_fit.py`) treats e as
independent, P(e1 > E) ≈ K·∏_{e≤E} f(e), and puts the dependence into a factor K (below). The predicted max over
p ≤ x is the least E with π_h(x)·K·∏ f ≤ 1, where π_h(x) = li(x)/32. This matches 14,215,707 hard primes
< 10¹⁰ to within 0.1%.

## 2. Fit to the data [computed + model]

* **Marginals.** `emp-1e9-window.tsv` (`he_emp.c`, all hard primes in [10⁹, 1.01·10⁹]) against
  `marg-1e10.tsv` (model, 1000 profiles per e). A sample of fail_both:

  | e | 3 | 7 | 11 | 15 | 19 | 23 | 27 | 31 | 35 | 39 | 43 | 47 |
  |---|---|---|---|---|---|---|---|---|---|---|---|---|
  | data | .230 | .247 | .210 | .256 | .498 | .229 | .641 | .341 | .558 | .376 | .853 | .335 |
  | model | .243 | .254 | .220 | .266 | .490 | .210 | .632 | .342 | .565 | .367 | .850 | .292 |

  The irregular pattern is reproduced. Examples are e = 19, 27, 43, 67 (high) against 11, 23 (low), and it comes
  entirely from the forced residues and the 2-, 3-, 5- and 7-parts.
* **Kinds.** fail_both ≈ fail_II · fail_I within a few percent in the data (e.g. e = 3 at 10⁶: 0.325 against
  0.338). The two kinds are nearly independent.
* **Dependence across e** [computed]. The pairwise ratio P(fail e, e′)/(P(fail e)P(fail e′)) is 0.94–1.22 for
  e, e′ ≤ 31; the largest is (3, 15) at 1.22, which shares the factor 3. These small positive correlations
  accumulate.
  * The true S(E) exceeds the product of the empirical marginals by K ≈ 1.6 (E = 31), 2.3 (47), 2.7 (63),
    3.2 (79) and ≈ 5 (99) at 10⁹ (`emp-S-decade9.tsv` against `emp-1e9-window.tsv`).
  * Hence the range K = 1…4 in the table. In the exponent this moves the predicted max by only 2–20%.
* **Joint model with splitting** (`joint-split-9.5.tsv`, multilevel splitting to reach the tail) against the
  decade-10⁹ survival curve:

  | E | 3 | 7 | 11 | 15 | 19 | 23 | 31 | 39 | 47 | 51 |
  |---|---|---|---|---|---|---|---|---|---|---|
  | data S(E) | .217 | .049 | .0113 | 3.8e-3 | 1.7e-3 | 5.1e-4 | 1.2e-4 | 3.0e-5 | 1.0e-5 | 7.0e-6 |
  | model | .247 | .066 | .0173 | 6.3e-3 | 3.2e-3 | 7.3e-4 | 1.7e-4 | 2.9e-5 | 1.0e-5 | 9.8e-6 |

  * The splitting run includes the dependence and needs no K.
  * It loses diversity (the population descends from few profiles) and died out at E = 63 with M = 4000. At large
    x it died early, so it is not used for extrapolation.

## 3. Why (ln x)^{2 ln 2} [heuristic]

Write P_e = 1 − f(e). The predicted max E* solves Σ_{e≤E*} −ln f(e) ≈ ln π_h(x) ≈ ln x.

* **Small e** (e ≤ (ln x)^{ln 2}, where a typical N has 2^ω ≈ (ln x)^{ln 2} divisors, more than e).
  * Failure is dominated by "all prime factors in an index-2 subgroup H ∌ −1" (Brief 57), which has
    probability ≍ (ln x)^{−1/2} per kind. So −ln f(e) ≈ ln ln x + O(1).
  * Model: −ln f averaged over e < 16 is 1.4, 1.9, 2.3, 2.4 at x = 10¹⁰, 10¹⁵, 10²⁰, 10³⁰. The increase
    from 10¹⁰ to 10³⁰ is 1.0, against Δ ln ln x = 1.1.
  * These e contribute only (ln x)^{0.69}·ln ln x ≪ ln x.
* **Large e** (e ≫ τ(N)): P_e ≈ E[#{d | N: d ≡ −1 (mod e)}] ≈ c·ln x / e, since the mean of τ(p + e) is
  ≍ ln x (Titchmarsh).
  * Model: e·P_e/ln x levels off at ≈ 1.2–1.5 for e ≳ 4 ln x, at every x tested (diagnostic in §5).
* **Intermediate e = (ln x)^θ.** P_e is about P(2^ω ≳ e) ≈ (ln x)^{−Q(θ/ln 2)}, where
  Q(u) = u ln u − u + 1 (Sathe–Selberg).
  * Summed over e near (ln x)^θ, this gives (ln x)^{θ − Q(θ/ln 2)}.
  * The exponent is < 1 for θ < 2 ln 2 and reaches 1 exactly at θ = 2 ln 2, where u = 2 is the point at which
    E[τ] is dominated by N with ω = 2 ln ln x.
  * So the needed total ln x is collected only once e ≈ (ln x)^{2 ln 2}. Beyond that point the c·ln x/e regime
    finishes the sum within a constant factor of e.
* **Hence** max e1 = (ln x)^{2 ln 2 + o(1)}. The o(1) hides powers of ln ln x, and the approach is slow: the
  computed local exponent is 1.13 → 1.36 over 10¹⁰–10³⁰.

For comparison, the same count for e0 (any a) uses pairs a·d | N, of which there are ≈ 3^ω, with mean ≍ (ln x)².
It puts the end of the small-e regime at (ln x)^{ln 3}, beyond ln x. That suggests max e0 ≍ ln x / ln ln x
up to constants. This is a sketch only, not computed here. If it is right, the a = 1 restriction does cost a
power (ln x)^{0.39} asymptotically, although below 10¹⁰ e1 ≈ e0 for 99.6% of primes (Brief 60) and the two
maxima differ by a factor of 1.5–2.

## 4. Caveats

* The model ignores primes between 200 and EMAX when it correlates different e, and slightly under-weights
  200-smooth N: if r = 1 and S has the wrong residue, r is resampled.
* The independence factor K is fitted only at 10⁹ and grows slowly with E.
* The 10⁵⁰ run uses every 3rd e and 100 profiles per e, so it is coarse.
* A 10¹⁰⁰ run (every 5th e, 60 profiles) had e with zero observed failures, which biases ln f. It is
  **not reported**. A valid 10¹⁰⁰ point needs about 10× the samples at small e (≈ 30 min).
* The record data are extremes of a few primes, so ±30% is the natural noise.
* Nothing here bears on whether some prime has *no* a = 1 condition. In the model, every prime has one at
  some e ≤ O(p) (`a-one.md` §1.3) with probability 1.

## 5. Files and how to check

* `scripts/analysis/he_emp.c`: empirical per-e failure rates, hazards, survival and pair ratios
  (factoring from `a_one.c`).
  `./he_emp 1000000000 1010000000 1 199` takes about 2 s.
* `scripts/analysis/he_joint.c`: the model.
  * `./he_joint 10 199 -1000 3` gives marginals at 10¹⁰ (15 s).
  * `./he_joint 9.5 199 4000 7` runs the splitting (50 s).
  * An optional 5th argument thins the e-grid.
* `scripts/analysis/he_sim.c`: the first, simpler model (independent residue per e, Q0 = 30). It is kept because
  it shows the effect of the forced residue; it is slow above 10¹².
* `scripts/analysis/he_model_fit.py log10x file [K]`: the predicted max e1. `predictions.txt` holds all rows.
* `notes/he-model-data/`:
  * `emp-1e9-window.tsv`, `emp-S-decade9.tsv` (from Brief 60's histogram), `joint-split-9.5.tsv`;
  * `marg-1e10/15/20/30/50.tsv`;
  * `predictions.txt`.
* Build: `gcc -O3 -march=native -o X X.c -lm`.
* Shape diagnostic (from the `marg` files; −ln f and e·P_e/ln x averaged over e in [2^b, 2^{b+1})):
  at 10³⁰, −ln f is 2.4, 2.1, 2.4, 1.8, 1.3, 0.78, 0.49, 0.27, 0.17 and e·P/ln x is 0.04, 0.09, 0.17, 0.29,
  0.49, 0.69, 1.00, 1.22, 1.41, for b = 1 … 9.
