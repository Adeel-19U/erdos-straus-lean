# (H_e) for almost all hard primes, uniformly in e ≤ (log p)^C (Brief 77)

Branch `delegate/he-uniform` (from `research-notes`). Labels: **paper** (proof written here), **lit** (quoted
theorem), **sketch**, **computed**, **heuristic**. Nothing here is Lean. Notation as in `he-almost-all.md` (Brief 73):
N₂ = (p + e)/4, N₁ = (ep + 1)/4, C(II/I, e, 1) = `CondII/CondI e 1 p`, S_E = {e ≤ E : e ≡ 3 (mod 4)},
σ(S) = Σ_{e∈S} 1/φ(e), and

  𝓔_S(x) = #{p ≤ x hard : no e ∈ S has C(II, e, 1) or C(I, e, 1)}.

Write L = log log x.

## 0. Answer

**The sketch in Brief 73 §2 is correct, with the constant it guessed.** The κ-uniformity is not a problem: the
fundamental lemma in Friedlander–Iwaniec's form has explicit κ-dependence, and the only cost of κ ≈ 0.65·C·L is
sifting up to z = x^{1/(20κ)} instead of x^{1/2}. That costs a factor exp(O(κ log κ)) = exp(O(C·L·log L)), which is
lower order than the saving exp(−0.65·C·L²).

* **Theorem U [paper; quotes FI Lemma 6.8, Siegel–Walfisz, Mertens].** Fix C > 0 and ε > 0. For x ≥ x₀(C, ε):

  > #{p ≤ x hard : no e ≤ (log p)^C, e ≡ 3 (mod 4), satisfies C(II, e, 1) or C(I, e, 1)}
  > ≤ x·exp(−(2c₀ − ε)·C·(log log x)²),

  where 2c₀ = ½·∏_{p odd}(1 + 1/(p(p − 1))) = ζ(2)ζ(3)/(3ζ(6)) = 0.64787 (so σ(S_E) = c₀ log E + O(1), Brief 73 §1.4).
  x₀ is **ineffective** (Siegel–Walfisz). Equivalently, the exceptional set is ≤ π(x)/(log x)^{A(x)} with
  A(x) = (0.648 − ε)·C·log log x − 1 → ∞.
* **Theorem U′ [paper, sketch-level; quotes the Landau–Page form of the prime number theorem in progressions].**
  The same with an **effective** x₀ and a slightly better error:
  𝓔 ≤ x·exp(−2c₀·C·L² + O(C·L·log L)). It drops the one possible exceptional modulus k₁ (§4).
* **No level of distribution beyond the trivial one is needed** (§3). The sifted set is the integers n ≤ x in a class
  mod 840, so the remainders are trivial at every level D ≤ x. Siegel–Walfisz is used only for the *local densities*,
  i.e. Mertens sums Σ 1/q over sieving primes q ≡ −1 (mod e), e ≤ (log x)^C. It suffices because only primes
  q ≥ Q₀ = exp((log x)^δ) are sifted, and for those e ≤ (log q)^{C/δ}. BV is not needed.
* **Where it fails** (§5): it does not reach E = exp((log x)^α) with α ≥ 1/3 (sketch), and it does not reach every
  prime. (H_e) itself and ES are untouched. For ¬ES alone it is asymptotically weaker than Trybushnyi's bound.
  Ignoring both sides' constants, it is smaller only while log x ≲ 3·10⁸ (C = 1) [heuristic].

## 1. Quoted results

* **(FL) Fundamental lemma** [lit: Friedlander–Iwaniec, *Opera de Cribro*, AMS Colloq. Publ. 57 (2010), **Lemma 6.8**.
  Brief 73 wrote "Lemma 6.3", which is the number of the weaker version in Iwaniec–Kowalski. I checked the statement
  through a verbatim quotation (arXiv 2301.07679, Lemma 9.1), not in the book itself.] Let κ ≥ 1, z ≥ 2, D = z^s with
  s ≥ 9κ + 1. There are λ_d^± with |λ_d^±| ≤ 1, supported on d | P(z), d ≤ D, and
  Σ_{d|n} λ_d^− ≤ 1_{(n,P(z))=1} ≤ Σ_{d|n} λ_d^+. For every multiplicative g with 0 ≤ g(p) < 1 and some K ≥ 1 such that

    ∏_{w₁ ≤ p < z₁} (1 − g(p))^{−1} ≤ K·(log z₁/log w₁)^κ  for all z₁ ≥ w₁ ≥ 2,      (Dim)

  they satisfy Σ_{d|P(z)} λ_d^+ g(d) ≤ (1 + e^{9κ−s}K^{10})·∏_{p<z}(1 − g(p)).
  **κ-dependence:** none hidden. The constants 9, 10 and e^{9κ−s} are explicit, so the lemma is uniform in κ, and the
  only price of a large κ is s ≥ 9κ + 1.
  By contrast, Halberstam–Richert Thm 2.5 and Iwaniec–Kowalski Lemma 6.3 have implied constants depending on κ, so they
  are not usable as stated when κ → ∞.
* **(SW) Siegel–Walfisz** [lit: Davenport, *Multiplicative Number Theory*, Ch. 22; Montgomery–Vaughan Cor. 11.21, number
  from memory]. For every B > 0 there is c_B > 0 (ineffective) with
  π(t; k, a) = li(t)/φ(k) + O_B(t·exp(−c_B√log t)) uniformly for k ≤ (log t)^B, (a, k) = 1.
* **(M) Mertens**: Σ_{w≤q<z} 1/q = log(log z/log w) + O(1/log w).
* **(σ)** σ(S_E) = c₀ log E + c₁ + o(1), with c₀ = 0.32393 [paper, Brief 73 §1.4] and c₁ = −0.0450 [computed,
  `he_uniform.py`, E ≤ 2·10⁶].

## 2. Proof of Theorem U [paper]

Fix C, δ ∈ (0, 1). Let E = (log x)^C, S = S_E, κ = 1 + 2σ(S) = 2c₀·C·L + O(1), Q₀ = exp((log x)^δ),
D = x^{1/2}, s = 10κ, z = D^{1/s} = x^{1/(20κ)}. For large x, Q₀ < z, since log z ≍ log x/(C·L) ≫ (log x)^δ.

**2.1 From (log p)^C to (log x)^C.** For √x < p ≤ x, (log p)^C ≥ E′ := (log x)^C/2^C. So such a p, if counted by
the theorem, is counted by 𝓔_{S_{E′}}(x). The primes p ≤ √x add at most √x. Replacing E by E′ changes log E by
O_C(1), so κ changes by O_C(1). Below, E stands for E′.

**2.2 Reduction** (Brief 73 §1.1, Lean-ready): if p is counted by 𝓔_S(x), then for every e ∈ S no prime
q ≡ −1 (mod e) divides p + e or ep + 1.

**2.3 Sieve set-up.** The sieving primes are P = {q prime : Q₀ < q < z}. For q ∈ P,
Ω(q) = {0} ∪ {−e, −e⁻¹ mod q : e ∈ S, e | q + 1}. Since q > Q₀ > 2E + 2, these residues are distinct (Brief 73 §1.2),
so ω(q) = 1 + 2·#{e ∈ S : e | q + 1} ≤ 1 + 2τ(q + 1). Put g(q) = ω(q)/q for q ∈ P and g(q) = 0 otherwise; then
g(q) ≤ q^{−1/2} < 1 for large q.

For each of the six classes r mod 840, let 𝒜 = {n ≤ x : n ≡ r (mod 840)} and X = x/840. By CRT,
|𝒜_d| = g(d)X + r_d with |r_d| ≤ ω(d) for d | ∏_{q∈P} q. Every p ∈ (z, x] counted by 𝓔_S with p ≡ r avoids Ω(q) for
all q ∈ P: p ≢ 0 since p > q, and p ≢ −e, −e⁻¹ by 2.2. Hence

  𝓔_S(x) ≤ Σ_r S(𝒜, P, z) + z.

**2.4 Local densities (the only place SW is used).** Let e ≤ E and Q₀ ≤ w < z′ ≤ x. Every t ≥ w has
e ≤ (log x)^C ≤ (log t)^{C/δ}, so (SW) applies with B = C/δ. Partial summation then gives

  Σ_{w≤q<z′, q≡−1 (e)} 1/q = log(log z′/log w)/φ(e) + O_{C,δ}(exp(−c√log w)).

Sum this over e ∈ S (|S| ≤ E) and add (M). The total error is ≪ E·exp(−c(log x)^{δ/2}) + 1/log Q₀ = o(1):

  Σ_{w≤q<z′, q∈P} g(q) = κ·log(log z′/log w) + o(1),  uniformly for Q₀ ≤ w < z′ ≤ z.      (★)

**2.5 (Dim) with K = 2.** For u ≤ ½, −log(1 − u) ≤ u + u², and Σ_{q>Q₀} g(q)² ≤ Σ_{q>Q₀} q^{−3/2} = o(1). Intervals
[w₁, z₁) meeting P are cut down to [max(w₁, Q₀), min(z₁, z)), which only shrinks log(log z₁/log w₁). So (★) gives
(Dim) with this κ and K = 1 + o(1) ≤ 2.

Only *upper* bounds are needed here, so Brun–Titchmarsh would do, at the cost of replacing κ by 1 + 4σ. That only
changes s and z by a constant factor. The lower bound in (★) is the one that genuinely needs equidistribution.

**2.6 Apply (FL).** s = 10κ ≥ 9κ + 1, and e^{9κ−s}K^{10} = 2^{10}e^{−κ} ≤ 1 once κ ≥ 7, i.e. for large x. So

  S(𝒜, P, z) ≤ Σ_d λ_d^+|𝒜_d| ≤ 2X·V + R,  V = ∏_{q∈P}(1 − g(q)),  R = Σ_{d|P(z), d≤D} ω(d).

* **Main term.** V ≤ exp(−Σ_{q∈P} g(q)) = exp(−κ·log(log z/log Q₀) + o(1)) by (★). Here
  log(log z/log Q₀) = (1 − δ)L − log(20κ) = (1 − δ)L − log L − O_C(1).
* **Remainder.** R ≤ D·Σ_{d|P(z)} ω(d)/d = D·∏(1 + g(q)) ≤ D·exp(κL + o(1)) = x^{1/2}·exp(O(C·L²)) ≤ x^{3/4}.

**2.7 Assemble.**
𝓔 ≤ (12/840)·x·exp(−κ[(1 − δ)L − log L − O_C(1)]) + 6x^{3/4} + 2√x, with κ = 2c₀CL + O_C(1). The exponent is

  2c₀·C·(1 − δ)·L² − 2c₀·C·L·log L − O_C(L).

δ is arbitrary, so this gives Theorem U. ∎

**Dependencies, in one place.**
* x₀ depends on C and δ (equivalently ε), through c_{C/δ} in (SW). It is ineffective.
* Nothing depends on κ except through s = 10κ, which is explicit in (FL).
* The exponent loss from κ is κ·log(20κ) ≍ C·L·log L. This is the "e^{O(κ log κ)}" that Brief 73 worried about. It is
  real, and it is lower order.

## 3. Level of distribution: what is needed and what SW gives

* **The sifted sequence** is 𝒜 = integers ≡ r (mod 840). Its level of distribution is D = x^{1−ε} with
  |r_d| ≤ ω(d), and no input is needed. Primality of p enters only as "p ≢ 0 (mod q)", i.e. through the class 0 in
  Ω(q). That is the "1" in κ and gives the factor 1/log x. So neither BV nor anything about primes in progressions to
  large moduli is used. We used D = x^{1/2}; the remainder sum is x^{1/2+o(1)}.
* **The densities** need Σ_{q≡−1 (e)} 1/q over w ≤ q < z, for every e ≤ (log x)^C, with relative error o(1/σ) in
  total. That is a statement about primes q in progressions to moduli e that are tiny compared to q. SW covers it
  exactly when the sieving range starts at Q₀ = exp((log x)^δ), since then e ≤ (log q)^{C/δ}.
* **Primes q ≤ Q₀** are not sifted. This costs only δL in log(log z/log Q₀) and is why ε > 0 appears. Theorem U′
  shrinks this loss to log log Q₀ = 2 log L + O(1).

## 4. Effective version (Theorem U′) [paper, sketch-level]

Replace (SW) by the Landau–Page form [lit: Davenport Ch. 20 (the formula with the exceptional term); Landau–Page,
Davenport Ch. 14; from memory]. There are effective c₁, c₂ > 0 such that, among primitive characters to moduli ≤ E, at
most one real χ* (modulus k₁) has a zero β₁ > 1 − c₁/log E. For every modulus e ≤ E not divisible by k₁,

  ψ(t; e, a) = t/φ(e) + O(t·exp(−c₂√log t))  for log t ≥ (log E/c₁)².

Then:
1. Use S′ = S_E \ k₁ℕ in place of S_E. Failing every e ∈ S_E implies failing every e ∈ S′, so 𝓔_{S_E} ≤ 𝓔_{S′}.
2. The loss is σ(S_E) − σ(S′) ≤ φ(k₁)^{−1}·Σ_{m≤E} 1/φ(m) ≪ log E/φ(k₁).
3. Effectively β₁ ≤ 1 − c/(√k₁ log²k₁), so k₁ ≫ (log E)^{2−o(1)} = (C·L)^{2−o(1)}. The loss in κ·L is therefore
   O(L^{o(1)}).
4. Take Q₀ = exp(A·(log E)²) with A > max(1/c₁², 1/c₂²). Then the summed error E·exp(−c₂√log Q₀) = o(1), and
   log log Q₀ = 2 log L + O_{A,C}(1).

Running §2 unchanged gives 𝓔 ≤ x·exp(−2c₀CL² + O(C·L·log L)), with every constant effective.

## 5. Where it fails, and limits of the method

* **Larger e: E = exp((log x)^α).** [sketch] §4 needs Q₀ ≥ exp(A(log E)²) = exp(A(log x)^{2α}). (FL) needs
  z = x^{1/(20κ)} with κ ≈ 0.65·(log x)^α, so log z ≈ (log x)^{1−α}. Q₀ < z forces **α < 1/3**, and then
  𝓔 ≤ x·exp(−(0.648(1 − 3α) − ε)(log x)^α·log log x).
  * At α = 1/3 the sieving range closes.
  * Below the Page range, primes in progressions are known only up to constants (Linnik-type lower bounds), not
    asymptotically. That would change the density by a constant factor per e, i.e. κ by a constant factor. It might
    be pushed further, but I did not try.
  * Independently, the remainder needs κ·log log z < (½ − ε) log x. So no version of this argument goes past
    log E ≍ log x/log log x.
* **The per-e exponent.** The bound still uses only "no prime factor ≡ −1 (mod e)" (Brief 73 §4), i.e. exponent
  2/φ(e) per e instead of the true ≈ 1. Even if the right sieve existed, κ would be ≈ 1 + |S_E| ≈ E/4 = (log x)^C/4.
  * For C ≥ 1 that is beyond the fundamental lemma: z = x^{1/(10κ)} < Q₀.
  * Selberg's sieve in dimension κ loses ≈ Γ(κ + 1) = exp(κ log κ), which exceeds x once C ≥ 1.
  * So exploiting the true per-e exponent for e up to (log x)^C would need a genuinely different tool (large sieve,
    or a structural argument). The ½ exponent helps only for bounded E.
* **Every prime.** Theorem U says nothing about the exceptional primes themselves, which is where (H_e) and ES live.
  A prime p with no a = 1 condition at any e ≤ (log p)^C would be a counterexample to (H_e) with that C. Theorem U
  bounds how many there are, not whether there are any.
* **Against Trybushnyi** (`primes_not_ES_density_zero`, #¬ES ≤ x·exp(−(log x)^{3/4}/8689)). Our set contains his, so
  Theorem U also bounds #¬ES among hard primes.
  * Asymptotically his bound is far stronger: exp(−c(log x)^{3/4}) against exp(−c(log log x)²).
  * Comparing only the leading terms (ours has ineffective or unspecified constants), ours is smaller while
    log x < 2.7·10⁸ (C = 1), 7.9·10⁸ (C = 2) or 3.2·10⁹ (C = 5) [heuristic, `he_uniform.py`]. That is far beyond
    any computation, so the comparison is moot.
  * What ours adds is structure: almost all hard primes satisfy an a = 1 condition with e ≤ (log p)^C.
* **Numerically vacuous range** [computed, `he_uniform.py`, δ = 0.1]. The construction needs z > Q₀, which first holds
  around log₁₀ x ≈ 100. The main-term exponent is 1.8 at log₁₀ x = 100 and 13 at 10³ (C = 1). So Theorem U is purely
  asymptotic. For the computed range, Brief 73 §3's fixed-E data are the relevant picture.

## 6. Files

* `scripts/analysis/he_uniform.py`: c₀, c₁, the main-term exponent table and the Trybushnyi crossover
  (`python3 scripts/analysis/he_uniform.py`, ~1 s). Output: `notes/he-uniform-data/he_uniform.txt`.
