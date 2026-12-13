# Theorem A of Brief 83 with explicit constants (Brief 89)

Branch `delegate/thmA-constants` (from `research-notes`). Open-list item 4. Labels as in RULES.md: **paper** (argument
written here), **lit** (quoted theorem; "checked" = statement seen in the source or in a paper quoting it, "memory" =
not checked), **computed**, **heuristic**. Nothing here is Lean. Notation as in `e1-unbounded.md` §2: P = primes
q ≡ 2 (mod 3) other than 2, 5; N₂ = (p + 3)/4, N₁ = (3p + 1)/4; r a hard class mod 840; X = li(x)/φ(840);
V(z) = ∏_{q∈P, q<z} (1 − 2/(q − 1)); M = X·V(z) ≍ x/(log x)².

## 0. Answer

| question | answer |
|---|---|
| threshold | **θ₀ = 0.99963** after Brief 94's correction (the switching constant C below lacks a parity factor 2; see the box under this table). The uncorrected value 0.9985 is kept in §3–4 for reference. Theorem A holds under A(θ) for any θ > θ₀ [paper + computed] |
| under EH (θ → 1) | corrected: ≥ (0.0013 − o(1))·X·V(x^{0.4995}) (uncorrected: ≥ (0.0052 − o(1))·X·V(x^{0.4978})) hard p ≤ x in each hard class r with N₁, N₂ free of P-primes, so e₀, e₁ ≥ 7 [paper] |
| where the margin goes | the switching step: Selberg's upper bound in dimension 5/2 loses a factor Γ(7/2)·2^{5/2} = 18.80; the main term f(s) is the sharp linear-sieve function and cannot be improved by a sieve alone (parity) |
| can a known conditional result reach θ₀? | **no.** The best known levels are 5/8 (Pascadi), 66/107 (Lichtman), 3/5 (Maynard), 4/7 (BFI). They need a *fixed* residue class and (triply) well-factorable weights, and our sieve uses two classes per prime (−3 and −3⁻¹), so none applies as stated. Even granting one, level 5/8 would need the switching loss cut from 18.80 to **1.23**, i.e. an essentially exact upper bound in dimension 5/2 (§4) |
| what would move θ₀ | only a different switching (e.g. Chen-type, using distribution of the bilinear sequence 4mq₁q₂ − 3) or a better dimension-5/2 upper sieve; table in §4. Not attempted |

> **Correction (Brief 94, `chen-e3.md` §2) [computed, checked on data].** N₁, N₂ ≡ 1 (mod 3), and that class carries
> all integers with an even number of P-factors, so the P-free density is 2K·V, not K·V (K = e^{γ/2}/√π; data to
> 4·10⁸: 1.521 and 1.520 against 2K = 1.506). The constant C of §3 must be doubled (9.4456, not 4.7228); §3.2's ratio
> check B₂/B₀ cancels the 2, which is why it passed. With 2C: **θ₀ = 0.999629**, best α = 0.49945, margin at θ = 1
> **0.00132** (`thmA_constants.theta0(2*C_of(LOSS_SELBERG))`; reproduced by the coordinating chat). The numbers below
> in §3–4 are the uncorrected ones; the conclusions (no known level reaches θ₀) only get stronger.

So Brief 83's Theorem A stands with explicit numbers. It is a statement about EH-strength hypotheses and no known
result comes close: the gap from 5/8 to 0.9985 is structural, not a matter of tidying constants.

## 1. The argument with explicit parameters [paper]

Brief 83 §2 steps 1–5 unchanged, with z = x^α, D = x^{θ−ε}, s = θ/α and **1/4 < α < θ/2** (Brief 83 fixed α = ½ − δ;
here α is optimised).

* **Main term.** Linear sieve lower bound, κ = 1, P has density ½ and removes two classes, g(q) = 2/(q − 1):
  S(𝒜, P, z) ≥ M·(f(s) + O((log D)^{−1/6})) − Σ_{d<D} |R_d|, with f(s) = 2e^γ log(s − 1)/s for 2 ≤ s ≤ 4.
  [lit, checked: Friedlander–Iwaniec, *Opera de Cribro* (AMS Colloq. Publ. 57, 2010), **Theorem 11.12** (as quoted in
  arXiv 1504.00533 §3.1 and 2209.11124 Lemma 2); formulas for f, F: Halberstam–Richert, *Sieve Methods* (1974),
  **Ch. 8, (2.8)–(2.9)**; Iwaniec, "Rosser's sieve", Acta Arith. 36 (1980) 171–202.] The dimension condition
  ∏_{w≤q<z}(1 − g(q))^{−1} ≤ (log z/log w)(1 + L/log w) holds by Mertens for primes ≡ 2 (mod 3). Σ|R_d| ≪ x/(log x)^A
  by A(θ) exactly as in Brief 83 step 3.
* **Shape of survivors.** Each N_T ≡ 1 (mod 3), odd, prime to 5 (Lemma D), so it has an even number of P-primes, all
  ≥ z. N_T < x and α > 1/4 leave 0 or 2. So #{N₁, N₂ both P-free} ≥ S − 𝒯₁ − 𝒯₂, where 𝒯₂ counts survivors with
  N₂ = m·q₁·q₂ (z ≤ q₁ ≤ q₂ in P, m P-free, m ≤ x^{1−2α}), 𝒯₁ the same for N₁.
* **Switching, explicit.** Fix m, q₁; put Y = (x + 3)/(4mq₁), so q₂ = n ≤ Y and p = 4mq₁n − 3. Count n ≤ Y in one class
  mod 840 with n prime, 4mq₁n − 3 prime, 3mq₁n − 2 free of P-primes, by Selberg's upper bound sieve at level
  Y(log Y)^{−B} (remainders trivial), sifting limit w = Y^{1/2}(log Y)^{−B}: dimension κ = 1 + 1 + ½ = 5/2 and
  > #{n} ≤ (Γ(7/2) + o(1))·Y·𝔖(mq₁)·(log w)^{−5/2},
  i.e. S ≤ X V(w)(F_κ(2) + o(1)) with F_κ(2) = e^{γκ}Γ(κ + 1) (Selberg/Ankeny–Onishi: F_κ(s) = 1/σ_κ(s),
  σ_κ(s) = e^{−γκ}(s/2)^κ/Γ(κ + 1) for 0 < s ≤ 2). [lit, memory: Halberstam–Richert Ch. 7. Sanity check of the constant:
  κ = 2 gives 16Π₂·x/(log x)² for twin primes, 8 times Hardy–Littlewood, the classical Selberg figure.]
  Summing over m (P-free, Σ_{m≤x^μ} 1/m ≍ (μ log x)^{1/2} by Selberg–Delange) and q₁ ∈ P, and dividing by M:
  > 𝒯₂ ≤ (U(α) + o(1))·M,  U(α) = C·α·I(α),  I(α) = ∬_{R(α)} μ^{−1/2} t₁^{−1} t₂^{−5/2} dμ dt₁,
  > R(α) = {μ ≥ 0, t₁ ≥ α, t₂ = 1 − μ − t₁ ≥ t₁},  **C = e^γ Γ(7/2) 2^{5/2}/(4√π) = (15√2/8)·e^γ = 4.7228.**
  (q₁ = x^{t₁}, q₂ = x^{t₂}, m = x^μ.) Derivation of C, §3. The same bound holds for 𝒯₁ (sizes differ by constants only).
* **End.** #{p ≤ x, p ≡ r : N₁, N₂ free of P-primes} ≥ (f(θ/α) − 2U(α) − o(1))·M. **θ₀ = inf{θ : max_α (f(θ/α) − 2U(α)) > 0}.**

Brief 83's claim "𝒯 ≪ δ^{3/2}" is confirmed with the constant: for α = ½ − η, I(α) = (2/3)(2η)^{3/2}·2^{5/2}/α·(1 + O(η))
(computed ratio 0.9982 at η = 10⁻³), so **2U ≈ 100.75·η^{3/2}**, against f(θ/α) ≈ e^γ(4η − 2δ) for θ = 1 − δ.

## 2. Numbers [computed: `scripts/analysis/thmA_constants.py`, 2 s]

| α | U(α) | f(1/α) | f(1/α) − 2U(α) |
|---|---|---|---|
| 0.30 | 3.34 | 0.905 | −5.78 |
| 0.40 | 1.35 | 0.578 | −2.13 |
| 0.45 | 0.517 | 0.322 | −0.71 |
| 0.49 | 0.0495 | 0.0698 | −0.029 |
| 0.4975 | 0.00627 | 0.0177 | +0.0052 |
| 0.499 | 0.00159 | 0.0071 | +0.0039 |

* At θ = 1 the best α is 0.49779, margin **0.00525** (f = 0.0157, so the switching eats two thirds of the main term).
* **θ₀ = 0.998511** (δ₀ = 1.49·10⁻³), attained at α = 0.49777. The small-η formula gives δ₀ ≈ 1.48·10⁻³, η* = 2.2·10⁻³.
* So: Brief 83's "δ₀ = (c₁/2C₂)²" is **δ₀ ≈ 0.0015**, and the hypothesis needed is A(0.9985).

Only α just below ½ works: for α < 0.495 the switching term exceeds the main term at every θ ≤ 1. That is the parity
phenomenon in numbers: the main term vanishes at s = 2 and the two-prime configurations are only an η^{1/2} fraction
smaller.

## 3. Where C comes from, and what is not exact

### 3.1 The derivation [paper; bookkeeping]

Two factors, both relative to the normalisation M = X·V(z), V(z) ≈ V_{N₁}(z)·V_{N₂}(z) (one class each):

1. **Model density of the N₂-shape.** P-free integers have count ~ c₀ N(log N)^{−1/2}, and
   c₀(log N)^{−1/2} = V_P(N)·e^{γ/2}/Γ(1/2) (Mertens, κ = ½). With Σ_{q∈P} 1/q ~ ½ log log and π_P(Y) ~ ½ Y/log Y,
   #{N ≤ x : N = m q₁ q₂ as above}/x = (c₀/4)(log x)^{−1/2}·∬ μ^{−1/2}/(t₁t₂). Divided by V_{N₂}(z):
   **(e^{γ/2}/(4√π))·α^{1/2}·∬ μ^{−1/2}/(t₁t₂).**
2. **Selberg's loss per (m, q₁).** Bound Γ(7/2)𝔖 Y (log w)^{−5/2}, against the reference 𝔖 Y (log Y)^{−1}(log x)^{−1}
   ·e^{−γ/2}(log z)^{−1/2} (n prime, p prime, N₁ at the main term's normalisation V_{N₁}(z)):
   **L = Γ(7/2) e^{γ/2} 2^{5/2} α^{1/2} t₂^{−3/2}.**

The product is C·α·μ^{−1/2}t₁^{−1}t₂^{−5/2}. The local factors at primes ℓ ∉ P match exactly: for ℓ ∤ m the switching
sieve has (1 − 2/ℓ)/(1 − 1/ℓ)², for ℓ | m it has 1/(1 − 1/ℓ), and averaging over P-free m with weight 1/m gives
(1 − 2/ℓ)/(1 − 1/ℓ)² + ℓ/(ℓ − 1)² = (1 − 1/ℓ)^{−1}, which is the P-free m-sum's own factor (checked by hand).

### 3.2 Computed check of factor 1 [computed: `scripts/analysis/thmA_shape_check.py`]

Among hard p ≤ x with N₁ free of P-primes below z = x^{0.3}: (#N₂ = m q₁ q₂)/(#N₂ P-free) against the model
(1/4)∬ μ^{−1/2}/(t₁t₂):

| x | B₂/B₀ | model | ratio |
|---|---|---|---|
| 10⁷ | 0.1449 | 0.1221 | 1.187 |
| 10⁸ | 0.1548 | 0.1336 | 1.159 |
| 5·10⁸ | 0.1611 | 0.1402 | 1.149 |

The ratio falls slowly towards 1 (finite-size effect of the (log m)^{−1/2} asymptotic for small m; at α = 0.4 it is
1.86 at 10⁸, where m ≤ x^{0.2} is tiny). No factor-2 or √π slip. No configuration with 4 large P-primes occurred.

### 3.3 Not exact

* **Euler factor at ℓ ∈ P.** At ℓ ∈ P the main term uses 1/(ℓ − 1) (p prime) and the model 1/ℓ (integers m); the
  mismatch is a convergent factor E = ∏_{ℓ∈P}(1 + O(ℓ^{−2})) in C, with |log E| ≲ Σ_{ℓ∈P, ℓ≥11} 2/(ℓ − 2)² = 0.047. I did not
  evaluate it. θ₀ for C·E: E = 0.9 → 0.99816; 1.1 → 0.99877; 0.8 → 0.99767; 1.25 → 0.99905. **So θ₀ ∈ [0.9982, 0.9988].**
* **Uniformity** of Selberg's asymptotic in mq₁ (m ≤ x^{0.005}): standard, not written out.
* **x₀(δ):** the argument is asymptotic; m ≤ x^{2η} with η ≈ 0.002 means m = 1 for every x one could compute.
  The constants are ineffective anyway if A(θ) is.

## 4. Could a known result reach it? [lit + computed]

`loss_needed(θ)` (same script) is the largest factor Λ, in place of Selberg's Γ(7/2)·2^{5/2} = 18.80, for which the
argument closes at level θ:

| level θ | source [lit, checked unless noted] | Λ needed |
|---|---|---|
| ½ + 1/40 | Stadlmann, arXiv 2309.00425 (smooth moduli) | 0.34 |
| 4/7 | Bombieri–Friedlander–Iwaniec, Acta Math. 156 (1986), Theorem 10 (well-factorable, fixed a) | 0.83 |
| 3/5 | Maynard, "Primes in arithmetic progressions to large moduli II", Theorem 1.1 (arXiv 2006.07088; triply well-factorable, fixed a) | 1.06 |
| 66/107 | Lichtman, arXiv 2309.08522, Corollary 1.5 (triply well-factorable, fixed a) | 1.18 |
| 5/8 | Pascadi, arXiv 2505.00653 (triply well-factorable, fixed a; unconditional) | 1.23 |
| 0.9 | — | 2.58 |
| 0.99 | — | 7.36 |
| 0.9985 | — | 18.80 (Selberg) |

Two separate obstructions:

1. **Residue classes.** All results above 1/2 fix the class a (or restrict to smooth moduli). Our sieve needs, for
   d = d₁d₂, p ≡ −3 (mod d₁) and p ≡ −3⁻¹ (mod d₂): the class depends on the factorisation of d. Sieving N₂ alone would
   use a = −3 (fixed), but then N₁ is not sieved and the argument loses the dimension it needs. [judgement]
2. **Constants.** Even at 5/8 one needs Λ ≤ 1.23. In the normalisation above the heuristic true count corresponds to
   Λ ≈ 0.37 near α = ½ (the Selberg bound is ~50 times the true count of the two-prime configurations there), so a
   perfect upper bound would suffice, but known upper-bound sieves in dimension 5/2 lose far more than a factor 1.23
   at this level. [heuristic for the 0.37; judgement for the rest]

EH itself (A(θ) for every θ < 1) is unproved for any θ > ½ in this maximal form; GRH gives only θ = ½ (Brief 83 §4.3).
EH cannot be pushed to θ = 1 with log-power savings (Friedlander–Granville, Ann. Math. 129 (1989)) [lit, memory], but
θ₀ < 1 so that does not matter.

## 5. Possible improvements (not attempted)

* A Chen-type switching: bound 𝒯 by sieving the bilinear sequence 4mq₁q₂ − 3 for primality, with a level for that
  sequence (Bombieri–Vinogradov for convolutions at ½ unconditionally; Generalised EH beyond). This changes Λ, not the
  structure; whether it reaches 5/8 is unclear and the fixed-residue issue remains.
* A better dimension-5/2 upper sieve at s = 2 (Diamond–Halberstam–Richert F_κ) [lit, memory: DHR improves Selberg mainly
  for larger s]. The table above shows how much each factor gains.

## 6. Files

* `scripts/analysis/thmA_constants.py`: f, I(α), U(α), θ₀ by bisection, θ₀ for other loss factors, Λ needed per level.
  Python + scipy, 2 s.
* `scripts/analysis/thmA_shape_check.py [x] [alpha]`: §3.2. numpy + scipy; 5·10⁸ in 14 s, ~2 GB.
