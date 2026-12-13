# A Chen-type switching for e = 3, both kinds (Brief 94)

Branch `delegate/chen-e3` (from `research-notes`). Labels as in RULES.md: **paper** (argument written here),
**sketch** (main steps written, constants not), **lit** (quoted theorem; "memory" = statement not re-checked),
**computed**, **heuristic**, **judgement**. Nothing here is Lean. Notation as in `e1-unbounded.md` §2 and
`thmA-constants.md`: P = primes q ≡ 2 (mod 3) other than 2, 5; N₂ = (p + 3)/4, N₁ = (3p + 1)/4; a hard class r
mod 840; X = li(x)/φ(840); z = x^α; M = X·V(z), V(z) = ∏_{q∈P, q<z}(1 − 2/(q − 1)); f = lower linear-sieve function.

## 0. Answer

| question | answer |
|---|---|
| (a) "at most one P-factor, and it is large" | **collapses** (§1): N_T ≡ 1 (mod 3) forces an even number of P-factors, so "at most one" = "none" with multiplicity; and any P-factor at all is itself an e = 3 witness. No weakening of the conclusion excludes every e = 3 witness; the only meaningful weakening is "every P-factor ≥ p^c", which excludes the witnesses with ab < p^c [paper] |
| "every P-factor of N₁N₂ ≥ p^c", unconditional | known for c < 1/4 (Brief 83 Thm B, linear sieve at level ½). **Switching at level ½ gives no c > 1/4** (§3): the switched upper bound would have to be within **3.6×** of the truth, and any sieve upper bound that detects the primality of p at level x^{1/2} loses ≥ 4× (Brun–Titchmarsh constant, parity). Chen-type (bilinear BV) loses 7.1×, Selberg on n loses 35–75× [paper + computed + judgement] |
| (b) positive proportion of the expected count, level ½ (BV, or GRH incl. Alpöge's) | **no** (§3): a perfect switching would close (margin +0.045 at α = 0.17), but it needs the upper bound for the switched configurations to be within **1.06×** of the truth, below even the level-1 parity floor 2×. GRH gives level ½ only, so nothing changes [computed + judgement] |
| what does hold unconditionally (new, weak) | ≫ x/(log x)² hard p with N₂ free of P-primes (no Type II witness at e = 3) **and** every P-factor of N₁ ≥ p^{c₁}, some absolute c₁ > 0 (§4) [sketch] |
| side finding | Brief 89's switching constant lacks the parity factor 2 (checked on data, §2). Corrected: **θ₀ = 0.99963** (not 0.9985); Theorem A under EH still holds, margin 0.0013 at θ = 1 [computed] |

So: **no.** Chen's switching changes the constant of the switched term, but at level ½ the margin needs that term
essentially exact, and the primality of p alone costs a factor 2/θ ≥ 4 there. The e = 3, both-kinds statement stays
an EH-strength problem (Brief 83 Theorem A), now with θ₀ = 0.99963.

## 1. Option (a) collapses [paper]

* **Parity.** N₂ ≡ p/4 ≡ 1 and N₁ ≡ 1/4 ≡ 1 (mod 3) for p ≡ 1 (mod 3); N_T is odd and prime to 5 (Lemma D of
  Brief 83). As χ₋₃(N) = (−1)^{Ω_P(N)} for such N, Ω_P(N_T) is even. So "at most one P-factor, counted with
  multiplicity" means "none". Counted without multiplicity it allows q² ∥ N_T with q ∈ P.
* **Any P-factor is a witness.** C(T, 3, a) ⇔ C(T, 3, 1) (`cond_three_one_iff`, Lean) ⇔ N_T has a prime factor
  ≡ 2 (mod 3) (d = q, a = 1). So "no e = 3 witness of kind T" is *exactly* "N_T is P-free". Nothing weaker excludes
  all of them.
* **What "every P-factor ≥ p^c" excludes.** If C(T, 3, a) holds via a·d | N_T with 3 | a + d, then χ₋₃(ad) = −1, so
  one of a, d has a P-factor (Brief 83 §1.1). Hence every e = 3 condition, and so every e = 3 witness (a, b), has
  max(a, d) ≥ p^c, so ab ≥ p^c. For c > 1/4 also N_T is P-free or exactly m·q₁q₂ with q₁, q₂ ≥ p^c (four P-factors
  would exceed N_T).

So the brief's first option reduces to the question: for which c can we prove ≫ x/(log x)² hard p ≤ x with every
P-factor of N₁N₂ at least x^c? c → ½ is Brief 83's Theorem A; c < 1/4 is its Theorem B.

## 2. Set-up, and a correction to Brief 89 [paper + computed]

**Sieve.** 𝒜 = (N₁N₂ : p ≤ x, p ≡ r mod 840), sifting set P, density g(q) = 2/(q − 1): dimension κ = 1 (two shifts
× ½). Level x^θ (θ = ½: Bombieri–Vinogradov, Davenport Ch. 28 [lit]). Linear-sieve lower bound
S(𝒜, z) ≥ M(f(θ/α) − o(1)) − (error), f(s) = 2e^γ log(s − 1)/s for 2 ≤ s ≤ 4 [lit, as in `thmA-constants.md` §1].
f(s) = 0 for s ≤ 2 and f is optimal given only level information (Selberg's parity example) [lit].

**Buchstab + switching.** #{no P-factor < x^c} ≥ S(𝒜, z) − 𝒯₁ − 𝒯₂, where 𝒯_T counts survivors with N_T having its
least P-factor in [x^α, x^c). Such N_T = m·q₁⋯q_k, k even, t_i = log q_i/log x, μ = log m/log x. Switch on the largest
prime n = q_k: p = 4bn − 3 (b = N₂/n), and count n.

**Model (truth) for the configurations, relative to M** [heuristic, checked]: the shape density of N_T is
2K·α^{1/2}·μ^{−1/2}∏ 1/(2t_i) (ordered), K = e^{γ/2}/√π. The **2** is the parity factor: N_T lies in the class
1 mod 3, which carries all the even-Ω_P integers. Checks:
* summing over all k (no parity) gives exactly 1 for every α (fundamental lemma; `chen_e3_model.py`) [computed];
* the even part also gives 1.000 for α ≤ 1/4 (even and odd balance below x^{1/4}) [computed];
* data, hard p ≤ 4·10⁸: #(N₂ P-free)/(#hard·V_{N₂}) = 1.521, N₁: 1.520; model 2K = 1.506 (without the 2: 0.753).
  Both P-free (both sifted completely, α = 1): 2.244 vs (2K)² = 2.268 (`chen_e3_parity_check.c`, 40 s) [computed].

**Correction to Brief 89.** Brief 89's factor 1 (`thmA-constants.md` §3.1) is K·α^{1/2}/4·∬…, without the parity 2
(its §3.2 check was a ratio B₂/B₀, in which the 2 cancels). My independent derivation of the Selberg switching bound
gives exactly 2× Brief 89's C (9.4456 vs 4.7228), and reproduces its U(α) otherwise. With C doubled
(`thmA_constants.py`, theta0(2C)): **θ₀ = 0.999629**, best α = 0.49945, margin at θ = 1: **0.00132** (was 0.00525).
Theorem A under EH stands; the threshold moves further from anything known.

## 3. The numerical inequality at level ½ [paper for the bounds; computed for the numbers]

**Switching losses** (upper bound ÷ model truth for one switched (b, n)-family; `chen_e3.py`, `loss`):
* *Selberg on n* (Brief 57/89 style: n ≤ Y = x/(4b), sieve n prime, 4bn − 3 prime, 3bn − 2 P-free, dimension 5/2,
  level Y, trivial remainders; Halberstam–Richert Ch. 7 [lit, memory]): loss (α/ω)^{1/2}Γ(7/2)e^{γ/2}t_k/ω²,
  ω = min(t_k/2, α). **44–78** for t_k ∈ [0.3, 0.7] at α = 0.2.
* *Chen-type* (sieve the bilinear sequence {4bn − 3} for primality and 3bn − 2 for P-freeness, dimension 3/2, level
  x^{1/2} by Bombieri–Vinogradov for convolutions with a prime variable in [x^ε, x^{1−ε}] [lit, memory: Motohashi,
  Proc. Japan Acad. 52 (1976); Bombieri–Friedlander–Iwaniec, Acta Math. 156 (1986) §§2–3; as used in Chen,
  Sci. Sinica 16 (1973) 157–176 and Halberstam–Richert Ch. 11]): loss Γ(5/2)e^{γ/2}/min(¼, α) = **7.1** at α = ¼.
* *Floor for any sieve upper bound*: detecting p prime among size-x elements at level x^{θ′} costs at least 2/θ′
  (the constant 2 of Brun–Titchmarsh, which Selberg's parity example shows is optimal for sieve methods [lit:
  Selberg, "Sieve methods", Proc. Symp. Pure Math. 20 (1971); Friedlander–Iwaniec, *Opera de Cribro*, Ch. 16,
  memory]). **≥ 4 at θ′ = ½, ≥ 2 even at θ′ = 1.**

**Margin.** margin(α, c) = f(1/(2α)) − 2B(α, c), B = Σ_{k=2,4} ∫ (shape density)·loss over t₁ ∈ [α, c),
t₁ ≤ … ≤ t_k, μ ≥ 0 (k = 6 needs α ≤ 1/6; omitted, so the tables cover α ∈ [0.17, 0.25]).

1. **Full statement (c = ½).** "Loss needed" = max_α f(1/(2α))/(2B_perfect):

   | α | f(1/2α) | 2B_perfect | loss needed |
   |---|---|---|---|
   | 0.17 | 0.803 | 0.758 | **1.06** |
   | 0.20 | 0.578 | 0.653 | 0.89 |
   | 0.23 | 0.263 | 0.556 | 0.47 |
   | 0.245 | 0.070 | 0.509 | 0.14 |

   Consistency: 2B_perfect minus the double count (both N_T non-P-free, (1 − 2K√α)²) equals the model's
   1 − 4K²α to 3 decimals. As α → 0, needed → ½. So a positive proportion of the expected count at level ½ needs
   the switched term within ≈ 1.1× of the truth; the floor is 4×. **Does not close.**
2. **Any c > 1/4.** Near α = ¼, f(1/(2α)) ≈ 8e^γ(¼ − α) = 14.25(¼ − α), and the switched mass per unit t₁ at
   t₁ = ¼ is ρ = 1.989 per kind (perfect). So c can pass ¼ iff the loss is < **L₀ = 14.25/(2ρ) = 3.58**. Chen-type:
   7.1 (bisection gives c* = 0.2499); Selberg: c* = 0.2490. For c = 0.26, 0.30, 0.35 the loss must be ≤ 2.6, 1.6,
   1.2. Since L₀ < 4 (the floor), **no switching at level ½ improves Theorem B's exponent ¼.** (L₀ is within 12% of
   4, inside the model's error for local factors; but the N₁ component adds its own loss on top of the floor, so
   the conclusion does not depend on that margin.) [judgement on the floor; computed for the rest]

**Why, in one line.** At level ½ the main term vanishes linearly at z = x^{1/4} (β = 2 for κ = 1), while the
configurations with two P-primes near x^{1/4}… x^{1/2} carry a fixed positive mass; a switching can only trade them for
a count of primes in a bilinear sequence, and sieve upper bounds for primes are off by 2/θ′. Chen's theorem survives
the same trade because its target (≤ 2 prime factors) leaves the two-factor configurations in; ours must remove them.

**Parity is not the obstruction.** Both the target (0 P-factors) and the leftovers (2 or 4) have even Ω_P, so the
problem is not parity-blocked (that is why level θ₀ < 1 suffices, unlike twin primes). It is a quantitative barrier:
level ½ is too low for the main term, and the switching cannot be exact.

**Other variants checked.** A vector sieve (Brüdern–Fouvry, product of two semi-linear sieves) gives
F(2f − F) with s = θ/(2α), positive only for s > 1.27, i.e. α < θ/2.54, and smaller than f₁ where both apply
(0.865 vs 0.978 at θ = ½, α = ⅛) [computed by hand from Iwaniec's κ = ½ functions]. Levels beyond ½ (4/7 … 5/8)
need a fixed residue class; the main-term sieve has two classes per modulus (Brief 89 §4) [judgement]. GRH, including
Alpöge's (CORE §8), gives level ½ and makes constants effective, nothing more.

## 4. What does hold: one kind fully, the other with large P-factors [sketch]

**Claim D.** There is an absolute c₁ > 0 such that ≫ x/(log x)² hard p ≤ x have N₂ free of P-primes and N₁ free of
P-primes below x^{c₁}. Such p have **no Type II witness with e = 3**, and every Type I witness with e = 3 has
ab ≥ p^{c₁} (§1).

*Sketch.* Brief 57's proof of its Theorem 1 at e = 3 (semi-linear sieve, κ = ½, level x^{1/2}, z = x^{1/2−η},
margin c₂√η − C₃η^{3/2}, switching kills the two-P-prime case), with the sequence pre-sifted on N₁ by P-primes
below x^{c₁}: give N₁ the level x^{δ} and N₂ the level x^{1/2−δ}. The fundamental lemma on N₁ (s₁ = δ/c₁) costs a factor
1 + O(e^{−s₁}), the loss of level costs O(δ) in s for N₂, and the switching bound only gains a harmless factor from the
extra small sieve. Choose δ ≪ η, then c₁ ≪ δ/log(1/η). Order x/(log x)^{3/2}·(c₁ log x)^{−1/2}. Constants not
computed; c₁ is tiny. [sketch; standard composition of a fundamental-lemma pre-sieve with a β-sieve, e.g. *Opera de
Cribro* Ch. 6 and 11, memory]

This sits between Brief 57 (Type II at e = 3 only, x/(log x)^{3/2}) and Theorem A (both kinds, EH).

## 5. Files

* `scripts/analysis/chen_e3_model.py`: the k-factor shape integrals; checks Σ_k = 1 and the even/odd split.
* `scripts/analysis/chen_e3.py`: f, losses (Selberg, Chen-type, perfect), B(α, c), margins, c*; reproduces the
  corrected Brief 89 margin at θ = 1. About 2 min.
* `scripts/analysis/chen_e3_needed.py`: the "loss needed" tables of §3. About 3 min.
* `scripts/analysis/chen_e3_parity_check.c`: P-free densities of N₁, N₂ for hard p ≤ X against V (§2).
  `gcc -O3 chen_e3_parity_check.c -lm; ./a.out 400000000` (1.6 GB, 40 s).
