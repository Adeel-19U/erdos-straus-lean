# A fixed e is not enough, unconditionally (Brief 57)

Labels: **paper** (proof written here), **lit** (quoted theorem), **computed**, **heuristic**.
Nothing here is Lean. This writes out the sketch in `conditional.md` §2.5.

**Hard prime**: p prime with p mod 840 ∈ EXC = {1, 121, 169, 289, 361, 529}. Then p ≡ 1 (mod 24),
p ≡ ±1 (mod 5), p ≡ 1, 2, 4 (mod 7), and every combination of these occurs (6 = 1·2·3 classes).

**Witnesses using e** (as in `CondFamilies.NoWitnessWith`; `typeII_of_witOK`, `typeI_dvd`):

* kind 2, (2, a, b, e): a, b ≥ 1, e | a + b, 4ab | p + e. Put N₂ = N₂(p, e) = (p + e)/4.
* kind 1, (1, a, b, c) with ce = a + b: a, b ≥ 1, 4ab | ep + 1. Put N₁ = N₁(p, e) = (ep + 1)/4.

Both need e ≡ 3 (mod 4) when p ≡ 1 (mod 4) (`noWitness_of_mod4`). So fix an integer e ≥ 3 with
e ≡ 3 (mod 4); e need not be prime. χ(n) = (n/e) is the Jacobi symbol: a real character mod e, with
χ(−1) = −1, so it is non-principal. R = {primes q : χ(q) = +1}, P = {primes q : χ(q) = −1}.

## 0. Results

**Theorem 1 [paper; quotes Bombieri–Vinogradov and the semi-linear β-sieve].** For every e ≡ 3 (mod 4),

> #{p ≤ x hard prime : every prime factor of (p + e)/4 lies in R} ≫_e x/(log x)^{3/2}  (x ≥ x₀(e)).

Every such p (p ≠ e) has **no kind-2 witness using e, at any modulus**. So for each fixed e there are
infinitely many hard primes with no witness (2, a, b, e), unconditionally. This removes Schinzel's H from
the kind-2 half of Brief 31's Prop. 3 / Brief 33's `prop3`, for one e at a time.

**Theorem 2 [paper; same inputs].** The same with (ep + 1)/4 in place of (p + e)/4: for each fixed
e ≡ 3 (mod 4), ≫_e x/(log x)^{3/2} hard primes p ≤ x have no kind-1 witness (1, a, b, c) with ce = a + b.

**What does not follow (said plainly).**
- Neither theorem gives one p with *no witness of either kind* using e, nor one p failing two values of e.
  Each of those is a sieve of dimension κ ≥ 1 on shifted primes. Unconditionally it is out of reach:
  step 5 fails, see §3. Under Elliott–Halberstam, two shifts look feasible by the same argument
  [heuristic sketch, §3.2]; three or more do not.
- So this does **not** prove that the least e of a witness is unbounded. That still rests on H (Brief 31/33).
- The constants are ineffective: Bombieri–Vinogradov is (Siegel's theorem). The computed table (§4) gives
  explicit examples, but the theorem gives no explicit x₀.

## 1. The algebra [paper]

**Lemma A.** Let n ≥ 1 with gcd(n, e) = 1 and every prime factor of n in R. Then there are no a, b ≥ 1
with ab | n and e | a + b.

*Proof.* ab | n, so every prime factor of ab is in R and χ(ab) = 1. From e | a + b, b ≡ −a (mod e), and
gcd(a, e) = 1 (a | n), so χ(ab) = χ(−a²) = χ(−1)χ(a)² = −1. Contradiction. ∎

Applied with n = N₂ (kind 2) and n = N₁ (kind 1; there 4ab | ep + 1 means ab | N₁). gcd(N_T, e) = 1:
a common prime q | e would divide p (T = 2) or 1 (T = 1). For p ≡ 1 (mod 4), both N_T are integers.

**Lemma B (parity).** If gcd(n, e) = 1 then χ(n) = (−1)^{Ω_P(n)}, where Ω_P(n) counts prime factors in P
with multiplicity. (Multiplicativity of χ in the top argument.)

- χ(N₂) = χ(p)·χ(4)⁻¹ = χ(p), since N₂ ≡ p·4⁻¹ (mod e).
- χ(N₁) = χ(4⁻¹) = 1 always.

**Lemma C (the small primes 2, 3, 5, 7).** On hard primes:
- if 2 | N_T then e ≡ 7 (mod 8), so 2 ∈ R (χ(2) = 1 for e ≡ ±1 mod 8). Indeed 8 | p + e or 8 | ep + 1
  with p ≡ 1 (mod 8) forces e ≡ 7 (mod 8).
- if 3 | N_T then e ≡ 2 (mod 3) (p ≡ 1 mod 3), so 3 ∤ e and χ(3) = −(e/3) = 1 by reciprocity
  (3 and e both ≡ 3 mod 4).
- For q ∈ {5, 7} ∩ P, q | N_T is one class of p mod q (p ≡ −e, resp. ep ≡ −1). If q | e it never
  happens. Otherwise the hard classes leave 2 choices mod 5 and 3 mod 7, so one choice avoids it.

So there is a class r mod W = lcm(840, e), coprime to W, with
1. r mod 840 ∈ EXC;
2. for every prime p ≡ r (mod W), no prime of P ∩ {2, 3, 5, 7} divides N_T(p, e);
3. (kind 2 only) χ(r) = 1.

For 3: the prime factors ℓ of e in {3, 5, 7} give (p/ℓ) = 1 on every hard class (p ≡ 1 mod 3,
p ≡ ±1 mod 5, p a residue mod 7). If e has a prime factor ℓ ∉ {3, 5, 7}, choose r mod ℓ^{v_ℓ(e)} to
fix the sign. Fix such an r. From now on T ∈ {1, 2} is fixed and N = N_T(p, e).

## 2. Proof of Theorems 1 and 2 [paper]

**Step 1 (the sequence).** A = (N_T(p, e) : p ≤ x, p ≡ r (mod W)), a multiset indexed by p.
P' = P ∖ {2, 3, 5, 7}, P'(z) = ∏_{q ∈ P', q < z} q. By Lemma C, an element with no prime factor in P'
below z has no prime factor in P below z.

**Step 2 (local densities).** For squarefree d | P'(z), gcd(d, W) = 1. Also N_T ≡ 0 (mod d) is one class of p:
- p ≡ −e (mod d) for T = 2;
- p ≡ −e⁻¹ (mod d) for T = 1, where e is invertible mod d because d's primes do not divide e
  (χ(q) ≠ 0).

So |A_d| = π(x; Wd, r_d) for one class r_d coprime to Wd. Put X = li(x)/φ(W), g(d) = 1/φ(d) and
remainder R_d = |A_d| − g(d)X.

**Step 3 (dimension ½) [lit: prime number theorem in progressions mod e, Mertens form].** P is the union of
the φ(e)/2 classes mod e where χ = −1, so Σ_{q ∈ P', q < z} 1/(q − 1) = ½ log log z + c_e + o(1). This gives:
- the sieve axiom of dimension κ = ½: ∏_{w ≤ q < z, q ∈ P'} (1 − g(q))⁻¹ ≤ (log z/log w)^{1/2}(1 + K/log w)
  for 2 ≤ w < z, with K = K(e);
- V(z) := ∏_{q ∈ P', q < z} (1 − g(q)) ≥ c₀(e)(log z)^{−1/2}.

**Step 4 (level ½) [lit: Bombieri–Vinogradov; Davenport, *Multiplicative Number Theory*, Ch. 28].**
For every A there is B with Σ_{k ≤ Q} max_{(a,k)=1} |π(x; k, a) − li(x)/φ(k)| ≪_A x/(log x)^A,
Q = x^{1/2}(log x)^{−B}. With D = x^{1/2}(log x)^{−B}/W:

  Σ_{d < D, d | P'(z)} |R_d| ≤ Σ_{k ≤ WD} max |π(x; k, a) − li(x)/φ(k)| ≪ x/(log x)^{A}.

**Step 5 (semi-linear lower bound) [lit: Rosser–Iwaniec β-sieve, κ = ½, sieving limit β = 1;
Friedlander–Iwaniec, *Opera de Cribro* (AMS Colloq. Publ. 57, 2010), Thm 11.12 and p. 225 (β(½) = 1);
Iwaniec, "Rosser's sieve", Acta Arith. 36 (1980) 171–202 (citation from memory); first used for this
kind of problem in Iwaniec, "Primes of the type φ(x, y) + A where φ is a quadratic form",
Acta Arith. 21 (1972) 203–234].** Under Steps 3–4, for s = log D/log z ≥ 1:

  S(A, P', z) ≥ X V(z) (f(s) + o(1)) − Σ_{d < D, d | P'(z)} |R_d|,

with o(1) → 0 as D → ∞, uniformly for s in compact sets. Here, for 1 ≤ s ≤ 3,

  f(s) = (e^γ/(πs))^{1/2} · log(1 + 2(s − 1) + 2√(s(s − 1))) = 2 (e^γ/(πs))^{1/2} arccosh √s.

The formula is from Opera de Cribro, as quoted in arXiv 2501.16723 §3; I did not see the book. Since
log(√s + √(s−1)) ≥ log(1 + √(s−1)) ≥ ½√(s−1) for s ≤ 2,

  **f(s) ≥ (e^γ/(2π))^{1/2} √(s − 1)  for 1 ≤ s ≤ 2.**

**Choice.** Fix 0 < η ≤ 1/10 (chosen at the end) and z = x^{1/2 − η}. Then s → s_η = 1/(1 − 2η) as
x → ∞, so s − 1 ≥ 2η for large x and f(s) ≥ c₁√η, with c₁ = (e^γ/π)^{1/2}. Since X ≫ x/log x and
V(z) ≥ c₀(log x)^{−1/2},

  S(A, P', z) ≥ c₂ √η · x/(log x)^{3/2}  for x ≥ x₁(e, η),  with c₂ = c₂(e) > 0 **not depending on η**.

**Step 6 (what the sifted elements look like).** Let N ∈ A have no prime factor of P below z.
- χ(N) = 1: for T = 2 because p ≡ r with χ(r) = 1, for T = 1 always (Lemma B).
- So Ω_P(N) is even.
- N ≤ (ex + 1)/4 < z³ for large x (η < 1/6), so Ω_P(N) ≤ 2.
- Hence either N has **no** prime factor in P, so p is a hard prime with no witness of kind T using e
  (Lemma A; p ≠ e), or N = q₁q₂m with q₁ ≤ q₂ in P, q₁ ≥ z and m composed of R-primes.
  Then m ≤ N/z² ≤ e·x^{2η}.

Let 𝒯 count the p ≤ x in the second case. Then

  #{p ≤ x hard, no kind-T witness using e} ≥ S(A, P', z) − 𝒯.

**Step 7 (the switching bound for 𝒯) [paper; quotes an upper-bound sieve].** Fix m and q₁. Then p is
determined by q₂:
- T = 2: p = 4mq₁q₂ − e;
- T = 1: p = (4mq₁q₂ − 1)/e, with q₂ in one class mod e.

So the count is at most #{n ≤ Y : n prime and L(n) prime}, with Y = (ex + 1)/(4mq₁) and L(n) = 4mq₁n − e
(resp. (4mq₁n − 1)/e on the class). This is a two-dimensional upper-bound sieve on the integers n ≤ Y
(Selberg's, or the β-sieve upper bound with κ = 2) [lit; e.g. Halberstam–Richert, *Sieve Methods* (1974),
Thm 3.12 type bound, theorem number from memory]. It is uniform in the coefficient because the sifted set is
all integers in an interval or class (remainders ≤ 2^{ω(d)}):

  ≤ C_e (a/φ(a))² · Y/(log Y)²,  a = mq₁.

Here Y ≥ q₂ ≥ z, so log Y ≥ (½ − η) log x ≥ ⅖ log x. Summing:

  𝒯 ≤ C'_e · x/(log x)² · Σ_{m ≤ e·x^{2η}, m R-smooth} (m/φ(m))²/m · Σ_{z ≤ q₁ ≤ √(ex)} (q₁/(q₁−1))²/q₁.

- Inner sum (Mertens): log((½ log x)/((½ − η) log x)) + O(1/log x) = −log(1 − 2η) + o(1) ≤ 3η.
- Outer sum (Euler product over R-primes ≤ y = e·x^{2η}, Step 3 for R):
  ≤ ∏_{q ≤ y, q ∈ R} (1 + 1/q + O(1/q²)) ≪_e (log y)^{1/2} = (2η log x)^{1/2}.

So **𝒯 ≤ C₃ η^{3/2} · x/(log x)^{3/2}**, C₃ = C₃(e), not depending on η.

**Step 8 (end).** #{…} ≥ (c₂√η − C₃η^{3/2}) x/(log x)^{3/2}. Take η = min(1/10, c₂/(2C₃)); the bracket is
≥ ½c₂√η > 0. ∎

The same upper-bound sieve gives ≪_e x/(log x)^{3/2} for the R-smooth count, so the order is exact.
The no-witness count can be larger (§4: e = 19).

**Why the half-dimensional case works and nothing larger does.** Three things are needed together:
1. the sieving limit β(½) = 1, which lets z go up to x^{1/2−η} with level x^{1/2};
2. parity (Lemma B), which kills an odd number of large P-primes;
3. z³ > N, which kills four.

The only leftover is "two P-primes, both near √x", and it costs η^{3/2} against η^{1/2}. This is the same
mechanism as Iwaniec's p − 1 = x² + y² (there P = primes ≡ 3 mod 4, χ = χ₄).

## 3. Extensions

### 3.1 Unconditionally [paper / judgement]

| target | shifts sieved | κ | works? |
|---|---|---|---|
| kind 2 with one e (Thm 1) | p + e | ½ | yes |
| kind 1 with one e (Thm 2) | ep + 1 | ½ | yes |
| both kinds with one e (= `NoWitnessWith p e`) | p + e, ep + 1 | 1 | no |
| kind 2 for all e ≤ E (k values of e ≡ 3 mod 4) | k shifts | k/2 | only k = 1 |
| both kinds for all e ≤ E (Brief 31 Prop. 3) | 2k shifts | k | no |

Where it fails (κ = 1, level ½), in step 5: the linear sieve has β = 2, so z ≤ D^{1/2} ≈ x^{1/4}, and
f₁(s) = 2e^γ log(s − 1)/s vanishes at s = 2. The leftover configurations, two P-primes ≥ x^{1/4} or
four, are not small either. The problem is of the same type as "infinitely many primes p with p − 1 and
p + 2 both sums of two squares". As far as I know that is open: arXiv 2501.16723 gets p − 1 a sum of two
squares with p + 2 only almost-prime [lit, abstract and §1 read; open status not checked further].

### 3.2 Under Elliott–Halberstam [heuristic sketch, not written out]

Level x^{1−ε} with κ = 1 allows s slightly above 2, so z = x^{1/2−η}, f₁(s) ≈ e^γ(s − 2) ≍ η and
V(z) ≍ (log x)^{−1}. Steps 6–7 go through shift by shift:
- each N has Ω_P ∈ {0, 2} with both primes near √x;
- the switching bound picks up an extra (log x)^{−1/2} from the other shift's sieve: 𝒯 ≪ η^{3/2} x/(log x)²
  against a main term ≍ η x/(log x)².

So **under EH, two shifts look provable**. That covers `NoWitnessWith p e` for one e (no witness of either
kind using e), or kind 2 for two values of e. This is more optimistic than `conditional.md` §2.5, which says
kind 1 + kind 2 "needs a level beyond what is known, even under EH". I think that sentence is too strong, but
my claim here is a sketch only. Three or more shifts (κ ≥ 3/2): known sieves have sieving limit > 2 for
κ > 1, so z < x^{1/2−c}, and the two-large-prime term no longer shrinks. The method stops at two shifts
even under EH.

## 4. Numerical guide [computed; a guide, not a proof]

`scripts/analysis/half_sieve_check.c` (5 s): all 179,468 hard primes p ≤ 10⁸ and e ∈ {3, 7, 11, 15, 19, 23}.
- "res": N has all prime factors in R.
- "no wit.": brute force over all a·b | N, no e | a + b.

Output: `notes/half-sieve-data/check-1e8.txt`.

| e | kind | res | no wit. | res/(x/(log x)^{3/2}) at x = 10⁶, 10⁷, 10⁸ |
|---|---|---|---|---|
| 3 | 2 | 97,374 | 97,374 | 0.0775, 0.0771, 0.0770 |
| 3 | 1 | 94,041 | 94,041 | 0.0744, 0.0744, 0.0743 |
| 11 | 2 | 51,520 | 58,615 | 0.0394, 0.0408, 0.0407 |
| 11 | 1 | 96,286 | 104,811 | 0.0740, 0.0763, 0.0761 |
| 19 | 2 | 53,368 | 100,497 | 0.0403, 0.0424, 0.0422 |
| 19 | 1 | 98,405 | 129,165 | 0.0754, 0.0776, 0.0778 |

- Lemma A: 0 primes have "res" and a witness, for every e and kind, composite e = 15 included.
- The ratio is flat, as Theorems 1–2 predict for the order x/(log x)^{3/2}.
- For e = 3, 7, 15 "res" = "no wit." exactly.
- About 54% of hard primes ≤ 10⁸ fail e = 3 for kind 2. This matches Brief 31 (C(II, 3, 1) covers 49%).
  The density → 0 only like (log x)^{−1/2}.

## 5. What is Lean-ready

- Lemma A and Lemma B are short with Mathlib's `jacobiSym` (`jacobiSym.mul_left`, `jacobiSym.at_neg_one`).
  They would give `NoWitnessWith`-style conclusions (kind 2 or kind 1 separately) from "every prime factor
  of N_T has (q/e) = 1". They generalise `CondFamilies.reduce` / `noWitness_of_cofactors`, where the
  cofactor is a prime ≡ 1 (mod e).
- Theorems 1–2 themselves are not Lean-feasible now: Mathlib has neither Bombieri–Vinogradov nor the β-sieve.
  A Lean version would take BV + semi-linear sieve as an explicit hypothesis, as `HypH` does for H.
