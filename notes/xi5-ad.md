# ξ₅ and type ad: is there a congruence proof?

Brief 21, branch `delegate/xi5-ad`. Builds on `notes/xi5-all-levels.md` (Brief 9) and `notes/xi5-pell.md`
(Brief 11), both on branch `research-notes`, and uses their notation: ξ(u) is u in Z₁₇ and 1 at every
other prime, ξ₅ = ξ(5), ξ₇ = ξ(7), τ is the integer target 5 or 7, and "level j" means v₁₇(m) = j. By
Lemmas 2.2–2.3 of xi5-all-levels only δ = 1 (d = 17d₁, a = 17^(j−1)a₁) has to be considered. Sections 1–3
are stated for an arbitrary prime p in place of 17, because the transfer argument needs that.

Labels:

* **[Lean]**: proved in Lean. *Nothing in this note is.*
* **[paper]**: proved here and not machine-checked.
* **[computed]**: an exhaustive computation, complete relative to the [paper] lemmas named next to it.
  Every hit it reports is re-checked from the definitions.
* **[computed, bounded]**: evidence only.
* **[heuristic]**: not a proof.

## 0. Answer, in short

**No congruence proof for type ad was found, and the computations say there is none of the kind the
brief asks for, except possibly modulo a few specific moduli that are not settled.** Type ad for ξ₅
stays open beyond the bounds of Briefs 9 and 11. What is new:

1. **A symmetric reduction** [paper] (§1). Type-ad data at level j with centre τ are equivalent to
   integers d₁, s, D, t, u ≥ 1 with k = 4d₁s², ρ = p^(j−1), B = kp − 2τ, W = kp + (τ−1)² and

   **D(τt² − Btu + τu²) = −kW,  ρ = D(t + τu)/W,**

   plus 4d₁s | t + u, 4d₁s | tD + (τ−1)ρ and p ∤ a₁d₁ with a₁ = (t + u)/(4d₁s). Equivalently
   c = tD − ρ and c̃ = uD − τρ satisfy c + τc̃ = Bρ and cc̃ = τρ² + kD. So D | kW (this is Lemma 4.1(2) of
   xi5-pell in symmetric form), and at each level one of c, c̃ is forced to within one or two values
   once (d₁, s) is chosen (Lemma 1.2). That gives a search that is O(τ²p^(j−2)) per prime and level
   (`xi_fastad.c`), against O(p^(j−1) log p) before.
2. **Level 2 is bounded** [paper] (§2). An integer τ ≥ 2 is a level-2 type-ad centre at a prime p only
   if p < p₀(τ) ≈ 6τ³ (Theorem 2.1; p₀(5) < 1071, p₀(7) < 2674). With a search below p₀ [computed]:
   **5 is a level-2 type-ad centre only at p ∈ {2, 3, 7}, and 7 only at p = 5** (p = 2, 3 are degenerate).
3. **So the level-2 transfer test of Brief 11 §4.4 was empty.** No prime p ≥ 11 can have 5 or 7 as a
   level-2 type-ad centre, for archimedean reasons, whatever its residues. The absence of a level-2
   transfer prime says nothing about congruence arguments; the first level where the test has content is
   level 3.
4. **Transfer search at levels 3 and 4** [computed] (§3). No prime p ≡ 17 (mod 280) below 10⁶ (805
   primes) has 5 or 7 as a level-3 type-ad centre, and none below 6000 (6 primes, 17 included) at level 4.
   More generally [computed, bounded], **no integer τ ≤ (p − 8)/8 is a type-ad centre at level 3 for any
   prime p < 700, or at level 4 for p < 120**. Together with item 2 this suggests that large primes are
   never type-ad centres for small integer targets, at any level. If so, the transfer test can never
   refute a congruence argument for type ad, and Brief 11's "route 1 is not refuted for ad" only reflected
   that.
5. **Quadratic characters are consistent with ξ₅** [paper + computed] (§4). The Jacobi-symbol identities
   that the equations force — the genus character at 17 (Lemma 2.3 of xi5-all-levels again), and the
   identity (τ/u) = (−1)^j together with u ≡ 17^(−j) (mod τ) — hold for ξ₅ at every level. Checked on
   677 solutions at other primes.
6. **The 17-adic part never obstructs, and mixed moduli 17²⁰·N′ do not either, for every N′ ≤ 200
   prime to 17 except 72, 120, 126, 144 (τ = 5) and 144 (τ = 7)** [paper + computed] (§5). In the
   generalised system (17 kept as a coefficient, ρ = 17^(j−1) replaced by a free integer R), the binary
   form behind each orbit is ramified at 17, so every orbit that meets 17 | R has v₁₇(R) unbounded along
   it (§5.1; for type B only some orbits do). Exact modular walks along the orbits then find, for every
   other N′ ≤ 200 prime to 17, a generalised solution with every side condition, 17²⁰ | R and
   R ≡ 17^i (mod N′). So no congruence obstruction exists modulo 17²⁰·N′ for those N′ (§5.2). The
   remaining moduli are joint conditions at two primes (R ≡ 1 mod 8 with R mod 9 or mod 15; R mod 9 with
   R mod 7). They look like a shortage of orbits (for τ = 5 a single orbit reaches R ≡ 1 mod 8; for τ = 7
   the moduli 72, 90 and 180 failed with the first 24 orbits and were reached with more), but they are
   not settled (§5.3).

The conjecture itself is untouched: ξ₅ is not an integer. Nothing here is in Lean, and nothing changes
the status of ξ₅: type ab is excluded at every level (Brief 9, now Lean), types B and ad stay open.

## 1. The reduction [paper]

### 1.1 Setting

Fix a prime p, a level j ≥ 1 and an integer τ ≥ 2 with p ∤ τ. Put ρ = p^(j−1), P = p^j = pρ and
Q = p^(2j−1) = Pρ. Type-ad data with δ = 1 at level j (xi5-all-levels §5.1 with 17 → p) are integers
d₁, x, y, D ≥ 1 with

  4d₁xy = Q + D,  D | x + y,  a₁ = (x + y)/D,  p ∤ a₁d₁.

Put m = 4a₁d₁, f = mx − 1, h = my − 1; then fh = 4a₁²d₁Q + 1. The centres are −f and −h (mod P).
Renaming x ↔ y we may assume **f ≡ −τ (mod P)**.

### 1.2 Lemma 1.1 (invariants)

Under 1.1, put t = (f + τ)/P, u = (τh + 1)/P, s = (x + τy)/P, k = 4d₁s², c = 4d₁sx − τρ and
c̃ = 4d₁sy − ρ. Then t, u, s are positive integers, and with B = kp − 2τ and W = kp + (τ−1)²:

1. c + τc̃ = Bρ and cc̃ = τρ² + kD;
2. tD = c + ρ and uD = c̃ + τρ;
3. t + u = 4a₁d₁s;
4. cP = 4d₁x² + τD and c̃P = 4d₁τy² + D; in particular c, c̃ ≥ 1, and D ≤ min(c + ρ, c̃ + τρ);
5. D(t + τu) = ρW and Dtu = k + ρ(τt + u); hence **D(τt² − Btu + τu²) = −kW**, so D | kW.

Conversely, integers d₁, s, D, t, u ≥ 1 with D(τt² − Btu + τu²) = −kW, ρ = D(t + τu)/W, 4d₁s | t + u,
4d₁s | tD + (τ−1)ρ and p ∤ a₁d₁, a₁ = (t + u)/(4d₁s), give type-ad data with centre τ:
x = (tD + (τ−1)ρ)/(4d₁s), y = (uD − (τ−1)ρ)/(4d₁s).

*Proof.*

* fy = mxy − y = a₁(Q + D) − y = a₁Q + x, so fy ≡ x (mod P), and f ≡ −τ gives x + τy ≡ 0: s is a
  positive integer. fh ≡ 1 (mod P) gives τh ≡ −1, so u is a positive integer; so is t.
* (1) c + τc̃ = 4d₁s(x + τy) − 2τρ = kpρ − 2τρ, and
  cc̃ = 4d₁s²·4d₁xy − 4d₁sρ(x + τy) + τρ² = k(Q + D) − kPρ + τρ² = kD + τρ².
* (2) tPD = 4d₁x·a₁D − D + τD = 4d₁x(x + y) + (τ − 1)D and P(c + ρ) = 4d₁x(x + τy) − (τ − 1)Q. Their
  difference is (τ − 1)(D + Q − 4d₁xy) = 0. The same computation gives uD = c̃ + τρ.
* (3) (t + u)P = f + τh + τ + 1 = m(x + τy) = msP.
* (4) cP = 4d₁x(x + τy) − τQ = 4d₁x² + τ(4d₁xy − Q), and likewise c̃P = 4d₁y(x + τy) − Q.
* (5) τ·(uD) + tD = c + τc̃ + (1 + τ²)ρ = ρW by (1) and (2). For the second, multiply the two equations of
  (2): tuD² = cc̃ + ρ(τc + c̃) + τρ², and τc + c̃ = D(τt + u) − 2τρ, so tuD² = kD + ρD(τt + u). Eliminating
  ρ between the two equations of (5) gives D(τt² − Btu + τu²) = −kW.
* Converse: the same identities read backwards give x + τy = sP, 4d₁xy = Q + D,
  x + y = D(t + u)/(4d₁s) = Da₁ and f = mx − 1 = tP − τ. ∎

Checked [computed] on 1695 type-ad solutions found by `xi_adlev`/`xi_fastad` (levels 2–4, many primes and
targets τ up to 400): every identity of 1–5 holds (`xi_ad_check.py`).

### 1.3 Lemma 1.2 (one variable is forced)

Let θ₋ < θ₊ be the roots of z² − Bz + τ² (θ₋θ₊ = τ², θ₋ + θ₊ = B). By 1.1(1)–(2),

  F(c) := c² − Bρc + τ²ρ² = −kτD,  G(c̃) := τc̃² − Bρc̃ + τρ² = −kD.

Since c + τc̃ = Bρ, either **c ≤ Bρ/2 (regime S)** or **c̃ ≤ Bρ/(2τ) (regime L)**. In regime S, F(c) < 0
puts c above θ₋ρ, and t ≥ 1 gives −F(c) ≤ kτ(c + ρ). On [θ₋ρ, (Bρ − kτ)/2] the slope of −F(c) is at
least kτ, so −F(c) − kτ(c + ρ) is increasing and the admissible c form an initial segment above θ₋ρ; for
p > τ it has one or two elements. Regime L is the same with G, the roots θ±/τ and −G ≤ k(c̃ + τρ). [paper]

Regime S is "x small" (x ≈ τρ/(4d₁s)); regime L is "y small".

### 1.4 Lemma 1.3 (k is bounded at each level)

If p ≥ 8τ + 8, then kp < 4τ²ρ + 2τ + 1 in regime S and kp < 4τρ + 2τ + 1 in regime L. [paper]

*Proof (regime S).* Suppose kp ≥ 4τ²ρ + 2τ + 1. Then θ₊ ≥ B − 1, so θ₋ρ = τ²ρ/θ₊ ≤ 1/4. For an
integer c ≥ 1 with c ≤ Bρ/2 we get c − θ₋ρ ≥ 3c/4 and θ₊ρ − c ≥ (θ₊ − θ₋)ρ/2 ≥ (kp − 4τ)ρ/2, because
(θ₊ − θ₋)² = kp(kp − 4τ) ≥ (kp − 4τ)². So −F(c) ≥ (3/8)c(kp − 4τ)ρ, while kτ(c + ρ) ≤ kτc(1 + ρ). Now
(3/8)(kp − 4τ)ρ > kτ(1 + ρ) is equivalent to k[(3/8)p − τ − τ/ρ] > (3/2)τ, which holds for p ≥ 8τ + 8
and k ≥ 4. So −F(c) > kτ(c + ρ), against 1.1(4). Regime L is the same with G and z± = θ±/τ: −G(c̃) ≥
(3/8)c̃(kp − 4τ)ρ > k(c̃ + τρ), and z₋ρ ≤ 1/4 follows from kp ≥ 4τρ + 2τ + 1. ∎

Lemmas 1.2–1.3 are the whole search in `xi_fastad.c`: per prime, the pairs (d₁, s) under the bound, at
most a few c or c̃ for each, then the full check from the definitions. For p < 8τ + 8 (needed only for
cross-checks and for p = 17 itself) it uses the general bound 4d₁ ≤ (τ + 1)ρ/s + 2, s ≤ (τ + 1)ρ/2
from §3.1.

## 2. Level 2 is bounded

### 2.1 Theorem 2.1 [paper]

Let τ ≥ 2 be an integer and p a prime with p ∤ τ. If τ is a level-2 type-ad centre at p (δ = 1), then
p < p₀(τ) := max(p₁, p₂, p₃, 4τ, 2τ + 2), where, with w = 2τ² + 4τ + 1 and w̃ = 8τ − 1,

* p₁ = ((τ² + 3τ) + √((τ² + 3τ)² + 64(3τ + 1)))/8,
* p₂ = (3τw + √(9τ²w² + 4(w² + τw)))/2,
* p₃ = (3τw̃ + √(9τ²w̃² + 4(τw̃² + w̃)))/2.

So p₀ ≈ 6τ³, p₀(5) = 1070.04…, p₀(7) = 2673.37….

*Proof.* At level 2, ρ = p, and the two equations of Lemma 1.2 read

  kc·p² = (c + τp)² + kτD,  kc̃·p² = τ(c̃ + p)² + kD.  (2.1)

*Step 1: c < p or c̃ < p, once p > p₁.* If c, c̃ ≥ p, then D ≤ c + p ≤ 2c and cc̃ = τp² + kD give
c̃ ≤ τp + 2k, and D ≤ c̃ + τp ≤ (1 + τ)c̃ gives c ≤ τp + (1 + τ)k. Then c + τc̃ = (kp − 2τ)p yields
k(p² − 3τ − 1) ≤ (τ² + 3τ)p, and with k ≥ 4 this forces p ≤ p₁.

*Step 2: c < p.* ε := kc − τ² is an integer, and by (2.1) ε = 2τc/p + c²/p² + kτD/p² > 0, so ε ≥ 1.
With c < p and D ≤ c + p < 2p: ε < 2τ + 1 + 2kτ/p, and k ≤ kc = τ² + ε. For p ≥ 4τ this gives
ε < τ² + 4τ + 2, so kc ≤ w, hence k, c ≤ w. Feeding this back,
ε ≤ 2τw/p + w²/p² + τ·kc/p² + kτ/p ≤ 3τw/p + (w² + τw)/p², and ε ≥ 1 forces p ≤ p₂.

*Step 3: c̃ < p.* ε̃ := kc̃ − τ ≥ 1, with ε̃ = 2τc̃/p + τc̃²/p² + kD/p² and D ≤ c̃ + τp. For p ≥ 2τ + 2,
ε̃ < 3τ + k(1 + τ)/p and k ≤ τ + ε̃ give ε̃ < 7τ, so kc̃ ≤ w̃; then ε̃ ≤ 3τw̃/p + (τw̃² + w̃)/p², and
ε̃ ≥ 1 forces p ≤ p₃. ∎

### 2.2 The complete list for τ = 5, 7 [paper + computed]

`xi_adlev` (the direct search, §3.1) and `xi_fastad` were run on every prime p < 2800 (above both values of p₀):

| τ | primes p at which τ is a level-2 type-ad centre | parameters (x, y, D, a₁, d₁) |
|---|---|---|
| 5 | 2, 3, 7 | p = 7: (1, 44, 9, 5, 2) |
| 7 | 5 | (1, 32, 3, 11, 1), (1, 18, 19, 1, 2) |

So 5 and 7 are level-2 type-ad centres at no prime p ≥ 11. The bound is far from sharp: for every
2 ≤ τ ≤ 12, a search of all primes up to 1.5·p₀(τ) finds no level-2 hit above p = 31 [computed]. As a
further check, `xi_fastad` ran over all 60167 primes p ≡ 17 (mod 280) below 10⁸ at level 2: no hit.

At p = 17 the integer level-2 centres start at 27 (then 48, 56, 82, 95, 96, …), and the level-3 ones at
75 (then 163, 227, …); there are none up to 400 at levels 4 and 5 [computed].

### 2.3 What this means for the transfer argument

Brief 11 §4.4 looked for a transfer prime at level 2 (p ≡ 17 mod 280 with 5 or 7 as a level-2 type-ad
centre) and found none below 4·10⁵. Theorem 2.1 explains why and shows that the test was empty: at level 2
the invariants k, c (or c̃) are bounded in terms of τ, so a large prime is never a centre, whatever its
residues. An argument that uses only "17 is a prime ≡ 17 (mod 280)" and works at every level j ≥ 2 at
17 would have to work at every level at every such prime, and level 3 is the first level where that has
content: there c ≈ τ²p/k is unbounded, and Lemma 1.3 allows k up to about 4τ²p.

## 3. The transfer search at levels 3 and 4

### 3.1 A bound for the direct search [paper]

In the direct search of xi5-all-levels §5.2 (x ≤ y), x + τy or y + τx equals sP, so y ≥ sP/(τ + 1).
Then 4d₁xy = Q + D ≤ Q + 2y gives **4d₁x ≤ (τ + 1)Q/(sP) + 2**; in particular 4x ≤ (τ + 1)p^(j−1) + 2.
At level 2 this cuts the x-range from √Q/2 to about 2p. `xi_adlev.c` is the direct search with this bound
and the incremental remainder of xi5-all-levels' FAST loop. On the 76 primes below 400 and all τ < 400
it gives exactly the hit set of `xi_levels ad` (which uses x ≤ √Q/2): 1565 hits, identical.

### 3.2 Results [computed, complete by Lemmas 1.1–1.3]

* **Level 3**, every prime p ≡ 17 (mod 280) with 17 < p < 10⁶ (805 primes), τ = 5 and 7: **no hit**
  (`xi_fastad 3 17 1000000 280 17 5 7`; 4.8·10¹⁰ pairs (d₁, s), 3.0·10⁵ candidates c or c̃, 28 min).
* **Level 4**, p ≡ 17 (mod 280) below 6000 (p = 17, 577, 857, 1697, 4217, 5897): **no hit**
  (`xi_fastad 4 17 6000 280 17 5 7`; 6.9·10⁹ pairs).

Cross-checks: `xi_fastad` and `xi_adlev` give identical hit sets at level 2 (primes < 200, τ ≤ 60: 174
hits), level 3 (primes < 60, τ ≤ 90: 43 hits) and level 4 (primes < 20, τ ≤ 60: 3 hits).

### 3.3 Small targets at large primes [computed, bounded]

For every prime p < 700 and every integer τ with 2 ≤ τ ≤ (p − 8)/8, τ is not a level-3 type-ad centre at
p; likewise at level 4 for p < 120 (`lvlscan`, §7). At level 2 this is Theorem 2.1. So the hypothesis

> (H) for p ≥ 8τ + 8, an integer τ is never a type-ad centre (δ = 1) at any level

holds in every case computed. If (H) is true, no transfer prime exists for type ad at any level, and the
transfer argument can neither refute nor support a congruence proof. Then the question is decided by
congruences at 17 itself, which is what §5 tests. [heuristic for the conclusion]

## 4. Quadratic characters [paper + computed]

Take p ≡ 1 (mod 4) with (τ/p) = −1 (true for p = 17 and τ = 5, 7, and for every p ≡ 17 mod 280),
level j ≥ 2.

* **The genus character at p.** The form H = τt² − Btu + τu² represents τ and has discriminant
  Δ₀ = B² − 4τ² = 16s²·pd₁(pd₁s² − τ), divisible by p exactly once. H(t, u) = −kW/D with
  kW ≡ k(τ−1)² (mod p) then forces (d₁D/p) = −1, which is Lemma 2.3 of xi5-all-levels again (δ odd, the
  centre a non-residue).
* **(τ/u) = (−1)^j.** Suppose t, u odd, coprime, and prime to 2d₁spτ. From Dtu − ρ(τt + u) = k
  (1.1(5)) mod t and mod u, (−ρud₁/t) = (−ρτtd₁/u) = 1. Multiply: (u/t)(t/u)(−1/t)(−1/u) = −1 since
  t + u ≡ 0 (mod 4); (d₁/t)(d₁/u) = 1 since u ≡ −t (mod 4d₁); (ρ/tu) = (tu/p)^(j−1) = (−τu²/p)^(j−1)
  = (−1)^(j−1) since t ≡ −τu (mod p) (from D(t + τu) = ρW, p ∤ D). So (τ/u) = (−1)^j.
* **u ≡ p^(−j) (mod τ).** 1.1(5) mod τ gives D·t ≡ ρ(kp + 1) and Dtu ≡ k + ρu, so k(Pu − 1) ≡ 0; if
  τ ∤ k, then Pu ≡ 1 (mod τ). For τ = 5 that gives (u/5) = (p/5)^j = (−1)^j for p ≡ ±2 (mod 5), which is
  the same sign as the previous item. For τ = 7 the same holds with (7/u) = (u/7)(−1)^((u−1)/2).

So the two character conditions coincide; neither excludes anything. `xi_ad_check.py` verifies all three
on the 677 solutions at primes p ≡ 1 (mod 4) with (τ/p) = −1 in the data (208 of them satisfy the
hypotheses of the second item): no exception. A quadratic-character argument sees ρ = p^(j−1) only
through symbols (ρ/·), i.e. through the parity of j and residues of p; at ξ₅ every such condition found
here is satisfied, as it must be for a point that is a non-square only at 17.

## 5. The 17-adic part and mixed moduli

### 5.1 The generalised system and its orbits

Keep 17 as a coefficient and replace ρ = 17^(j−1) by a free integer R ≥ 1. The *generalised system* is
Lemma 1.1's converse with R for ρ: D(τt² − Btu + τu²) = −kW, R = D(t + τu)/W ∈ Z, 4d₁s | t + u,
4d₁s | tD + (τ−1)R, 17 ∤ a₁d₁ (B = 17k − 2τ, W = 17k + (τ−1)²). Its solutions with R = 17^(j−1) are
exactly the type-ad data. As in xi5-pell §2, a *congruence obstruction* is a modulus N such that no
solution of the generalised system has R ≡ 17^(j−1) (mod N) for any j.

For fixed (d₁, s), D ranges over the divisors of kW, and for each D the solutions (t, u) of the
quadratic lie on finitely many orbits of the automorph M = [[(X + BY)/2, −τY], [τY, (X − BY)/2]] of H,
where X² − Δ₀Y² = 4 is the fundamental solution. Along an orbit every side condition is a congruence on
(t_n, u_n), hence periodic in n. [paper]

**The 17-adic zeros** [paper, checked]. If 17 ∤ d₁s, then 17 ∥ Δ₀ (Δ₀ = 16s²·17d₁(17d₁s² − τ)), so
X ≡ ±2 (mod 17) and M ≡ ±(identity + nilpotent) (mod 17). Hence R_n (mod 17) is, up to sign, an
arithmetic progression in n: an orbit meets 17 | R in one class of n mod 17 (or none). Above that, n ↦ R_n
is 17-adically analytic on the class, and the lifting never stopped in practice: on **every** orbit
computed with 17 ∤ s (52 of the 53 base orbits of §5.2's first pipeline; the exception has s = 17), the
classes with 17^K | R_n exist for every K ≤ 20, one class per K (two when ord₁₇(M) = 34). So 17-adically every such orbit accumulates at
R = 0, and **no modulus 17^K is an obstruction**. For type B only some orbits do this (xi5-pell §2.2).

### 5.2 Mixed moduli [computed]

Two independent pipelines:

* `xi_ad_adic.py`: base solutions from the direct generalised search `xi_fastad G 17 1 60000 τ` (28
  generalised solutions with R ≤ 6·10⁴ for τ = 5, 25 for τ = 7; the k-bound of Lemma 1.3 is used there as
  a heuristic because 17 < 8τ + 8, and the list agrees with a brute force for R ≤ 300, d₁ ≤ 12, s ≤ 4),
  their orbits, the classes with 17²⁰ | R by 17-adic lifting, then an exact walk along each
  class modulo 17²¹·4d₁s·τ·17D·N′.
* `xi_ad_mixed.py`: all (t, u)-orbits for d₁ ≤ 150, s ≤ 6 (u-search capped at 2·10⁴, so this is a
  sample of orbits, not all of them), the useful ones (some element meets every side condition with
  17² | R), then an exact walk modulo W·17³·4d₁s·N′ (run only for the N′ the first pipeline missed, and
  for their divisors). By the 17-adic structure above, 17² can be replaced
  by any 17^K on these classes.

An element found by either walk is a real solution of the generalised system (a power of M applied to
the base point) with all side conditions, 17^K | R and R ≡ 17^i (mod N′), hence R ≡ 17^(j−1)
(mod 17^K·N′) for suitable j. Results:

| τ | first pipeline (orbits of the R ≤ 6·10⁴ solutions) | second pipeline ((t, u)-orbits, d₁ ≤ 150, s ≤ 6) | N′ ≤ 200 still missing |
|---|---|---|---|
| 5 | 28 orbits; 185 of 189 N′; missing 72, 120, 126, 144 | 341 orbits, 20 useful; 72, 120, 126, 144 still missing; 8, 9, 16, 24, 36, 48 reached | 72, 120, 126, 144 |
| 7 | 24 orbits; 185 of 189 N′; missing 72, 90, 144, 180 | 502 orbits, 16 useful; 72, 90, 180 reached; 144 missing | 144 |

Examples of the elements found (base points; the element itself is M^n of it for a large n):
τ = 7, N′ = 72: (d₁, s, D) = (20, 5, 127), (t, u) = (74060346, 15254); τ = 7, N′ = 90 and 180:
(62, 1, 1063), (t, u) = (5456582, 9090). The full lists are in `notes/xi5-ad-data/`.

So for these N′ **no congruence obstruction exists modulo 17²⁰·N′** for type ad at ξ₅ (resp. ξ₇): a
proof of the kind "reduce mod N and use reciprocity" with such an N cannot work. This is the type-ad
counterpart of xi5-pell §2.2 for type B, and it is exact rather than sampled.

### 5.3 The remaining moduli

For τ = 5 the moduli 72 = 8·9, 120 = 8·15, 126 = 2·7·9 and 144 = 16·9, and for τ = 7 the modulus 144, were
not reached. The targets are the powers of 17: R ≡ 1, 17 (mod 72 and mod 144), R ≡ 1, 17, 49, 113
(mod 120), i.e. R ≡ 1 (mod 8) with (R/15) = 1, and R ≡ 17^i (mod 126), i.e. R ≡ ±1 (mod 9) with the
matching square class mod 7. Every divisor tested (8, 9, 16, 24, 36, 48) is reached. What the data say:

* **Very few orbits reach R ≡ 1 (mod 8).** For τ = 5 exactly one orbit in both pipelines does,
  (d₁, s, D) = (3, 1, 55). Along one orbit R mod 8, mod 9, mod 5 are all functions of n modulo short
  periods, so they are tied together, and one orbit realises only a few joint residues: on (3, 1, 55),
  R ≡ 1 (mod 8) forces R ≡ 41 or 73 (mod 120) and R ≡ ±2 (mod 9). With d₁ = 3 the prime 3 divides the
  discriminant Δ₀ of that orbit's form, so a genus character fixes a quadratic symbol at 3 there; that is
  a property of this orbit, not of the system. [computed]
* **The misses shrink as the orbit set grows.** For τ = 7, 72, 90 and 180 were missing with 24 orbits and
  were reached with 502 (16 useful). [computed]
* **72, 126 and 144 are not of quadratic-character type**: a Jacobi-symbol condition sees R mod 8 and R
  mod odd primes, never R mod 9 as opposed to mod 3, and N′ = 24, 36 are reached. 120 is of quadratic type
  ((R/15) = 1 given R ≡ 1 mod 8), but the generic character identities of §4 put no condition on (R/3),
  and for τ = 7 the same modulus 120 is reached. [paper for the first sentence, heuristic for the
  conclusion]

So I expect these moduli to be reached with more orbits, but it is not proved. The limiting factor is the
orbit generation: `xi_ad_tu.py` finds an orbit only if it has a point with u ≤ 2·10⁴, and for d₁ > 150
almost no orbits pass that test (37 orbits, none useful, for 150 < d₁ ≤ 400, s ≤ 2). A proper
generalised-Pell solver (reduced forms instead of a u-search) would remove that limit; that is the obvious
next step if anyone wants to settle 72 and 144. A real obstruction modulo 17²⁰·144, say, would be a new
phenomenon (not Brauer–Manin of quadratic type) and would deserve a proof attempt.

## 6. What is left, and Lean

* No proof for type ad was found, so there is nothing about ξ₅ to formalise. Theorem 2.1 is elementary
  (integer inequalities after Lemma 1.1) and could be formalised in a few hundred lines against the main
  package's I1 family, but it is a statement about level 2 at large primes, not about ξ₅. Lemma 1.1 would
  be the reusable part: it turns type-ad membership into the norm equation of a binary quadratic form.
* The route the brief proposed (congruences plus reciprocity) is, by §4 and §5, very unlikely to work:
  the 17-adic part never obstructs, the quadratic characters are all consistent, and the mixed moduli
  that are still open are not of quadratic-character type. The transfer test (§2.3, §3.3) cannot decide
  the question if (H) holds.
* What remains for ξ₅ and type ad is what xi5-pell §6 says: infinitely many invariants (d₁, s, D), each a
  family of Pell orbits, with a power-of-17 condition on a binary recurrence (R_n = 17^(j−1)). Lemma 1.1
  makes the orbits explicit (§5.1); with Baker–Yu bounds each orbit is finite, but there are infinitely
  many.
* Combined with Brief 9/17 (type ab excluded at every level, Lean), only types B and ad stay open for ξ₅,
  as before. The brief's hope of leaving only type B open is not realised.

## 7. How to check

```
git fetch origin delegate/xi5-ad && git checkout delegate/xi5-ad
cd scripts/analysis
gcc -O3 -march=native -o /tmp/adlev xi_adlev.c
gcc -O3 -march=native -o /tmp/fastad xi_fastad.c -lm
pip install --break-system-packages sympy      # only for the cross-check helpers
/tmp/adlev 2 2 2800 1 0 5 5; /tmp/adlev 2 2 2800 1 0 7 7        # §2.2 (0.1 s)
/tmp/fastad 2 2 2800 1 0 5 7                                    # §2.2, second program
/tmp/fastad 2 17 100000000 280 17 5 7                           # §2.2, level 2 to 1e8 (1 s)
/tmp/fastad 3 17 1000000 280 17 5 7                             # §3.2, level 3 (about 30 min)
/tmp/fastad 4 17 6000 280 17 5 7                                # §3.2, level 4 (a few min)
/tmp/adlev 3 5 60 1 0 31 90 > a.txt; /tmp/fastad 3 5 60 1 0 $(seq 31 90) > f.txt   # §3.2 cross-check
python3 xi_ad_check.py a.txt f.txt                              # §1.2 identities, §4 characters
/tmp/fastad G 17 1 60000 5 > G5.txt; python3 xi_ad_conv.py G5.txt 5 > G5c.txt      # §5.2 (2 min)
python3 xi_ad_adic.py 5 G5c.txt 20 200                          # §5.2 first pipeline (20 s)
python3 xi_ad_brute.py 5 300                                     # §5.2 brute-force check of the generator
python3 xi_ad_mixed.py 5 150 6 20000 0 m5.json 72,120,126,144,8,9,16,24,36,48   # §5.2 second pipeline (15 min)
python3 xi_ad_mixed.py 7 150 6 20000 0 m7.json 72,90,144,180,8,9,16,24,36,48
bash xi_ad_lvlscan.sh 3 23 700; bash xi_ad_lvlscan.sh 4 23 120   # §3.3 (3 min; prints nothing)
```

Usage lines: `adlev j pmin pmax mod res taumin taumax`, `fastad j pmin pmax mod res tau...`,
`fastad G p Rmin Rmax tau...` (generalised system with p as coefficient). The data of §2.2, §3.2 and §5
are in `notes/xi5-ad-data/`. Everything is single-threaded and uses a few MB.
