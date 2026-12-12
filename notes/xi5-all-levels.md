# ξ₅ at every level: what is proved, what is computed

Brief 9. The question is (a) of Brief 3: does ξ₅ lie in *any* family class, at any power 17^j?
Here ξ(u) is the profinite point that is u in Z₁₇ and 1 in Z_ℓ for every prime ℓ ≠ 17, and
ξ₅ = ξ(5), ξ₇ = ξ(7). The setting, the seven families and the three parameter types (ab, B, ad)
are those of `notes/frontier-theory.md` (branch `delegate/frontier-theory`, commit 3b22896),
§1 and §5.1. The *level* of a family class is j = v₁₇(m), where m is its modulus.

Labels, as in `frontier-theory.md`:

* **[Lean]**: proved in Lean. *Nothing in this note is.*
* **[paper]**: a proof written out here, not machine-checked.
* **[computed]**: an exhaustive computation. It is complete only relative to the [paper] reductions and
  bounds it uses, which are named next to it. Every hit it would report is re-checked against the defining
  conditions.
* **[computed, bounded]**: a bounded search or a random sample. It is evidence, not a proof.
* **[heuristic]**: not a proof.

Every statement below also relies on the reduction of `frontier-theory.md` §5.1 from the seven families
to the three types. That reduction is [paper] there and was cross-checked there against a direct search
from the family definitions. §7 adds one more cross-check.

## 0. Answer, in short

Question (a) is **not settled**. There is no proof that ξ₅ lies in no family class, and no family class
containing ξ₅ was found. What is new:

1. **Type ab is excluded at every level** (Theorem 3.4) [paper + computed, exhaustive within proved bounds].
   No class of type II1, I2 with 17 ∤ f, or I4, at any level, contains ξ₅, ξ₇, ξ(5⁻¹) or ξ(7⁻¹). The
   proof eliminates P. It shows that an integer τ can be a type-ab centre only at finitely many moduli
   (in the reduced form of Lemma 2.1). For τ = 5 these moduli are {2, 3, 6, 7, 8, 12}; for τ = 7 they
   are {2, 5, 10, 11, 15, 18, 22, 23, 30, 44}. Neither list contains a power of 17.
2. **Type ad reduces to δ = 1** (Lemmas 2.2 and 2.3) [paper]. A type-ad class depends on a, d only
   through a²d. By quadratic reciprocity, v₁₇(d) is odd in every type-ad class containing a point ξ(u).
   So a type-ad class containing ξ(u) at level j gives one with d = 17d₁ and a = 17^(j'−1)a₁ at some
   level j' ≤ j. At each level only one value of α needs searching. Lemma 2.3 proves, for these points,
   the I1/II3/I3 parity rule that frontier-theory §3 lists as [computed, bounded].
3. **Search to higher levels** [computed]. A new targeted search, `xi_levels.c`, uses the target residue
   to cut the parameter space. Type B takes O(√P) and type ad takes O(P log P); the old search took
   O(P log P) for every type. Level 5 now takes 0.14 s instead of about 5 minutes. Results:
   * ξ₅ and ξ₇ lie in no type-B class with v₁₇(m) ≤ 13;
   * ξ₅ and ξ₇ lie in no type-ad class with v₁₇(m) ≤ 9. Levels ≤ 8 were searched for every α, without
     Lemma 2.3. Level 9 was searched for α ≤ 8; the remaining α = 9 (δ = 0) is excluded by Lemma 2.3.
     By Lemmas 2.2 and 2.3, they lie in no type-ad class with v₁₇(4a²d) ≤ 18.
4. **Combined.** ξ₅ and ξ₇ (and ξ(5⁻¹), ξ(7⁻¹)) lie in **no family class with v₁₇(m) ≤ 9** [computed,
   relying on §5.1 of frontier-theory and on §2–§5 here]. The previous bound was 5. So 2521 mod 14280 and
   10921 mod 14280 are not finite unions of family classes whose moduli have v₁₇ ≤ 9 (§6).
5. **What blocks a full proof** [paper for the algebra, heuristic for the conclusion]. For types B and ad,
   the centre condition also eliminates P. What is left is a binary quadratic equation, a conic. Its
   integer points come in infinite Vieta/Pell orbits (§4.2, §5.1), unlike type ab. ξ₅ would be covered
   exactly when some linear form on some such orbit takes a value s·17^j. That is an exponential
   Diophantine question over infinitely many orbits, and I know no method that settles it. It is not a
   named open problem; I am not claiming it is one.
6. **A correction to Brief 9's item 2.** 7 ≡ 5⁻¹ only mod 17; mod 289 the inverse of 5 is 58. The
   symmetry u ↦ 1/u maps ξ₅ to ξ(5⁻¹), not to ξ₇. So ξ₇ is *not* free and is treated separately below,
   as `frontier_point` already did. The symmetry gives ξ(5⁻¹) and ξ(7⁻¹) for free.

The conjecture itself is untouched: ξ₅ is not an integer. All of this is about the limits of the
covering method.

## 1. Setting

Fix P = 17^j, j ≥ 1. By §5.1 of frontier-theory, ξ(u) lies in a family class of level j exactly when
u ≡ c (mod P) for a *centre* c of one of three parameter types. Here τ denotes the integer 5 or 7, and
"τ is a centre" means τ mod P is.

**Symmetry** [paper, frontier-theory §5.1]. At each level the centre set is closed under c ↦ c⁻¹. In
type ab, II1 ↔ I4; in type B, a ↔ w; in type ad, f ↔ h. So ξ(u) is covered at level j iff ξ(u⁻¹) is.
For a rational target τ = λ/ν, the inverse is ν/λ. Below, targets are taken in pairs {τ, τ⁻¹}.

## 2. Two reductions [paper]

**Lemma 2.1 (type ab: drop the common power of 17).** Let (a, b, e) be a type-ab class at level j,
a = 17^α a₁, b = 17^β b₁ with α ≤ β and 17 ∤ a₁b₁, containing ξ(u). Then α < β. Put Z = 17^(β−α).
Then (a₁, Zb₁, e) is a type-ab class of the same kind, at level β − α ≤ j, containing ξ(u).

*Proof.* If α = β, then a₁ + b₁ = c₁e with e = 4a₁b₁k − 1 ≥ 4a₁b₁ − 1 > a₁ + b₁, which is impossible.
So α < β. Since e ≡ −1 (mod 4a₁b₁) and e ≡ −u or −u⁻¹ (mod P), e is prime to 17. Hence
17^α | (a + b)/e and e | a₁ + Zb₁. Also gcd(e, 4a₁Zb₁) = 1. The new modulus 4a₁Zb₁ has the same prime-to-17
part 4a₁b₁, and 17-part Z | P. So the conditions "−e ≡ 1 (mod 4a₁b₁)" and "−e (or −1/e) ≡ u (mod Z)"
follow from the old ones. ∎

So for type ab it is enough to take α = 0, a = a₁, b = Zb₁ with Z = P.

**Lemma 2.2 (type ad: only a²d matters).** Let (a, d, f) be a type-ad class (I1 form: f | 4a²d + 1,
residue −f mod 4ad) at level j = α + δ, with a = 17^α a₁ and d = 17^δ d₁, containing ξ(u). Put
a' = 17^(α + ⌊δ/2⌋) a₁ and d' = 17^(δ mod 2) d₁. Then (a', d', f) is an I1 class at level
α + ⌈δ/2⌉ ≤ j containing ξ(u).

*Proof.* a'²d' = a²d, so f | 4a'²d' + 1. The prime-to-17 part of 4a'd' is 4a₁d₁, as before. Its 17-part
divides that of 4ad, so −f ≡ 1 (mod 4a₁d₁) and −f ≡ u (mod 17^(α+⌈δ/2⌉)) still hold. The II3 and I3
cases of type ad have the same data (a₁, d₁, f), so the reduced class is again an I1 class. ∎

Consequence: excluding type ad at all levels ≤ J excludes every type-ad class with
v₁₇(4a²d) = 2α + δ ≤ 2J. That includes, for example, every class with α = 0 and δ ≤ 2J. There is no
analogous reduction for type B: P = 17^j sits in the modulus f = gP as one block.

**Lemma 2.3 (type ad: δ is odd).** Let (a, d, f) be type-ad data at level ≥ 1: a = 17^α a₁,
d = 17^δ d₁, 17 ∤ a₁d₁, α + δ ≥ 1, f | 4a²d + 1 and f ≡ −1 (mod 4a₁d₁). Then δ is odd, and the centres
−f and −h are non-residues mod 17. No condition on the target is needed.

*Proof.* Since 4a²d ≡ −1 (mod f) and gcd(2a, f) = 1, −d ≡ (2a)⁻² is a square mod every prime of f, so
the Jacobi symbol (−d/f) is 1. Write d₁ = 2^t·d₁' with d₁' odd. Compute the factors of
(−d/f) = (−1/f)·(17/f)^δ·(2/f)^t·(d₁'/f):

* f ≡ 3 (mod 4), so (−1/f) = −1. If t ≥ 1, then 8 | 4d₁ | f + 1, so (2/f) = 1.
* 17 | ad and f | 4a²d + 1, so 17 ∤ f. Put u = −f mod 17. Then (17/f) = (f/17) by reciprocity, since
  17 ≡ 1 (mod 4), and (f/17) = (−u/17) = (u/17), because −1 is a square mod 17.
* (d₁'/f) = (f/d₁')·(−1)^((d₁'−1)/2 · (f−1)/2) = (−1/d₁')·(−1)^((d₁'−1)/2) = 1. This uses f ≡ −1 (mod d₁')
  and that (f − 1)/2 is odd.

So 1 = (−d/f) = −(u/17)^δ. Hence δ is odd and (u/17) = −1. The cofactor h gives the same with u⁻¹. ∎

The points ξ(u) are 1 at every prime of 4a₁d₁. That is why f ≡ −1 (mod 4a₁d₁) here. For a general
near-square the same computation gives the I1 rule "v_p(d) odd" of frontier-theory §3 (Brief 10).
Checked [computed]: all 604 type-ad parameter sets with a non-residue centre found at levels 2–4 have δ
odd. A search for data with δ even at level 10 (α = 6, 7.7·10⁶ trials) found none.

Combined with Lemma 2.2: every type-ad class containing ξ(u) yields one with δ = 1, i.e.
(α, δ) = (j' − 1, 1), at a level j' ≤ j. So, given that levels < j are excluded, level j needs only
α = j − 1 (Q = 17^(2j−1)).

## 3. Type ab at every level

### 3.1 The equation [paper]

By Lemma 2.1, take α = 0 and Z = P = 17^j. The type-ab data are a₁, b₁, k, c₁ ≥ 1 with 17 ∤ a₁b₁ and
e = 4a₁b₁k − 1, and

  c₁e = a₁ + Zb₁,  equivalently  b₁(4a₁kc₁ − Z) = a₁ + c₁.  (1)

Here 17 ∤ c₁, since 17 ∤ a₁ + Zb₁. The centre is −e (II1, I2 with 17 ∤ f) or −1/e (I4).

* II1 centre τ: e ≡ −τ (mod Z). Multiplying by c₁ and using c₁e ≡ a₁ gives a₁ + τc₁ ≡ 0 (mod Z), and
  conversely, since c₁ is a unit mod Z. Write **a₁ + τc₁ = μZ** with μ ≥ 1.
* I4 centre τ: τe ≡ −1, so **τa₁ + c₁ = μZ**.

### 3.2 Eliminating Z [paper]

Multiply (1) by μ and replace μZ:

* II1: **4μk·a₁b₁c₁ = (b₁ + μ)·a₁ + (τb₁ + μ)·c₁**;
* I4: **4μk·a₁b₁c₁ = (τb₁ + μ)·a₁ + (b₁ + μ)·c₁**.  (★)

Conversely, a positive solution of (★) with μ | a₁ + τc₁ (resp. τa₁ + c₁) gives a solution of (1) with
Z := (a₁ + τc₁)/μ (resp. (τa₁ + c₁)/μ). The modulus Z is no longer a free parameter: it is read off from
the solution.

### 3.3 Bounds [paper]

Write (★) as M·a₁c₁ = B_a·a₁ + B_c·c₁, where M = 4μkb₁ and B_a + B_c = (τ+1)b₁ + 2μ.

1. M·a₁c₁ ≤ (B_a + B_c)·max(a₁, c₁), so M·min(a₁, c₁) ≤ (τ + 1)b₁ + 2μ.
2. Hence min(a₁, c₁) ≤ (τ+1)/(4μk) + 1/(2kb₁) ≤ 2 for τ ≤ 7. Hence also b₁(4μk − τ − 1) ≤ 2μ.
3. **If 4μk ≥ τ + 2:** then b₁ ≥ 1 gives μ(4k − 2) ≤ τ + 1. So μ ≤ 4, k ≤ 2 and b₁ ≤ 2μ ≤ 8.
4. **If 4μk ≤ τ + 1:** then μk ≤ 2. Say a₁ = m ≤ 2; the case c₁ = m is the same with the roles exchanged.
   * Then c₁ = m(λ_a b₁ + μ)/(G b₁ − μ), where G = 4μkm − λ_c ≥ 1 and λ_a, λ_c ∈ {1, τ} are the
     coefficients of b₁ in B_a and B_c.
   * So c₁ − mλ_a/G = mμ(G + λ_a)/(G(Gb₁ − μ)) > 0. Then Gc₁ − mλ_a is a positive integer, and
     Gb₁ ≤ μ(1 + m(G + λ_a)).
   * So b₁ ≤ 2(1 + 2(15 + 7)) = 90.

### 3.4 The finite list and the theorem

`xi_ab_moduli.py` enumerates μ, k ≤ 12, b₁ ≤ 3000 and min(a₁, c₁) ≤ 2, which is a superset of the
bounds of §3.3. It also brute-forces a box (μ ≤ 5, k ≤ 3, b₁ < 120, a₁ < 60) to confirm that no
solution has min(a₁, c₁) ≥ 3. [computed, exhaustive within the bounds]

The complete list for τ = 5, form II1 (I4 gives the same moduli):

| Z | μ | k | a₁ | b₁ | c₁ | e |
|---|---|---|---|---|---|---|
| 12 | 1 | 1 | 2 | 1 | 2 | 7 |
| 8 | 1 | 1 | 3 | 1 | 1 | 11 |
| 7 | 1 | 1 | 2 | 3 | 1 | 23 |
| 6 | 1 | 2 | 1 | 1 | 1 | 7 |
| 8 | 2 | 1 | 1 | 1 | 3 | 3 |
| 3 | 2 | 1 | 1 | 2 | 1 | 7 |
| 2 | 3 | 1 | 1 | 1 | 1 | 3 |

For τ = 7 there are 11 solutions, with Z ∈ {2, 5, 10, 11, 15, 18, 22, 23, 30, 44}. The primes 11 and 23
there match the level-1 data: 7 is a type-ab centre mod 11 and mod 23, and nowhere else among the
primes 11–397 (§4.2 table).

**Theorem 3.4** [paper + computed, exhaustive within proved bounds]. For τ ∈ {5, 7}, the points ξ(τ) and
ξ(τ⁻¹) lie in no family class of type ab (II1; I2 with 17 ∤ f; I4) at any level.

*Proof.* By Lemma 2.1, such a class gives one with α = 0 and Z = 17^j' for some j' ≥ 1, and so a
solution of (★) with that Z. No solution has Z a power of 17. For τ⁻¹, use the symmetry II1 ↔ I4. ∎

The argument works for any integer target τ: the set of moduli at which τ is a reduced type-ab centre is
finite and computable. That is special to type ab. In (★) every variable is bounded once Z is gone.

## 4. Type B

### 4.1 The centre condition and the identities [paper]

Type B data are a, d, g ≥ 1 with g | 4a²d + 1, 17 ∤ g and 4ad | gP + 1. Write w = (gP + 1)/(4ad) and
r = (a + w)/g, which is an integer. The centre is −4a²d ≡ −a/w (mod P), using w ≡ 1/(4ad). Take a target
λ/ν (τ = λ/1, τ⁻¹ = 1/λ, and for I3 with 17 | f, τ² and τ⁻²). The condition is **νa + λw = sP** with
s ≥ 1. Then:

* (B1) μP = 4νa²d + λ, where μ = 4ads − λg ≥ 1;
* (B2) h₀ := (4a²d + 1)/g = 4adr − P, and s(4adρ − λ) = μ(ρ + λa), where ρ = rμ − νa ≥ 1;
* (B3) **4adrs·w = (a + w)(νa + λw) + rs**. This identity does not contain P;
  P = (νa + λw)/s.

For λ = 5, ν = 1, (B1) is the brief's "−4a²d ≡ 5". All three identities hold on all 78 type-B centres
found at level 3 [computed].

### 4.2 Why the ab argument does not carry over [paper + heuristic]

Fix (d, r, s). Then (B3) is the binary quadratic equation

  νa² − (4drs − λ − ν)·aw + λw² = −rs.

It is invariant under the Vieta moves a ↦ (λw² + rs)/(νa) and w ↦ (νa² + rs)/(λw). For
4drs > λ + ν + 2√(λν) the form is indefinite. Its integer points then lie on infinite orbits along which
a, w, and so P, grow geometrically. Unlike (★), nothing bounds the variables. Along one orbit P is a
linear recurrence. One expects only finitely many powers of 17 on each orbit; this would be an S-unit
argument, which I have not checked. But there are infinitely many orbits.

The level-1 data agree [computed, `xi_levels all p 1 τ` for the primes 11 ≤ p ≤ 397]:

| target | type ab | type B | type ad |
|---|---|---|---|
| 5 | none | p ∈ {13, 37, 47, 53, 107, 283} | none |
| 7 | p ∈ {11, 23} | p ∈ {11, 13, 23, 173, 179, 239, 331, 349} | p ∈ {11, 23} |

Type ab hits only the primes of the finite lists of §3.4. Type B keeps appearing at large primes.

### 4.3 Search [paper reductions, computed results]

* **Smaller orientation.** By reflection, take a ≤ w. Then 4adw = gP + 1 ≤ (a + w)P + 1 ≤ 2wP + 1, so
  4ad ≤ 2P + 1 (frontier-theory §5.2).
* **Target.** −4a²d ≡ C (mod P) with C ∈ {τ, τ⁻¹, τ², τ⁻²}. The cases τ⁻¹ and τ⁻² are the reflected
  orientation; τ², τ⁻² come from I3 with 17 | f. So a²d ≡ K := −C/4 (mod P).
* **Enumeration.** Either a or d is ≤ S = ⌊√((2P+1)/4)⌋.
  * For a ≤ S, d ≡ K/a² is one residue, and it is kept if 4ad ≤ 2P + 1.
  * For d ≤ S, a ≡ ±√(K/d) (Hensel lifting), kept if a > S and 4ad ≤ 2P + 1.
  * In total O(S) = O(√P) pairs.
* **Divisor test.** g ≡ −P⁻¹ (mod 4ad) and g | N = 4a²d + 1. The cofactor h₀ = N/g satisfies
  h₀ ≡ −P (mod 4ad). Either g ≤ √N or h₀ ≤ √N, and √N/(4ad) < 1/(2√d) ≤ 1/2. So each side has at most
  one candidate in its residue class.
  * g | a + w is automatic: 4ad(a + w) = N + gP and gcd(g, 4ad) = 1.
  * The orientation a ≤ w is gP ≥ 4a²d − 1.

**Result** [computed]: for j = 1, …, 13, neither 5 nor 7 is a type-B centre (B or I3B). Run times for both
targets: 26 s at j = 11, 81 s at j = 12, 239 s at j = 13. The time grows by about √17 per level.

## 5. Type ad

### 5.1 The identities [paper]

Type ad data: α ∈ [0, j], Q = 17^(α+j), d₁, x, y, D ≥ 1 with **4d₁xy = Q + D** and **D | x + y**. Put
a₁ = (x + y)/D (with 17 ∤ a₁d₁), m' = 4a₁d₁, f = m'x − 1 and h = m'y − 1. Then fh = 4a²d + 1. Two more
facts:

* fD = 4d₁x² + Q;
* D ≡ 4d₁xy (mod P), so **f ≡ x/y and h ≡ y/x (mod P)**. The centres are −x/y and −y/x.

Target τ (centre −f): **x + τy = sP**, s ≥ 1. The brief's variables are f = tP − τ and τh = KP − 1, with
m' | tP − τ + 1 and m' | t + K. They satisfy

  s = (t + K)/m',  yt = s + A,  xK = s + τA  (A = a = 17^α a₁),  tKP − t − τK = τ·A·m'.

For τ = 5 the last one is the brief's 5·17^α a₁ m = K(tP − 5) − t. Eliminating P gives

  (AD) **s(4a₁d₁xy − x − y) = 17^α a₁ (x + τy)**, i.e. 4a₁d₁s·xy = (s + 17^α a₁)x + (s + τ17^α a₁)y.

(AD) holds on all 75 type-ad centres found at level 3 [computed]. It has the shape of (★), but
17^α = P/17^δ is still in the coefficients. By Lemmas 2.2 and 2.3 one may take δ = 1. Substituting
17^α = (x + τy)/(17s) gives the conic

  a₁(x + τy)² = 17s²(4a₁d₁xy − x − y).

For fixed (a₁, d₁, s) this has a quadratic part with linear terms. Its integer points again form
infinite orbits, as in §4.2 [paper for the algebra, heuristic for the orbit count]. So the
finite-list argument of §3 does not apply.

### 5.2 Search [paper reductions, computed results]

* Unordered pair x ≤ y, so 4x² − 2x ≤ Q and y ≤ (Q + x)/(4x − 1) (frontier-theory §5.2).
* For each x, the targets fix y modulo P: y ≡ −x/τ or y ≡ −τx.
* Given (x, y), d₁ = ⌊Q/(4xy)⌋ + 1 is forced, because 1 ≤ D ≤ x + y < 4xy. So D = 4xy − (Q mod 4xy)
  costs one division.
* Cost: about Σ_x Q/(4xP) ≈ 17^α·log(√Q) per target. That is O(P log P) at α = j.
  * Level 7: 7.7·10⁹ steps, 84 s.
  * Level 8: 7.5·10¹⁰ steps per target, 128-bit, 22 minutes per target with the plain loop.

**Results** [computed]:

* For j = 1, …, 8 and every α ∈ [0, j], neither 5 nor 7 is a type-ad centre. This does not use
  Lemma 2.3. At level 8 the search met no type-ad solution at all in the target residue classes.
* For j = 9 and α ∈ [0, 8], neither is a centre. With the faster loop below this took 7.6·10¹⁰ y-steps
  and 12 minutes per target. Again no type-ad solution at all was met in the target classes. The
  remaining α = 9 (δ = 0) is excluded by Lemma 2.3.
* With Lemmas 2.2 and 2.3: ξ₅ and ξ₇ lie in no type-ad class with v₁₇(4a²d) ≤ 18.

**Faster loop** (`FAST=1`). The residues of y are updated by addition as x grows. The remainder Q mod 4xy
is updated incrementally as y grows by P: the quotient changes slowly, and it is recomputed exactly when
the update would need more than a few corrections.
* It gives output identical to the plain loop at levels 3–7, step counts included.
* It finds every type-ad centre generated independently with Q = 17¹⁷ (levels 10 and 15, 8 targets).
  These were built from (x, d₁, D) with D | 4d₁x² + Q and checked as fh = 4a²d + 1.

**Overflow found and fixed.** For Q ≥ 3·2⁶⁴ (level ≥ 9) y can exceed 2⁶⁴, and the first version kept y in
64 bits. Level 8 is not affected: there y ≤ (17¹⁶ + 1)/3 + P < 2⁶⁴. y, a₁, d₁ and the hit check are now
128-bit.

## 6. Combined result and corollary

**Theorem 6.1** [computed, relying on frontier-theory §5.1, on Lemmas 2.1–2.3 and Theorem 3.4, and on
the bounds of §4.3 and §5.2]. ξ₅, ξ₇, ξ(5⁻¹) and ξ(7⁻¹) lie in no family class whose modulus m has
v₁₇(m) ≤ 9. More precisely they lie in:

* no type-ab class at all;
* no type-B class with v₁₇(m) ≤ 13;
* no type-ad class with v₁₇(4a²d) ≤ 18.

Without Lemma 2.3, the statement holds with 8 in place of 9.

**Corollary 6.2.** The class 2521 mod 14280 (n ≡ 1 mod 840, n ≡ 5 mod 17) is not a finite union of
family classes whose moduli all have v₁₇ ≤ 9. More sharply, any covering of it by family classes uses a
type-B class with v₁₇(m) ≥ 14 or a type-ad class with v₁₇(4a²d) ≥ 19. The same holds for 10921 mod 14280
(≡ 1 mod 840, ≡ 7 mod 17), using ξ₇. These are two of the four hard classes mod 14280 listed in
STATUS.md for p = 17 (2521, 5209, 10921, 11089); the other two are ≡ 13² mod 840.

*Proof* [paper]. ξ₅ lies in 2521 mod 14280. A finite union containing that class contains ξ₅, so one of
its members contains ξ₅. Theorem 6.1. ∎

## 7. Cross-checks [computed]

`xi_crosscheck.py` reruns all of these.

`xi_crosscheck.py --long` printed `ALL AGREE` on the final code.

* **Levels 1–3, every non-residue.** `frontier_tree.c` (3b22896) was patched to record the full set of
  level-j centres among all non-residues, per type. `xi_levels scan` gives identical sets per type.
  * 8 non-residues at level 1: ab/B/ad centres 4/4/4.
  * 136 at level 2: 0/0/46.
  * 2312 at level 3: 48/112/218.
* **Level 4.** All 564 centres, 400 random non-centres, and 5 and 7: no mismatch.
* **Level 5.** 18 centres generated directly from the II1, II2 and I1 definitions (`xi_gen_centres.py`,
  with no use of the §5.1 parametrisations) were all found, with the right type. This holds with the
  plain and the fast type-ad loop.
* **Fast loop, 128-bit.** Four type-ad centres with Q = 17¹⁷ were built by `xi_gen_ad_high.py` (level 15,
  α = 2) and all were found with `FAST=1`. Four more at level 10, α = 7, also with Q = 17¹⁷, were found
  too.
* **`frontier_point` at level 5** on 6 random targets that `xi_levels` classifies as 1 covered (by
  type ad) and 5 not: `frontier_point` gives the same answer for all 6. It took 13 minutes;
  `xi_levels` takes 0.1 s.
* **A bug found and fixed during this work.** The first version of the type-B test dropped cofactors
  g > 2⁶³, which can occur from j ≈ 8 on. The fixed test never builds w. The B results above are from
  the fixed version, and the level 1–4 checks were repeated with it.

## 8. What would finish the job, and how likely a counterexample is

* **A proof** must handle types B and ad at every level. By §4.2 and §5.1 this means showing that, on
  infinitely many Pell-type orbits, the linear forms νa + λw (type B) and x + τy (type ad) never equal
  s·17^j with the side conditions. I did not find a congruence obstruction, and did not search
  for one systematically. The level-1 table only shows that the B condition is met at many primes.
  I also found no proof for B or ad at any single level beyond what the searches cover.
* **A counterexample** (a family class containing ξ₅) would need v₁₇(m) ≥ 10. It would be of type B
  with v₁₇(m) ≥ 14, or of type ad with (after Lemmas 2.2 and 2.3) d = 17d₁ and a = 17^(j−1)a₁, j ≥ 10.
* **Cost of going further.** Level 10 for type ad (α = 9 only) is about 17 times level 9. Type B grows
  by about √17 per level.
* **How likely** [heuristic]. Let f_j be the share of non-residues mod 17^j that are level-j centres.
  * Exact values [computed]: f₁ = 6/8, f₂ = 46/136 = 0.34, f₃ = 300/2312 = 0.13, f₄ = 564/39304 = 0.014.
  * Random samples [computed, bounded]: 3 of 1200 at level 5 (f₅ ≈ 0.0025); 0 of 600 at level 6
    (f₆ < 0.005 at 95%).
  * From level 3 on, f_j falls by a factor of about 5 to 9 per level. If ξ₅ behaved like a random
    non-residue, the chance of a hit at some level ≥ 10 would be about Σ_{j≥10} f_j, of order 10⁻⁶.
    This treats ξ₅ as random, which is exactly what a proof cannot assume. It also says nothing about
    special structure. ξ₅ is a rational point, and for rational points type ab is excluded outright.

## 9. How to check

```
git fetch origin delegate/frontier-theory
cd scripts/analysis
gcc -O3 -march=native -o /tmp/xl xi_levels.c -lm
python3 xi_ab_moduli.py                      # §3.4: type-ab moduli for 5 and 7 (seconds)
for j in $(seq 1 13); do /tmp/xl B 17 $j 5 7; done     # §4.3 (j = 12: 80 s, j = 13: 4 min)
for j in $(seq 1 7);  do /tmp/xl ad 17 $j 5 7; done    # §5.2 (j = 7: about 85 s)
FAST=1 /tmp/xl ad 17 8 5 & FAST=1 /tmp/xl ad 17 8 7    # §5.2 level 8, every al (plain loop: 22 min per target)
for al in 0 1 2 3 4 5 6 7 8; do AL=$al FAST=1 /tmp/xl ad 17 9 5; done   # level 9, al <= 8 (12 min; same for 7)
python3 xi_crosscheck.py --long              # §7 (about 10 minutes; needs sympy)
```

Memory use is negligible (a few MB). Every run above is single-threaded; the two targets were run in
parallel on the 2 cores.

Each run prints `hits=0` in its last line when no centre is found. A hit would print a `HIT` line with
the parameters. That line could then be turned into an explicit family class and its polynomial
identity checked exactly. No such line appeared.
