# A "ternary Goldbach" route: witness families with many variables and the circle method (Brief 119)

> **Second independent run of Brief 119** (commit 75067b1 on `delegate/es-circle`), kept beside `es-circle.md` (first run, merged from a bundle). Same verdict; adds the reducible-top-form dichotomy (§3) and data at 10⁹ (§5).

Branch `delegate/es-circle` (from `research-notes`). Labels as in RULES.md: **[Lean]**, **[paper]**, **[computed]**,
**[computed, bounded]**, **[heuristic]**; **[literature]** = a published statement recalled, not re-derived here.
Nothing here proves the conjecture or any new case of it. Data and scripts: `notes/es-circle-2-data/`.
Companion: Brief 114 (`notes/es-cubic.md` on `delegate/es-cubic`, not yet merged), which did the a = 1 Type II
cubic with per-modulus tools. This note reuses its counter and its square argument.

## 0. Answer in short: kill criterion met, three independent reasons

1. **Squares [paper; computed check].** No perfect square n = s² has a Type II or a Type I witness.
   * For Type II there is a five-line proof (§2); for Type I it is Elsholtz–Tao Prop. 1.6 [literature].
   * Computed, exhaustive: every 2 ≤ s ≤ 150, all e for Type II, e ≤ 2000 for Type I: 0 witnesses.
   * So for **every** witness family F, r_F(s²) = 0, while squares coprime to 210 lie in Mordell's classes and
     the local main term at s² is positive (≈ 39 at 10⁸ for the basic family, Brief 114).
   * Any method whose per-n output is "product of local densities × singular integral + smaller error" therefore
     proves a false statement. This is the circle method's main term in every version (Birch, Heath-Brown, Hooley,
     Kloosterman/δ-method).
   * In ternary Goldbach, primality sits in the variables and the target is arbitrary (squares included). Here the
     target is the prime, and the statement fails for squares. The analogy runs the wrong way round.
2. **Hyperbolic top form [paper, Type II; computed, Type I].** Every Type II polynomial witness family is one of two
   kinds (§3, degree count):
   * a fixed-modulus family (F affine in one free direction: values in one class mod a fixed M, Lean square wall);
   * or F's top-degree form is the product 4·a_top·b_top·c_top with at least two non-constant factors.
   A reducible form has Schmidt h-invariant 1 and Birch singular locus of codimension ≤ 2, so s − dim V* ≤ 2 for
   every s. Birch needs > (d − 1)·2^d, so no number of extra variables helps. For d = 2 the rank is ≤ 2, below the
   Kloosterman / δ-method range (rank ≥ 4). For d = 3 the cubic results need a nonsingular form. The search (§4)
   found no Type I family outside the same dichotomy.
3. **Brief 110's Theorem A** kills families over a quadratic Q(w) unless Q₂ splits. Witness families live exactly
   in that escape clause (split / reducible = item 2), so Theorem A kills none of them directly. It is the d = 2
   case of the same dichotomy.
4. **Data at 10⁹ [computed].** The a = 1 Type II count f(p) is over-dispersed (var/mean ≈ 2.6), and the large
   witnesses have 6× too many zeros at θ = 0.3 (§5). Squares give 0 every time. The empirical precondition for a
   per-p asymptotic fails.
   Bounded by-product: every one of the 150,948 hard primes in [9·10⁸, 10⁹) has at least 11 a = 1 Type II solutions.

## 1. Dimension catalogue [paper; literature where marked]

Write each parametrisation as n = F(v), v in a positive orthant (possibly a congruence sublattice).
* s = number of free variables, d = deg F, "top" = the degree-d form.
* Birch = s − dim V*, where V* is the singular locus of top; Birch's theorem needs Birch > (d − 1)·2^d.

| family | F | s | d | top | Birch | note |
|---|---|---|---|---|---|---|
| Mordell / Aigner / Salez residue identities [Lean] | q·t + r, q fixed | 1 | 1 | q·t | – | a fixed class mod q; `no_poly_of_unit_square` |
| Type II, a = 1 (`condII_one_iff`) | 4kem − 4k − e | 3 | 3 | 4kem | 2 | V* = coordinate axes; s = d (critical) |
| Type I, a = 1 (`condI_one_iff'`) | mje − m − j, 4 ∣ je − 1 | 3 | 3 | mje | 2 | same |
| Type II, general a | 4bcef − 4b²c − e (a = ef − b) | 4 | 4 | 4bcef | 2 | Elsholtz–Tao's (a, b, c, e) form, with f = (a + b)/e; s = d |
| Type I, general a | (4abc − 1)/e | – | – | – | – | not polynomial in free variables: c ≡ −(4a²)⁻¹ (mod e) |
| Type I, a = b₀ fixed | f(ej − 1)/b₀ − j on ej ≡ 1 (4b₀²) | 3 | 3 | efj/b₀ | 2 | |
| substitute products (k → k₁k₂, …) | – | s + 1 | d + 1 | monomial | 2 | s − d unchanged |
| substitute sums (k → k₁ + k₂, …) | – | up to 8 | up to 4 | product of linear forms | 2 | weighted count of the same witnesses |

* **Critical dimension.** Every family is at s = d, or reaches s > d only through sum substitutions.
  A sum substitution counts each old witness with a polynomial weight (a = x₁ + x₂ has a − 1 representations).
  It adds no new solutions and leaves r(s²) = 0.
* **Why no minor-arc saving [paper, standard].** For a product form the exponential sum does not decay:
  Σ_{x,y ≤ P} e(αxy) = Σ_x min(P, ‖αx‖⁻¹) + O(P) ≫ P·log P for **every** α. This is the divisor problem, not Waring.
  With top form xyz the expected count is ≍ (log n)², not a power of n (Brief 114: H ≈ (c/8)·log²(n/4)). So the
  circle method has no main term of power size to separate from the error.

**Literature [recalled].**
* Birch (1962): s − dim V* > (d − 1)2^d.
* Schmidt (1985): h-invariant large.
* Heath-Brown (1983), Hooley (1988, 1994): nonsingular cubic forms in 10 / 9 variables (zeros); none applies to a
  singular form.
* Kloosterman (1926), Heath-Brown δ-method (1996): quadratic forms of rank ≥ 4 represent each large n
  (rank 3 with exceptions).
* Elsholtz–Tao (2013): Prop. 1.6 (squares) and the remark that circle-method / covering arguments cannot separate p
  from p².

## 2. The square theorem for Type II [paper]

Let n = s², and suppose n + e = 4abc and a + b = e·f, with a, b, c, e, f ≥ 1.
1. 4abcf − a − b = f(n + e) − ef = f·n.
2. Hence (4acf − 1)(4bcf − 1) = 4cf(4abcf − a − b) + 1 = **4c·f²·s² + 1**.
3. Put M = 4acf − 1 ≥ 3, so M ≡ 3 (mod 4). From step 2, c·(2fs)² ≡ −1 (mod M), and gcd(2fs, M) = 1. So −c is a
   square mod every prime factor of M, and the Jacobi symbol (−c/M) = +1.
4. But (−1/M) = −1, and (c/M) = +1:
   * if c is even, M ≡ −1 (mod 8), so (2/M) = 1;
   * for the odd part c′, reciprocity with M ≡ −1 (mod c′) gives (c′/M) = (−1/c′)·(−1)^{(c′−1)/2} = 1.
   So (−c/M) = −1, a contradiction. ∎

No coprimality assumption is needed: the argument works for every square, every e and every a.
* Type I (en + 1 = 4abc, e | a + b): Elsholtz–Tao Prop. 1.6 [literature]. Not re-proved here; checked
  [computed, bounded] for s ≤ 150, e ≤ 2000 (`sqcheck.c`).
* The search (§4) evaluated 2.48 million witness values from 798 families: none was a perfect square [computed].

**Consequence for the circle method [paper, given the cited theorems].** Suppose, for a witness family F, an asymptotic
r_F(n) = 𝔖_F(n)·J_F(n) + o(main) held for all large n, where 𝔖_F = ∏_ℓ σ_ℓ(n) (as Birch, Schmidt, Heath-Brown, Hooley
and the δ-method all give). Then 𝔖_F(s²)·J_F(s²) = o(main) for all large s. For the basic Type II family the heuristic
local main term at squares is ≈ 39 at 10⁸ [computed, Brief 114], so no such asymptotic holds for it.

For a general family, the main term would have to vanish at squares through some local factor σ_ℓ(s²) = 0:
* at ℓ ∤ s, local constancy of σ_ℓ at ℓ-adic units would make σ_ℓ vanish at nearby hard primes, and the family
  misses infinitely many of them (Dirichlet);
* at ℓ | s it needs a local obstruction at n ≡ 0 (mod ℓ²), which fails whenever F = 0 has smooth 𝔽_ℓ-points
  (Hensel, Lang–Weil).
This last step is a sketch [heuristic in general; checked for the basic family].

## 3. The dichotomy for Type II families [paper, degree count]

Let a, b, c, e, f ∈ ℚ[v] be integer-valued, a + b = e·f, F = 4abc − e. Put A, B, C, E = degrees.
* From a + b = ef: E ≤ max(A, B).
* **Case deg(abc) ≤ E.** Then A + B + C ≤ max(A, B), so min(A, B) = 0, C = 0, E = max(A, B) and f is constant.
  Say b and c are constant (or a and c; the two are symmetric). Then F = (4bcf − 1)·e − 4b²c.
  * Every value lies in the one class −4b²c mod M = 4bcf − 1.
  * The Jacobi argument of §2 shows this class contains no square mod M.
  * So F misses every prime ≡ square (mod M); infinitely many of these are hard (Lean square wall, Dirichlet).
* **Case deg(abc) > E.** Then top(F) = 4·a_top·b_top·c_top.
  * If two of a, b, c are non-constant, top(F) is reducible.
  * If only one is non-constant, say a with b, c constant, there are three sub-cases:
    * e and f both non-constant: a_top = e_top·f_top is reducible;
    * f constant: F = (4bcf − 1)e − 4b²c, fixed modulus as above;
    * e constant: F = 4bce·f − 4b²c − e, fixed modulus 4bce.
  * The cases with b or c as the only non-constant one are the same.
* **Conclusion.** Either the family has a fixed modulus, or top(F) = G·H with G, H non-constant. Then
  {G = H = 0} ⊆ V*, which has codimension ≤ 2. So s − dim V* ≤ 2 and the h-invariant is 1.

Type I: e·F = 4abc − 1, so top(F) = 4a_top·b_top·c_top/e_top. A full case analysis was not written. The search found
every non-affine Type I family with a reducible top form, and items 1 and 3 of §0 do not depend on it.

## 4. Machine search [computed] (`search.py`, ~1 min)

**Templates.**
* Type II: b, c, e, f ∈ {1, 2, x, xy, x + y}, with fresh variables in each block, a = ef − b, F = 4abc − e.
  600 families with non-constant F.
* Type I (i): b₀ ∈ {1, 2, 3}; e, j, f ∈ {x, xy, x + y}; c = (ej − 1)/(4b₀²) on the sublattice. 81 families.
* Type I (ii): e = 4b²c + 1, F = 4bcf − 1, with b, c, f ∈ {1, 2, x, xy, x + y}. 117 families.
  Here e ≡ 1 (mod 4), so every value is ≡ 3 (mod 4): these never reach a hard prime and are kept only as a
  check of the dichotomy.

That makes 798 families. For each the script records s, d, top(F) factored over ℚ, and the Mordell classes
mod 840 hit by about 3,000 sampled positive witnesses. Each sample is checked to be a genuine witness and to be a
non-square.

**Results.**
* 0 invalid witnesses, 0 square values among 2,476,701 samples.
* 66 families are affine (d = 1). All hit 0 Mordell classes, as the fixed-modulus argument predicts.
* All 732 non-affine families have a reducible top form (≥ 2 non-constant factors). None has an irreducible top.
* Degrees among them: d = 2: 153, 3: 200, 4: 202, 5: 120, 6: 48, 7: 8, 8: 1.
* The largest s − d is 4, e.g. b = c = e = f = x + y (s = 8, d = 4, top 4∏(xᵢ + yᵢ), all 6 classes hit). Every
  family with s − d > 0 gets it from sum blocks only (weighted counts of the same witnesses, §1).
* Mordell classes hit by the non-affine families (of 6): 6 classes 243, 5: 94, 4: 47, 3: 24, 2: 12, 1: 8,
  0: 304. Of the 304, 277 have a constant block that fixes F modulo 8, 3, 5 or 7; the other 27 are Type I (ii)
  (always ≡ 3 mod 4). A few families had no positive sample in the box used (v ≤ 60).
* Ranking by (s − critical, classes): the "best" families are the sum-weighted versions of the general Type II
  family. Their representation count is a weighted count of the ordinary witnesses, so §5 covers them.

## 5. Representation counts near 10⁹ [computed]

* **What was counted.** f(p) = #{(k, e, m) : p = 4kem − 4k − e}: all a = 1 Type II solutions, counted exhaustively
  by Brief 114's two charts with a windowed sieve (`win.c`; checked equal to Brief 114's `full.c` on 400 n < 2·10⁶).
* **Sets.** Every hard prime in [9·10⁸, 10⁹) (150,948); 40,000 random control primes ≡ 1 (24) outside Mordell's
  classes (seed 119); every square s² there with gcd(s, 210) = 1 (371).
* **Main term.** H(10⁹) ≈ 52.8, extrapolated from Brief 114's exact H(10⁶..10⁸) [heuristic].

| set | N | mean f | var/mean | min f | #f = 0 | θ = 0.25: mean (#0, Poisson #0) | θ = 0.3: mean (#0, Poisson #0) |
|---|---|---|---|---|---|---|---|
| hard | 150,948 | 48.6 | 2.62 | 11 | 0 | 12.6 (5, 0.5) | 7.5 (492, 80) |
| ctrl | 40,000 | 56.6 | 2.85 | 16 | 0 | 13.4 (0, 0.1) | 8.2 (75, 12) |
| sq | 371 | 0 | – | 0 | 371 | 0 (371) | 0 (371) |

* **Means.** Hard / H ≈ 0.92, control / H ≈ 1.07, hard / control 0.86 (0.94 for θ = 0.25). The same pattern as at
  10⁸ (Brief 114: 0.91 / 1.09).
* **Dispersion.** Var/mean ≈ 2.6–2.9, not 1. Large-witness zeros exceed Poisson by 6–10× at θ = 0.25–0.3.
* **Bounded by-product.** Every hard prime in [9·10⁸, 10⁹) has f ≥ 11. The minimum is attained at 906166801,
  910014121 and 950806609.
* **Verdict on (3).** The count tracks a smooth main term in mean only. Its spread is that of a divisor function, and
  on squares in the same classes it is identically 0. So the empirical precondition for a per-p asymptotic fails.

## 6. What would be needed

A per-p argument must see the primality of the target p at main-term size. Concretely, it needs the Jacobi twist
(q/e) = (q/p) on the prime factors of (p + e)/4, which vanishes identically for squares (§2). That is the
least-non-residue input for prime factors of shifted primes (CORE §4, §7; Brief 114 §2.2). Adding variables cannot
supply it: every witness family is hyperbolic or fixed-modulus (§3), and squares kill any local main term (§2).

## 7. Not done

* Type I dichotomy: no full proof (search only); Type I square theorem cited, not re-proved.
* No formalisation. The Type II square proof (§2) looks easy to formalise (Jacobi symbols are in Mathlib); the repo
  has the congruence square wall only.
* Literature for §1 recalled, not re-read; Elsholtz–Tao not re-checked.
* H(10⁹) extrapolated, not computed (the exact code needs ~6 GB at 10⁹).

## 8. Reproduce (in `notes/es-circle-2-data/`)

    python3 -I search.py                    # §4, ~1 min; writes search-out.json
    gcc -O3 -o sqcheck sqcheck.c && ./sqcheck 150 2000      # §2, ~4 min; expect 0 and 0
    python3 -I gen9.py                      # inputs for §5
    gcc -O3 -march=native -o win win.c -lm
    split -n l/2 -d hard9all.in hp; ./win < hp00 > hp00.out & ./win < hp01 > hp01.out; wait
    ./win < ctrl9.in > ctrl9.out; ./win < sq9.in > sq9.out
    python3 -I analyse9.py                  # §5 table (summary9.txt)

Run time for §5 is about 8 minutes on 2 cores. `counts9.tsv.gz` holds every n's counts.
