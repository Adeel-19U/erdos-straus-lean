# A "ternary Goldbach" route: solution families with many variables? (Brief 119)

Branch `delegate/es-circle` (from `research-notes`). Data and scripts: `notes/es-circle-data/`. Labels as in RULES.md:
**[Lean]**, **[paper]**, **[computed]**, **[computed, bounded]**, **[heuristic]**; **[lit]** = a published result
recalled here, not re-read or re-derived. Nothing here proves the conjecture or any new case of it.

## 0. Answer

**Kill: every family fails item (0), and every family is at critical dimension anyway.**

1. **Theorem 1 [paper; computed check].** For every odd s ≥ 1 there is **no** Type II datum (a, b, d, e) with
   4abd = s² + e, e | a + b, and **no** Type I datum with 4abd = e·s² + 1, e | a + b, **for any a**, any e, with no
   coprimality assumed. (This is Elsholtz–Tao Prop. 1.6 in our parametric form; the proof in §1 adds a descent for
   gcd(a, e) > 1, so the statement needs no primitivity hypothesis.)
2. **So every family that outputs Type I/II data fails (0).** For a prime p every ES solution is a Type I or Type II
   datum (`ES_prime_iff_witness`, Elsholtz–Tao §2). Any family p = F(v) whose solution is built from a datum
   σ(v) (so F = G∘σ, with G the Type I or II equation) has r_F(s²) = 0 exactly, **whatever s and deg F are**. Its
   local main term at s² is positive: the factors at ℓ ∤ s equal those at the hard primes p ≡ s² (mod ℓᵏ), and at
   ℓ | s there is an explicit nonsingular ℓ-adic point (§2). This covers a = 1 and general a, Type I, Type II and any
   mixture of the two.
3. **The full solution variety does not escape [paper + computed].** Odd squares do have ES solutions (all
   imprimitive, i.e. scaled from divisors; 755 per square on average at n ≈ 10⁵, against 89 per hard prime). But
   primitivity (gcd(n, ·) = 1 in the Type I/II sense) is a local condition at the primes dividing n. So any
   circle-method asymptotic for the full count also gives one for the primitive count. The primitive count is 0 at s²,
   against a positive main term. A circle-method argument cannot tell the two counts apart at a prime, because at a
   prime they are equal.
4. **Dimension (item 1) [paper].** Every known parametrisation sits at critical dimension. #{v : F(v) ≤ X} ≍ X·(log X)ᵏ
   (k = 2 for the a = 1 cubics, k = 3 for the general-a quartic), so the "expected" r(n) is a power of log n, never a
   power of n. This is forced: ES has polylogarithmically many solutions per n on average, and every family maps into
   the data space (dimension 4). Extra variables can only be fibre variables over a datum. They do not change whether
   r_F(n) > 0, and they make the top form degenerate in Birch's sense (s − dim V* ≤ 4, against (d − 1)2^d). Ternary
   Goldbach has r(n) ≍ n²/log³ n; ES is a Waring-type critical problem.
5. **Items (2)–(3).** Item (2) is vacuous: by 1–3 no family passes (0), so the search was not run. Item (3), for the
   natural "best" family (general-a Type II, s = 4, deg 4), measured on 140 hard primes in [10⁵, 1.6·10⁵): counts are
   strongly over-dispersed (var/mean 6.5, min 30, max 154, hard/control mean 0.75) [computed, bounded].

**What extra input any such argument would need:** the Jacobi twist. The count splits as main term plus the sum of
(d/e) over the divisors that the conditions select. For squares this twist equals the whole main term, because every
divisor has (d/e) = 1. For a prime one needs some N_T(e) to have a prime factor q with (q/e) = (q/p) = −1, at main-term
size. That is CORE §7's Linnik-type problem for prime factors of shifted primes, with no known per-prime method.

## 1. Proof of Theorem 1 [paper]

Let s be odd, n = s².

**Type II.** Suppose 4abd = n + e and e | a + b, with a, b, d, e ≥ 1. Then 4 | n + e forces e ≡ 3 (mod 4).

* *Case gcd(a, e) = 1.* Then gcd(b, e) = 1 too, since b ≡ −a (mod e). Let q | ab be prime.
  * If q = 2, then 8 | n + e, so e ≡ 7 (mod 8) and (2/e) = 1.
  * If q is odd, then q | N = (n + e)/4 and q ∤ e. Hence q ∤ s (otherwise q | e), and −e ≡ s² (mod q), so
    (−e/q) = 1. For e ≡ 3 (mod 4), (−e/q) = (q/e) (Jacobi reciprocity, valid for composite e). So (q/e) = 1.

  Therefore (a/e) = (b/e) = 1. But b ≡ −a gives (b/e) = (−1/e)(a/e) = −1. Contradiction.
* *Case ℓ | gcd(a, e), ℓ prime (descent).* Then ℓ | b. So ℓ² | ab | n + e. Also ℓ | e and ℓ | n + e give ℓ | s, so
  ℓ² | n, and then ℓ² | e. Write a = ℓa′, b = ℓb′, e = ℓ²e′, s = ℓs′. This gives 4a′b′d = s′² + e′, and
  ℓ(a′ + b′) = c·ℓ²·e′ (where a + b = ce) gives e′ | a′ + b′. So (a′, b′, d, e′) is a Type II datum for s′², with
  s′ < s odd. Descend to the coprime case (s′ = 1 included).

**Type I.** Suppose 4abd = e·n + 1 and e | a + b. Then e ≡ 3 (mod 4), and gcd(N, e) = 1 for N = (en + 1)/4, so a and
b are prime to e.

* For odd q | N: q ∤ e·s, and e·s² ≡ −1 gives −e ≡ e²s² (mod q). So (−e/q) = 1 and (q/e) = 1.
* For q = 2: 8 | es² + 1 gives e ≡ 7 (mod 8).

The same contradiction follows. ∎

**Checks [computed].**

* Squares s² < 1.6·10⁵ (90 values, s odd, gcd(s, 210) = 1), all a: 0 Type II data (complete, e ≤ (n + 4)/3) and
  0 Type I data (e ≤ 6n; bounded: Type I e is not O(n) in general (4.8n at n = 109) and a priori only e ≤ (n + 1)²/4 + 1).
* The same code finds data at every one of 140 hard primes and 140 controls (`tdata.c`; Type I counts agree with a
  sympy brute force for small n).
* **a = 1 Type I at every square s² < 10⁸** (2,284 values; complete chart, `t1a1_sq.c`): 0. With Brief 114's a = 1
  Type II count, the brief's check "s² < 10⁸" is done for both a = 1 types.
* A side fact: the surface xyz − x − y = s² with z ≡ 3 (mod 4) does have points at every square (33,854 in total). All
  of them have zx − 1 ≡ zy − 1 ≡ 2 (mod 4). These fail the 2-adic condition and are **not** ES witnesses. The surface
  without its 4-adic condition is not an ES family.

## 2. Item (0), family by family

The main term of a family is S(n)·J(n). J depends only on the size of n. For ℓ ∤ s the factor S_ℓ(s²) equals S_ℓ(p)
for every prime p ≡ s² (mod ℓᵏ). By Dirichlet, such hard primes exist in every class s² (mod 840·∏ℓᵏ), and a per-p
theorem must give them a positive main term. At ℓ | s, each family below has a nonsingular ℓ-adic point over s²:

* Type II: G = 4acde − 4a²d − e, ∂G/∂e = 4acd − 1. Take a, d units and c with 4acd − 1 a unit, then solve for e.
  This keeps gcd(a, e) = 1.
* Type I: analogous.

So S(s²) > 0 and the main term at s² is comparable to that at nearby hard primes.

| family (as p = F(v)) | s | deg | main term at s² | r(s²) | (0) |
|---|---|---|---|---|---|
| Mordell / Aigner / G_ℓ identities: p = q·t + r | 1 | 1 | 0 (unit squares are in no class) | 0 | passes, but its main term also vanishes on ∞ many hard primes (`no_poly_of_unit_square`, `infinite_primes_not_covered`) [Lean] |
| Type II, a = 1: p = 4kem − 4k − e | 3 | 3 | ≈ 39 at 10⁸ (Brief 114) | 0 (< 10⁸) | fails |
| Type I, a = 1: p = mje − m − j, je ≡ 1 (4) | 3 | 3 | > 0 | 0 (< 10⁸) | fails |
| Type II, all a (E–T): p = 4acde − 4a²d − e | 4 | 4 | > 0 | 0 (Thm 1) | fails |
| Type I, all a (E–T): e·p + 1 = 4abd, e \| a + b (as p = 4acd − f, ef = 4a²d + 1) | 4 eff. | 4 | > 0 | 0 (Thm 1) | fails |
| any mixture, any F = G∘σ with σ polynomial into data | any | any | > 0 | 0 | fails |
| full variety 4xyz = n(xy + yz + zx) | 3 | — | > 0 | > 0 (imprimitive only) | fails via the primitive sub-count (§0.3) |

Brief 110's Theorem A (families over a quadratic Q collapse unless Q splits) is not needed: none of these F factors
through a quadratic, and the square test kills them first.

## 3. Item (1): dimension count [paper; lit for the thresholds]

| family | s | d | top form | s − dim V* | #{v: F ≤ X} |
|---|---|---|---|---|---|
| linear identities | 1 | 1 | q·t | — | X |
| a = 1 cubics (xyz − x − y) | 3 | 3 | xyz | 2 | ≍ X log² X |
| general-a Type II quartic | 4 | 4 | 4acde | 2 | ≍ X log³ X |
| full variety (rational in x, y, z) | 3 | — | — | — | ≍ X·polylog |

* **Thresholds [lit]:** Birch needs s − dim V* > (d − 1)2^d (16 for d = 3, 48 for d = 4). Nonsingular cubic forms:
  Heath-Brown, s ≥ 14; Hooley, s ≥ 9 for nonsingular forms (with conditions). The Kloosterman refinement / delta
  method reaches quadratic forms in 4 variables.
* **No candidate is near these.** All are at the critical point: the number of v with F(v) ≤ X is X times logs,
  the analogue of s = d in Waring's problem.
* **Why no richer family can exist [paper].** For a prime every solution is one datum. The data with n ≤ X number
  ≍ X·polylog X (Elsholtz–Tao's averages: Σ_{p≤N} f(p) ≍ N log² N). So a family whose solution map is finite-to-one
  has #{v : F(v) ≤ X} ≪ X·polylog X, i.e. effective dimension = degree. A family with more variables has
  positive-dimensional fibres over the 4-dimensional data space. Fibre variables only weight existing data: r_F(n) > 0
  iff some datum of n lies in the image. They also make the top form degenerate: ∇F_top vanishes where σ_top's image
  is singular for G_top, so s − dim V* ≤ 4 [sketch, not checked in general].

## 4. Item (3): fluctuations for the best family [computed, bounded]

140 hard primes and 140 random controls (≡ 1 (24), outside Mordell's classes, seed 119) in [10⁵, 1.6·10⁵):

| count | hard mean | var/mean | min–max | ctrl mean | var/mean |
|---|---|---|---|---|---|
| Type II data, all a | 76.8 | 6.5 | 30–154 | 102.6 | 5.9 |
| Type I data, all a (e ≤ 6n) | 143.2 | 13.2 | 60–298 | 221.1 | 12.2 |
| Type II, a = 1 | 12.2 | 1.8 | 3–29 | 16.1 | 1.3 |
| all solutions x ≤ y ≤ z | 88.8 | 5.3 | 45–150 | 129.9 | 4.9 |

* The counts are far from Poisson around a smooth term, and hard primes sit 25–35% below controls.
* Squares in the same range: all-solution count 755 on average, every solution imprimitive. Their primitive count
  (Type I/II) is 0.

## 5. Not done

* No search over non-polynomial constructions (Brief 120 covers continued fractions and units).
* The degeneracy claim (s − dim V* ≤ 4 for every F = G∘σ) is a sketch.
* The fluctuation table is one narrow range, so it says nothing about the trend with n.
* Literature items are recalled, not re-read: Elsholtz–Tao 2013 (Prop. 1.6, §2), Birch 1962, Heath-Brown 1983,
  Hooley.

## 6. Reproduce

    cd notes/es-circle-data
    python3 gen.py                                  # sq.in (90), hard.in (140), ctrl.in (140), n in [1e5, 1.6e5)
    gcc -O3 -march=native -o tdata tdata.c && for f in sq hard ctrl; do ./tdata < $f.in > $f.out; done   # ~1 min each
    gcc -O3 -march=native -o fall fall.c && for f in sq hard ctrl; do ./fall < $f.in > $f.fall; done     # seconds
    gcc -O3 -march=native -o t1a1_sq t1a1_sq.c -lm && ./t1a1_sq < sq1e8.in > sq1e8.t1                     # < 1 s
    python3 typeI_ebound.py                         # Type I e-range for small n (needs sympy)

Columns: `*.out` = n, Type II all a, Type II a = 1, Type I all a (e ≤ 6n), Type I a = 1. `*.fall` = n, all solutions,
primitive Type I, primitive Type II, other. `sq1e8.t1` = n, a = 1 Type I points, 2·2-split points, other.
