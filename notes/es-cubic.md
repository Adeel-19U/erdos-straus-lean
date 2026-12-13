# One cubic equation per prime, and per-modulus tools (Brief 114)

Branch `delegate/es-cubic` (from `research-notes`). Labels as in RULES.md: **[Lean]**, **[paper]**, **[computed]**,
**[computed, bounded]**, **[heuristic]**; **[literature]** = a published statement recalled or read here, not re-derived.
Nothing here proves the conjecture or any new case of it. Data and scripts: `notes/es-cubic-data/`.

## 0. Answer in short

* **The cubic.** C(II, e, 1) for n holds iff n = 4k·e·m − 4k − e with k, m ≥ 1; C(I, e, 1) iff n = m·j·e − m − j with
  4 | je − 1. Both are the one surface **n = xyz − x − y**, i.e. pairs (x, y) with **x | n + y and y | n + x**
  (z = (n + x + y)/(xy)); Type II is x = 4k, y = e, z = m, Type I is x = m, y = j, z = e with 4 | yz − 1
  [paper; Lean for the factorisation forms `condII_one_iff`, `condI_one_iff'`; brute-force check, 0 mismatches].
* **Kill criterion met [paper].** Every way of writing the fixed-n count as a sum of divisor counts ties the modulus to
  the integer (§2.2). The only fixed modulus in the problem is n itself (chart n·m + 1), and there the residue class
  mod 4m moves with the integer, so after a character expansion every non-principal term is a single integer. Per-modulus
  results (Selberg–Hooley level 2/3) evaluate only the principal term, and only for m ≥ n^{1/2+ε}, which is the
  small-(k, e) regime where hard primes are made hard.
* **A rigorous obstruction to the whole approach [paper + computed].** For every odd square n = s² the count is 0 (both
  kinds, every e, every a), although its local main term is ≍ (log n)². Odd squares coprime to 210 lie in Mordell's six
  classes. So any argument of the form "main term from local densities + error from per-modulus divisor estimates",
  which cannot tell p from s², proves a false statement. The error term must contain a piece as large as the main term
  that only the primality of p removes. That piece is the quadratic-reciprocity obstruction of CORE §2/§7, so the route
  ends in the least-non-residue problem of CORE §4.
* **Data [computed, n < 10⁸].** For each of the 179,468 hard primes < 10⁸, an equal random control of primes ≡ 1 (24)
  outside Mordell's classes, and 2,284 odd squares s² < 10⁸ with gcd(s, 210) = 1, all Type II a = 1 solutions were
  counted:
  * Hard primes have 0.90–0.91 × the main term, controls 1.09 × (n ∈ [10⁷, 10⁸)). Squares: 0 every time.
  * The depletion of hard primes sits where two of the three variables are small, which is a congruence on p to a small
    modulus. Large witnesses (min(k, e) ≥ p^θ) are at the main term (ratio 0.96–1.18), plentiful (≈ 9.4 per prime at
    θ = ¼) and over-dispersed (variance/mean ≈ 1.8).
  * Plentiful on average does not mean "for every p": 47 of the 86,011 hard p ∈ [5·10⁷, 10⁸) have no solution with
    min(k, e) ≥ p^{1/4} (Poisson would predict 7.5), and 4 have none at θ = 0.2.

## 1. The derivation [paper; computed check]

Write N = (n + e)/4 and C(II, e, 1): 4 | n + e and N has a divisor d ≡ −1 (mod e). Put d = em − 1 (m ≥ 1) and N = k·d
(k ≥ 1). Then n + e = 4k(em − 1), i.e.

  **n = 4kem − 4k − e**, equivalently 4kem = n + 4k + e, equivalently mn + 1 = (4km − 1)(em − 1)

(expand: (4km − 1)(em − 1) = 4kem² − 4km − em + 1 = m(n + 4k + e) − 4km − em + 1 = mn + 1). Conversely any positive
solution gives d = em − 1 | N.

* **Mod-4 bookkeeping.** e ≡ −n (mod 4) is forced by 4 | n + e. For n ≡ 1 (mod 4) this gives e ≡ 3 (mod 4).
  No further congruence is hidden: 4k | n + e is part of the equation.
* **The pair form.** 4kem = n + 4k + e gives e | n + 4k and 4k | n + e. Conversely these two give 4ke | n + 4k + e
  whenever gcd(4k, e) = 1. That always holds for prime n, since a common factor divides n and e, 4k < n. For composite n
  the third divisibility has to be checked separately; the counting code does.
* **Type I analogue.** C(I, e, 1): 4 | en + 1, and N = (en + 1)/4 has a divisor d = em − 1, N = d·c. Then
  en + 1 = 4c(em − 1), so e | 4c + 1. Put 4c + 1 = ej; then en + 1 = (em − 1)(ej − 1), which is n = mje − m − j with
  4 | je − 1 (Lean: `condI_one_iff`, `condI_one_iff'`). For n ≡ 1 (mod 4) this forces j ≡ e ≡ 3 (mod 4).
* **Check [computed]** (`derive_check.py`): for all n ≡ 1 (mod 4) in [5, 1500), the set of e with the Lean condition
  CondII e 1 n (resp. CondI e 1 n), computed from divisors, equals the set of e from the cubic. 374 values of n,
  0 mismatches. A C counter (`full.c`) was checked against a brute-force reference on 551 values of n (including
  squares): 0 mismatches.

So the a = 1 part of ES for p is: **the surface xyz − x − y = p has a positive integer point with 4 | x, or with
4 | yz − 1.** (Points with x ≡ 2 (mod 4), z ≡ 1 (mod 4) also exist. They are not a = 1 conditions and are not used here.)

## 2. Literature, and per-modulus tools

### 2.1 What is known for this surface [literature]

* **Elsholtz–Tao (J. Aust. Math. Soc. 94 (2013), arXiv 1107.1010)** parametrise Type I/II solutions for primes:
  Type II by 4abd = p + e with ce = a + b, which is our pair form with general a.
  * They prove N log² N ≪ Σ_{p ≤ N} f_II(p) ≪ N log² N, and the same lower bound for f_I with an extra log log N in the
    upper bound. So an average prime has ≍ log³ p solutions over all a; the a = 1 Type II part counted here is ≍ log² p.
  * The lower bounds count primes in the progressions p ≡ −4k (mod 4km − 1) given by fixing two variables, using
    Bombieri–Vinogradov for moduli up to N^{0.3}. The upper bounds use Brun–Titchmarsh and divisor-moment bounds.
  * Per prime there is only an upper bound, f(p) ≪ p^{3/5 + O(1/log log p)}. Elsholtz–Planitzer 2018 (arXiv 1805.02945)
    extend it to m/n.
  * For almost all p, f(p) ≫ (log p)^{0.549}.
  * Their Prop. 1.6: for perfect squares f_I = f_II = 0, so no method blind to p versus p² (circle method, finite
    coverings) can prove ES. Their Remark 1.2 gives a Poisson heuristic for "all but finitely many p", explicitly not
    rigorous.
* **Divisors of one integer in one residue class.** Fixing one variable turns the count into such a question (§2.2).
  * Lenstra (1984) and Coppersmith–Howgrave-Graham–Nagaraj (2008) give only upper bounds: at most O(1), resp. polynomially
    many, divisors of N ≡ r (mod s) when s ≥ N^{1/3}, resp. N^{1/4}.
  * I know of no existence result for a single integer. None can exist in general: N may be prime.
* **As a surface.** For fixed x the surface is the hyperbola y(xz − 1) = p + x. So it is a conic bundle, and its integer
  points are exactly divisors of p + x in the class −1 mod x. The general theory of integral points on affine cubic
  surfaces gives nothing per p here. Heath-Brown's work is on rational points on projective cubics. There is no group
  action of Markoff type: the descent of Brief 112 found none.

### 2.2 Per-modulus results, and where a fixed p breaks them [literature; paper]

**The tool [literature].** For (a, q) = 1, Selberg (unpublished) and Hooley proved, via Weil's bound for Kloosterman
sums,

  Δ(X; q, a) := Σ_{n ≤ X, n ≡ a (q)} τ(n) − (main term) ≪ X^{o(1)}(q^{1/2} + X^{1/3}),

which is non-trivial for each individual q < X^{2/3−ε}. Related results:

* Irving: past 2/3 for smooth q. Khan; Liu–Shparlinski–Zhang: prime-power q.
* τ₃: Heath-Brown 1979; Friedlander–Iwaniec 1985 (1/2 + 1/230); Fouvry–Kowalski–Michel (1/2 + 1/46, prime q).
* Deshouillers–Iwaniec (sums of Kloosterman sums) pass 1/2 only on average over q, through Bombieri–Friedlander–Iwaniec
  dispersion.

Every one of these needs, for one fixed q, an average of n over ≥ q^{3/2} terms of a single progression.

**The fixed-p count, in every chart [paper].** For prime p,

  f(p) := #{(k, e, m) : p = 4kem − 4k − e}
       = Σ_k #{δ | p + 4k : δ ≡ −1 (mod 4k)}          (fix k; δ = 4km − 1, cofactor e)
       = Σ_{e ≡ 3 (4)} #{d | (p + e)/4 : d ≡ −1 (mod e)}   (fix e)
       = Σ_m #{δ | mp + 1 : δ ≡ −1 (mod 4m)}           (fix m; δ = 4km − 1, cofactor em − 1).

Each summand is "divisors of one integer N(t) in one class mod q(t)". Here (N, q) = (p + 4k, 4k), ((p + e)/4, e) or
(mp + 1, 4m), so q = N − p, q = 4N − p, or q = 4(N − 1)/p.

* **(a) Fix the modulus.** This fixes the integer, so there is nothing to average over.
* **(b) Use the only modulus that is genuinely fixed, p.** The integers n = mp + 1 run over the progression 1 (mod p),
  but the weight 1[δ ≡ −1 (mod 4m)] depends on n through m = (n − 1)/p. Expanding in characters,

    f(p) = Σ_m φ(4m)⁻¹ Σ_{χ mod 4m} χ(−1)·(1 ∗ χ)(mp + 1).

  * The principal characters give Σ_m τ_odd(mp + 1)/φ(4m), a sum of τ over one progression mod p, which Selberg–Hooley
    evaluates once m ≥ p^{1/2+ε}.
  * Every non-principal term is a single value (1 ∗ χ)(mp + 1), with a character whose modulus changes with m.
    No fixed-modulus average is left to which Weil or Deshouillers–Iwaniec could apply.
  * The principal-term range m ≥ p^{1/2} is exactly ke ≤ p^{1/2}/4 (since m ≈ p/(4ke)). That is the regime of
    congruences of p modulo 4ke, the Mordell/covering regime, where hard primes are defined to fail (§3).
* **(c) Swap to the moduli.** Fixing (k, m) turns the solution into the congruence p ≡ −4k (mod 4km − 1). This is how
  Elsholtz–Tao average over p. For one p it becomes "p avoids every class −4k mod 4km − 1, km ≤ X", a sieve problem whose
  lower bound needs p to vary.
* **(d) Large witnesses.** Allowing k, e up to p^θ does not change (a)–(c); it only moves which variable is small.

**The square test makes this a proof that the route cannot work as stated [paper].** Let n = s², s odd, e ≡ 3 (mod 4).

1. **Every odd prime factor q ∤ e of N = (s² + e)/4 is a residue mod e.** From −e ≡ s² (mod q) we get (−e/q) = 1. For
   e ≡ 3 (mod 4), (−e/q) = (q/e) (Jacobi), so (q/e) = 1.
2. **The prime 2.** If 2 | N then e ≡ 7 (mod 8), so (2/e) = 1.
3. **No divisor can be ≡ −1.** Every divisor d of N coprime to e has (d/e) = 1, while (−1/e) = −1. So no d ≡ −1, and no
   pair a·d | N with a ≡ −d, for any a.
4. **Type I.** The same holds with N = (es² + 1)/4, since (es)² ≡ −e (mod q).

Hence f(s²) = 0 for every such s and every a. This is Elsholtz–Tao Prop. 1.6 in our notation, and the repo's "square
wall".

Odd squares coprime to 210 lie in Mordell's six classes, which are exactly the squares among the units mod 840, and
their local main term is ≍ (log n)² (§3: about 39 at n ≈ 10⁸). Every per-modulus divisor estimate above is uniform in
the modulus and residue, so it holds verbatim with p replaced by s². Hence:

> Any lower bound f(n) ≥ (main term) − |error| in which the error is controlled only by per-modulus divisor estimates
> (or anything else that holds equally for squares) is false for n = s². A proof for p must use that p is prime beyond
> its residue classes, at a place of size comparable to the main term.

The quantity that vanishes for squares is the Jacobi-symbol twist (·/e) on the divisors of N(e). For p it is controlled
by whether some prime factor of p + e (or ep + 1) has (q/e) = (q/p) = −1 (Briefs 82/83). That is a least-non-residue
statement for prime factors of a shifted prime, the problem CORE §4 already names as out of reach. Kill criterion met:
**every per-modulus statement needs an average over the integer (or over the modulus), which one p cannot supply, and the
square test shows that no reorganisation of the averages can replace the primality input.**

## 3. Computation [computed, n < 10⁸]

**Setup** (`full.c`; summary `summary.txt`; per-prime totals `per-prime-counts.tsv.gz`).

* Sets:
  * hard: all 179,468 primes < 10⁸ in Mordell's classes;
  * ctrl: 179,468 random primes ≡ 1 (mod 24) outside Mordell's classes, seed 114;
  * sq: the 2,284 squares s² < 10⁸ with s odd and gcd(s, 210) = 1.
* **Method.** All solutions (k, e, m) of n = 4kem − 4k − e are found from two charts: for k ≤ e, divisors of n + 4k;
  for e < k, divisors of n + e. Both use a smallest-prime-factor table and are exhaustive.
* **Main term H [heuristic].** H(n) = Σ_{4ke ≤ n + 4k + e} w(k, e), where w is the CRT local density of
  {n ≡ −e (4k), n ≡ −4k (e)} among primes n ≡ 1 (24) (`mainterm.c`).
  * Its mean is 4ke·w → c = c₂·c₃·∏_{ℓ≥5}(1 + ℓ⁻²) = 1·(10/9)·1.0943 = 1.216, so H ≈ (c/8)·log²(n/4) + lower order.
  * Exact values: H(10⁶) = 21.0, H(10⁷) = 30.0, H(10⁸) = 40.6.

**Totals (f = number of solutions):**

| set | n range | N | mean f | mean H | f/H | min f | #f = 0 | var/mean |
|---|---|---|---|---|---|---|---|---|
| hard | [10⁶, 10⁷) | 18,143 | 23.8 | 26.9 | 0.883 | 2 | 0 | 2.5 |
| hard | [5·10⁷, 10⁸) | 86,011 | 35.5 | 39.1 | 0.907 | 5 | 0 | 2.5 |
| ctrl | [5·10⁷, 10⁸) | 85,791 | 42.6 | 39.1 | 1.088 | 8 | 0 | 2.5 |
| sq | [121, 10⁸) | 2,284 | 0 | up to 39 | 0 | 0 | all | – |

* **Hard primes with no a = 1 Type II solution at all.** Only 2521 and 66529 (both < 10⁵; they are solved by Type I or
  by a > 1). Every hard prime in [10⁵, 10⁸) has at least one, and the minimum grows (1, 2, 4, 5 by decade) [computed].
* **Where the depletion is.** By dyadic e-box, hard/H is 0.71, 0.56, 0.77 for e < 16. It is 0.94–0.97 for
  16 ≤ e ≤ 2¹⁹, and falls to 0.12 at e ≈ 2²³, where m is small. By k-box it is 0.62 at k ∈ [2, 4) and 0.06 at
  k ≈ 2²¹ (m small again).
  * So hard primes lose solutions exactly where two of (k, e, m) are small, i.e. where the solution is a congruence on
    p modulo a small number (4ke, 4km − 1 or em − 1).
  * In the bulk, with all three variables large, hard and control primes are within 6–9% of each other and of H.
* **Large witnesses (min(k, e) ≥ n^θ, n ∈ [5·10⁷, 10⁸)):**

| θ | hard mean | H_θ | hard #zero | Poisson #zero | ctrl mean | ctrl #zero |
|---|---|---|---|---|---|---|
| 0.20 | 14.1 | 13.6 | 4 | 0.1 | 15.1 | 1 |
| 0.25 | 9.35 | 8.91 | 47 | 7.5 | 9.97 | 42 |
| 0.30 | 5.52 | 5.21 | 1,217 | 346 | 6.00 | 860 |
| 0.40 | 0.90 | 0.76 | 42,773 | 35,099 | 1.04 | 37,054 |

  * Large witnesses are plentiful and, on average, at the main term (no hard-prime depletion: ratio 1.04–1.18).
  * They are over-dispersed (var/mean ≈ 1.8, because τ(p + 4k) fluctuates). So zeros are 4–6 times more common than
    Poisson at θ = ¼, and the tail decays more slowly than e^{−H}.
  * "Well distributed" holds in mean, not in the uniform sense a per-prime theorem would need. The θ = 0.2 zeros
    (4 hard primes at H ≈ 13.6) show that even (log p)²-sized expectations leave exceptions at this height.

## 4. What is not done

* No literature search beyond the items named; no check of Elsholtz–Tao's proofs; the Selberg–Hooley statement is quoted
  from secondary sources (Grimmelt–Merikoski 2508.17979; Liu–Shparlinski–Zhang 1602.03583).
* Type I counts were not computed (only the derivation was checked).
* The square test is a paper argument (short and standard), not formalised; the repo's Lean "square wall" covers the
  congruence version, not this one.

## 5. Reproduce

    cd notes/es-cubic-data
    python3 derive_check.py                       # derivation, 0 mismatches; squares have no a = 1 solution
    python3 gen.py                                # hard.in, ctrl.in, sq.in (n < 10^8)
    gcc -O3 -march=native -o full full.c -lm
    split -n l/2 -d hard.in hard_part; split -n l/2 -d ctrl.in ctrl_part
    for f in hard_part0? ctrl_part0?; do ./full 100000000 1 < $f > $f.out; done; ./full 100000000 1 < sq.in > sq.out
    gcc -O3 -march=native -o mainterm mainterm.c -lm
    for n in 10001 30001 100001 300001 1000201 3000001 10000201 30000001 100000001; do ./mainterm $n > mt_$n.txt; done
    python3 analyse.py                            # writes summary.txt (expects *.out and mt_*.txt in this directory)

Run time: about 4 min per set on 2 cores; main terms under 10 s each. Raw `.out` files (~70 MB) are not committed;
`per-prime-counts.tsv.gz` holds every n's total and large-witness counts; `mainterm-tables/` the H tables.
