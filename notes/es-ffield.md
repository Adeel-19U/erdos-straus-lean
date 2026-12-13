# Erdős–Straus over 𝔽_q[t] (Brief 111, 2026-12-13)

Labels as in RULES.md. Scripts and data: `notes/es-ffield-data/` (`es_ffield.py`, `char3_extra.py`,
`residues.py`, `*.jsonl`, `res_q5_d7.json`). Needs `python-flint` (0.9.0); each run is seconds to ~15 min.

**Verdict.** A natural nontrivial analogue exists (monic denominators, numerator A of positive degree). It is
not in the literature as far as I can find. It is trivially true in the cheap versions and for q = 3, holds for every
P of large enough degree in all data, and has finitely many small-degree exceptions that grow with q. No proof is in
sight over 𝔽_q[t] either: the function-field tools with no integer analogue (Weil = GRH, Sawin–Shusterman, the
large-q limit) either do no real work for the core or work in the regime where the statement is **false**. The
difficulty sits where CORE §7 puts it: divisors of one shifted element in a residue class, for each single element.

## 1. Literature [paper]

* **Nothing found on Erdős–Straus or m/n = 1/x + 1/y + 1/z over 𝔽_q[t]** (web searches; "not found" is not "does
  not exist").
* Nearest analogue: Bradford–Ionascu, *Unit fractions in norm-Euclidean rings of integers*, Acta Math. Univ.
  Comenianae 86 (2017) 127–141 (arXiv 1405.4025). Over ℤ[i] etc.: without sign conditions solutions exist except a
  finite set; with the "quadrant" condition (their analogue of positivity) it is as hard as the original, numerical
  evidence only. They also note that over ℤ with signed denominators the problem is easy. This is the same split as
  §2 below.
* Salez (arXiv 1406.6307) works in ℤ[X] with positive leading coefficient, but only as a device for integer
  polynomial identities, not a function-field problem.
* Tools relevant to §4: Weil's Riemann hypothesis for curves gives GRH for Dirichlet L-functions of 𝔽_q[t]
  (standard, e.g. Rosen, *Number theory in function fields*, GTM 210). Sawin–Shusterman, *On the Chowla and twin
  primes conjectures over 𝔽_q[T]*, Ann. of Math. 196 (2022) 457–506: two-point Hardy–Littlewood for fixed q (p odd,
  q > 685090·p²) and a level of distribution beyond ½, via étale cohomology (characteristic-p geometry).

## 2. Which analogue [paper, elementary; short proofs]

Dictionary: positive ↔ monic, |f| = q^deg f, prime ↔ monic irreducible, the numerator 4 ↔ a fixed A. Throughout,
char ≠ 2 and P is monic irreducible with P ∤ A, d = deg P.

1. **Unit numerator, any denominators: trivial.** For a unit κ write κ = a + b + c with a, b, c ∈ 𝔽_q^* (always
   possible for q ≥ 3); then κ/P = 1/(P/a) + 1/(P/b) + 1/(P/c). Here the integer 4 has become a unit, which is the
   whole difficulty gone.
2. **Constant numerator, monic denominators: false for size reasons.** Expand in 1/t. If m is the least degree among
   x, y, z and c the number of terms of degree m, then either m < d and c ≡ 0 (mod char), or m = d and c ≡ κ. For
   κ = 4 and char ≥ 5 neither is possible (c ∈ {1, 2, 3}), so there is **no** solution for any P. This is the
   analogue of 4/1, not of 4/p: |4| = 1 in 𝔽_q[t].
3. **Numerator of degree 1, any denominators: trivial, two terms suffice.** With A = t (any degree-1 A by
   translation) and u = P(0) ≠ 0, put x = (P − u)/t; then t/P = 1/x − u/(Px), and −u/(Px) = 2·(1/(−2Px/u)). Same as
   ℤ with signed denominators.
4. **The analogue studied: ES_q(A)**, A monic of degree ≥ 1: t/P (or A/P) = 1/x + 1/y + 1/z with x, y, z **monic**.
   The leading-coefficient count of item 2 shows that in char ≥ 5 exactly one denominator, x, has degree d − deg A
   (in char 3 there is a second shape: three denominators of the same smaller degree). Put **N = A·x − P**, the
   analogue of e: deg N < d, N ≡ −P (mod A), and x ↔ N is a bijection. Then N/(Px) = 1/y + 1/z is a two-term
   problem: (Ny − W)(Nz − W) = W² with W = Px, so y = (W + D₁)/N, z = (W + D₂)/N for D₁D₂ = W², D₁ ≡ −W (mod N),
   plus "y, z monic". This is the exact analogue of the integer criterion (CORE §1): a divisor of W² in a residue
   class mod N, with N small. **kmin(P)** = least deg N that works, the analogue of e₁.
5. **The easy class [paper, proved here].** If P(0) = −1: x = (P + 1)/t gives t/P = 1/x + 1/(Px+1) + 1/(Px(Px+1)).
   If P(0) = −2: x = (P + 2)/t gives t/P = 1/x + 1/(Px) + 1/(Px). All monic. So kmin = 0 exactly when
   −P(0) ∈ {1, 2} (the computed k = 0 counts match 2/(q − 1) of all P), and **ES_3(t) holds for every P**, since
   𝔽_3^* = {−1, −2}. This is the analogue of "p ≡ 3 (mod 4) is easy" (e = 1); in 𝔽_3 every P is in an easy class.
6. **Covering form [sketch, not checked in detail].** Taking D₁ built from a square factor of x and following the
   integer derivation gives the same shape as the Mordell / Elsholtz–Tao covering: P ≡ −(t·s² + λ)/r (mod t·s) for
   some r | t·s² + λ, plus leading-coefficient conditions. The unit λ ∈ 𝔽_q^* is the one structural novelty; how
   far the monic conditions restrict it was not worked out.

## 3. Computation [computed; exhaustive in char ≥ 5, see §2.4]

All monic irreducible P of each degree d (no sampling), every solution checked exactly (A·xyz = P(yz + xz + xy)).
Failures = P with no solution at all. In char 3 the second shape was searched separately for the failures
(`char3_extra.py`; for q = 9 only the first 20 failures per degree): none were solvable, so the listed failures are
genuine there too.

**A = t** (|A| = q; q = 5 is the closest to |4| = 4):

| q | d = 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|
| 3 | 0 fail, kmax 0 | 0, 0 | 0, 0 | 0, 0 | 0, 0 | 0, 0 | 0, 0 | 0, 0 |
| 5 | 2/10, 1 | 2/40, 2 | 1/150, 3 | 0/624, 4 | 0/2580, 3 | 0/11160, 3 | 0/48750, 3 | 0/217000, 3 |
| 7 | 6/21, 1 | 21/112, 2 | 25/588, 3 | 16/3360, 4 | 4/19544, 5 | 0/117648, 5 | | |
| 9 | 18/36, 1 | 56/240, 2 | 94/1620, 3 | 68/11808, 4 | not run | | | |
| 11 | 31/55, 1 | 114/440, 2 | 305/3630, 3 | not run | | | | |
| 13 | 51/78, 1 | not run | | | | | | |

(entries: failures / #P, max kmin among solved P; "not run": over the 20-minute limit, stopped). Distribution for q = 5, d = 9: kmin 0: 108500, 1: 100072,
2: 8382, 3: 46.

**deg A = 2:** q = 3, A = t²: failures 3, 2, 2 at d = 3, 4, 5, none for d = 6..10 (5880 P at d = 10); max kmin 4 from
d = 5 to 10. q = 3, A = t² + 1: failures 2 (d = 3), 1 (d = 6), none at d = 4, 5, 7..10; max kmin ≤ 4. q = 5,
A = t² + 2 (|A| = 25): failure fraction 27/40, 72/150, 156/624, 257/2580, 331/11160 at d = 3..7 (0.68, 0.48, 0.25, 0.10, 0.03); max kmin 6 at d = 7.

**Reciprocity mechanism (CORE §2) [computed, weak].** q = 5, d = 7, A = t: mean number of the 14 monic irreducible
Q of degree ≤ 2 (Q ≠ t) with (P/Q) = 1 is 7.0 (kmin 0), 6.97 (kmin 1), 7.25 (kmin 2), 7.67 (kmin 3, six P). Same
direction as the integers (hard ⇔ many small residues), much weaker; 𝔽_q[t] has quadratic reciprocity, but the free
units give the solver both quadratic characters.

## 4. Where this leaves the integer problem

1. **The shape is Schinzel's conjecture, not Erdős–Straus.** |A| = q is the size of the numerator. The data fit
   "for each fixed q (and A), only finitely many P fail", with the exceptions growing with q, like m/n = three unit
   fractions for n large relative to m. At q = 5, A = t (|A| = 5, nearest to 4) the exceptions are 5 polynomials of
   degree ≤ 4, and kmin ≤ 4 up to d = 9 [computed].
2. **The large-q limit is the wrong regime.** At fixed d the failure fraction *increases* with q (d = 2: 0.20, 0.29,
   0.50, 0.56, 0.65 for q = 5, 7, 9, 11, 13; d = 4: 0.007, 0.043, 0.058, 0.084) [computed]. Heuristically each solution must
   pass two leading-coefficient conditions (cost ≈ 1/(q − 1) each) against a number of divisor shapes that depends
   on d only [heuristic]. So Lang–Weil/Chebotarev in the q → ∞ limit, which is how most function-field
   "conjectures" get proved, cannot prove this: in that limit the statement is false for each fixed d.
3. **Fixed q, d → ∞ is the true analogue, and it has the same core.** Per P we need some N (deg N small) and a
   divisor of (Px)² in a class mod N; that is CORE §7's Linnik-type problem for divisors of one shifted element.
   What 𝔽_q[t] adds, and why it does not help:
   * GRH for Dirichlet L-functions is a theorem (Weil). For the integers Brief 85 found that GRH does no real work
     for the core, and the n₂ route tops out at log² p; the function-field version inherits exactly that.
   * Sawin–Shusterman (fixed q, char-p geometry, no integer analogue) give counting results: levels of distribution
     and two-point prime correlations. Those feed "almost all P" statements (the analogue of Briefs 73/77) and the
     downward side (the analogue of Brief 33 needs k-point Hardy–Littlewood, known over 𝔽_q[t] only for k = 2 or in
     the large-q limit). None is a per-P existence statement.
   * Nothing found that gives, for a single P, a prime factor of P + λ (or of Px + λ) in a prescribed class mod a
     small modulus; that would be the per-element input the core needs.
4. **Kill criterion.** The cheap analogues are trivial for exact reasons (units / no positivity; matching ℤ with
   signed denominators). The faithful analogue is open over 𝔽_q[t] as far as I can tell, and its proof would need a
   per-element divisor statement that is missing there too. So this is a failure to find a route, plus a map: the
   integer difficulty is not a characteristic-0 or archimedean artefact; it survives in 𝔽_q[t] unchanged. Not a
   proof of impossibility.

## How to check

    pip install python-flint
    cd notes/es-ffield-data
    python3 -I es_ffield.py 5 0,1 9        # q, A (coefficients low→high), max degree; ~1 min
    python3 -I char3_extra.py 9 0,1 q9_t.jsonl
    python3 -I residues.py 5 7
