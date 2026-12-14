# Erdős–Straus as a Farey polygon: solutions are friezes with a side of weight n, and "solved" means a coincidence in ℙ¹(ℤ/4). An exact dictionary that passes both filters and gives no proof route (prompt `fable-es`)

**Date:** 2026-12-14. Branch `fable/es-frieze` (one commit on `research-notes` 38da363). Code and outputs:
`notes/fable-es-data/` (its README lists every command). Prompt: `claude/prompts/fable-es.md`.
**The conjecture remains open; nothing here proves it.** Nothing was published, posted or sent to anyone.

**Labels:** **proved** (full proof in this note), **computed** (exact integer arithmetic, code in the data directory,
range always stated), **heuristic**, **literature** (reference given), **Lean** (in the repository).

---

## 0. Summary

One idea (seed 3 of the prompt: the two-parameter freedom of the witness as a structure in its own right), pushed to
a verdict.

**The idea.** A solution is not a point with a list of divisibility conditions; it is one geometric object. Every
a = 1 or c = 1 solution is a *pentagon inscribed in the Farey complex* with four Farey edges and one side of weight n
(an integral frieze with coefficients of type A₂, in the sense of Cuntz–Holm–Jørgensen); every solution at all is a
*hexagon* with two sides of weight n (type A₃). All the divisibility relations of a witness are the Ptolemy relations
of that polygon, the witness divisor is a diagonal, and 4/n is solved exactly when the polygon, reduced mod 4, has
coinciding vertices in ℙ¹(ℤ/4). The classical friezes of Conway and Coxeter are the case n = 1, and they are exactly
the obstruction.

| # | statement | status |
|---|---|---|
| 1 | T_n = {(x, y, z) : xyz = n + x + y} is the set of integral friezes on the pentagon with sides (1, 1, n, 1, 1); the five diagonals are (y, x, xz − 1, z, yz − 1) | **proved** (§1.1) |
| 2 | if a diagonal is divisible by m, then m/n is a sum of three unit fractions (five explicit identities, one per diagonal) | **proved** (§1.2) |
| 3 | for n ≡ 1 (mod 4): exactly two diagonals are even, they cross, the diagonal between them is ≡ 3 (mod 4); mod 4 the frieze is one of 20 classes: the 5 Conway–Coxeter friezes (no solution from this point) or 15 classes containing a 0 (a solution) | **proved** (§1.3); **computed** check, 0 violations on 111,538,738 points |
| 4 | \|ℙ¹(ℤ/m)\| < 5 ⟺ m ≤ 3: for m = 2, 3 every point of T_n solves m/n by pigeonhole; m = 4 and m = 5 (Erdős–Straus, Sierpiński) are the first cases where the pentagon can embed | **proved** (§1.4) |
| 5 | all Type II / Type I solutions for a prime p are the primitive friezes on the hexagon with sides (1,1,p,p,1,1) / (1,p,1,1,p,1) whose central triangle is ≡ 0 (mod 4), i.e. whose three alternate vertices coincide in ℙ¹(ℤ/4) | **proved** (§1.5); **computed** check on 37,271 friezes |
| 6 | square wall for the pentagon: if n is an odd square, no diagonal is ≡ 0 (mod 4). Every good point carries an explicit odd divisor U of a shifted number with Jacobi symbol (n/U) = −1 | **proved** (§2.1); **computed**: all 15,810 odd squares < 10⁹ |
| 7 | mechanism 1, dynamics: none. The structure has finite type; of the ten cluster symmetries only the identity and the swap x ↔ y preserve integrality | **proved** (§3.1) |
| 8 | mechanism 2, an exact class-number-type formula for the class counts: no linear relation, no parity law | **computed**, a bounded negative (§3.2) |
| 9 | mechanism 3, equidistribution: the d = 1 solutions are the CM points of discriminant −4p in the non-principal genus inside an explicit region of hyperbolic area ≍ (log p)²/√p; that is the Planck scale of the h(−4p) points | **proved** dictionary, **heuristic** count, **literature** for the barrier (§3.3) |
| 10 | below 10⁹, the n ≡ 1 (mod 4) with no a = 1 / c = 1 solution are exactly the odd squares and n = 105 | **computed** (§4) |

**Verdict in one line.** The dictionary is exact and passes both filters, but only because it is an equivalence: it
does not beat the subset effect, and each of the three mechanisms such a structure could offer is dead for a stated
reason. The honest gain is (b) of the prompt in its weaker form (the core restated as a precisely known-hard problem)
and a small (d). Full verdict in §7.

---

## 1. The idea

### 1.1 The pentagon (**proved**)

For n ≥ 1 let T_n = {(x, y, z) ∈ ℤ³, x, y, z ≥ 1 : xyz = n + x + y}. Put u = xz − 1 and v = yz − 1. Then

    y·u = x + n,   x·z = u + 1,   u·v = n·z + 1,   z·y = v + 1,   v·x = y + n.            (P)

(The second and fourth are the definitions; yu = xyz − y = n + x; vx = xyz − x = n + y;
uv = z(xyz − x − y) + 1 = nz + 1.) Conversely five positive integers (y, x, u, z, v) satisfying (P) give a point of
T_n, since y(xz − 1) = x + n. So u, v ≥ 1 automatically.

Take a pentagon with vertices 1,…,5, sides (s₁₂, s₂₃, s₃₄, s₄₅, s₅₁) = (1, 1, n, 1, 1) and diagonals

    d₁₃ = y,  d₁₄ = x,  d₂₄ = u,  d₂₅ = z,  d₃₅ = v.

The five relations (P) are exactly the five Ptolemy relations d_ik·d_jl = d_ij·d_kl + d_jk·d_il (i < j < k < l).
In the language of Cuntz–Holm–Jørgensen (*Frieze patterns with coefficients*, Forum Math. Sigma 8 (2020) e17)
[literature], a point of T_n is an integral frieze with coefficients on the pentagon with boundary (1, 1, n, 1, 1),
i.e. a positive integral point of the cluster algebra of type A₂ with one frozen variable specialised to n.
Write F = (y, x, u, z, v); in this cyclic order neighbours are diagonals sharing a vertex and (P) reads
F_{i−1}·F_{i+1} = α_i·F_i + β_i with (α_i, β_i) ∈ {(1, n), (1, 1), (n, 1)}.

**Farey realisation.** The vectors

    w₁ = (1, 0),  w₂ = (0, 1),  w₃ = (−1, y),  w₄ = (−u, x),  w₅ = (−z, 1)

satisfy det(w_i, w_j) = d_ij for all i < j (sides included): det(w₃, w₄) = yu − x = n, det(w₃, w₅) = yz − 1 = v,
det(w₄, w₅) = xz − u = 1. As points of ℙ¹(ℚ) they are ∞, 0, −1/y, −z + 1/x, −z: a pentagon in the Farey complex whose
sides are Farey edges except the side from −1/y to −z + 1/x, which has determinant n.

**What the points are.** Each point of T_n gives five hexagon data (§1.5), one per diagonal:

| diagonal | family | (a, b, c, e, D) |
|---|---|---|
| z | Type II, c = 1: n = ab·D − a − b | (x, y, 1, x + y, z) |
| x (resp. y) | Type II, a = 1: n + D = e(cD − 1) | (1, v, z, y, x) (resp. (1, u, z, x, y)) |
| u (resp. v) | Type I, a = 1: D·b = e·n + 1, e \| D + 1 | (1, v, y, z, u) (resp. (1, u, x, z, v)) |

and each of the three families is in bijection with T_n (the inverse maps are (a, b, D) ↦ (x, y, z) for c = 1,
(1, b, c, e, D) ↦ (D, e, c) for Type II and (1, b, c, e, D) ↦ ((D + 1)/e, c, e) for Type I; one line of algebra each).
In project terms: the diagonals x, y, u, v are the a = 1 conditions C(II, e, 1) and C(I, e, 1); the diagonal z is the
family e = a + b.

### 1.2 A diagonal divisible by m solves m/n (**proved**)

Let (x, y, z) ∈ T_n and m ≥ 1.

    z = md :  m/n = 1/(dxy) + 1/(ndy) + 1/(ndx)
    x = md :  m/n = 1/(dv)  + 1/(znd) + 1/(zndv)
    y = md :  m/n = 1/(du)  + 1/(znd) + 1/(zndu)
    u = md :  m/n = 1/(dy)  + 1/(vnd) + 1/(vdy)
    v = md :  m/n = 1/(dx)  + 1/(und) + 1/(udx)

*Proof.* z = md: mdxy = n + x + y, divide by ndxy. x = md: (P) gives mdv = y + n, so m/n = 1/(dv) + y/(ndv), and
y = (v + 1)/z. u = md: mdy = x + n, so m/n = 1/(dy) + x/(ndy), and x = (y + n)/v. The other two by the swap
(x, u) ↔ (y, v). ∎ (Checked exactly on 535,409 decompositions with m = 2,…,9, `pent_check.py`, and on 90,768,066
decompositions with m = 4, `pent.c`.)

Call a point of T_n **good** if one of its five diagonals is ≡ 0 (mod 4). A good point solves 4/n. For a prime p the
good points are exactly the Type I/II solutions with a = 1 or c = 1 (table above; compared with an independent
enumeration of the hexagon friezes for the primes below 800, `slice_check.py`, 0 violations). The surface T_p and the a = 1
criteria 4 | x (Type II) and 4 | yz − 1 (Type I) are already in the project: Brief 114 (`es-cubic.md`), and the
previous Fable prompt worked on T_p. What is added here is the structure around them.

### 1.3 Reduction mod 2 and mod 4 (**proved**)

Let n be odd. Mod 2 all coefficients in (P) are 1, so F_{i−1}F_{i+1} ≡ F_i + 1 (mod 2). A zero forces both
neighbours to be 1, and a one forces a zero neighbour. On a 5-cycle the only such patterns are the five rotations of
(0, 1, 0, 1, 1). So **exactly two diagonals are even and they are not neighbours in F** (as diagonals of the pentagon:
they cross). Geometrically: ℙ¹(𝔽₂) has three points, consecutive vertices are distinct mod 2, and a proper
3-colouring of a 5-cycle has colour classes of sizes 2, 2, 1.

Let n ≡ 1 (mod 4), let F_i, F_{i+2} be the even diagonals. The relation centred at F_{i+1} has even left side, in fact
≡ 0 (mod 4), and α ≡ β ≡ 1 (mod 4), so **F_{i+1} ≡ 3 (mod 4)**. The two relations centred at the even diagonals then
give F_{i+3} ≡ −(F_{i+2} + 1) and F_{i+4} ≡ −(F_i + 1) (mod 4), and the remaining two relations hold automatically.
Hence:

**Theorem 1.** For n ≡ 1 (mod 4), F mod 4 is determined by the position i and the pair
(F_i, F_{i+2}) ∈ {0, 2}²: 20 classes.

- (F_i, F_{i+2}) = (2, 2) gives the five rotations of (1, 1, 2, 3, 2). These are the five integral friezes of the
  pentagon with boundary (1, 1, 1, 1, 1), i.e. T₁ = {(1,1,3), (1,2,2), (2,1,2), (2,3,1), (3,2,1)}, the
  Conway–Coxeter friezes of the five triangulations. No diagonal is ≡ 0 (mod 4): a **bad** point.
- The other 15 classes contain a 0: a **good** point.

So a point of T_n is bad ⟺ it is congruent mod 4 to a Conway–Coxeter frieze ⟺ its five vertices w₁,…,w₅ are five
distinct points of ℙ¹(ℤ/4) (adjacent vertices are distinct already mod 2). Equivalent 2-adic form:
good ⟺ 8 | xyz·uv = (n + x + y)(nz + 1).

*Check (computed).* `pent_check.py` (n < 6000: 83,070 points, 20 classes, the 5 without a 0 are the classical ones)
and `pent.c` (n < 3·10⁶: 111,538,738 points, 0 violations of (P) or of the criterion; all 20 classes occur on
non-squares, exactly the 5 classical ones on the 865 odd squares).

**A Jacobi form when z is even (proved).** If z is even, the other even diagonal is x or y; say x, so u ≡ 3 (mod 4).
From (P): n ≡ −x and xz ≡ 1 (mod u), and for x = 2^α x′ quadratic reciprocity gives (x/u) = (2/u)^α. So
(n/u) = −(2/u)^α. If α + v₂(z) ≥ 3 then u ≡ −1 (mod 8) and (n/u) = −1; if α = v₂(z) = 1 then u ≡ 3 (mod 8) and
(n/u) = +1. Hence **for z even: good ⟺ (u/n) = −1** (and (u/n) = (v/n), since uv ≡ 1 mod n). Checked on 32,222
points. For z odd the analogous statement with the middle diagonal is false (n = 5, F = (1, 1, 6, 7, 6): the middle
diagonal is z = 7, (7/5) = −1, and the point is bad).

### 1.4 Why m ≤ 3 is trivial and m = 4, 5 are not (**proved**)

A diagonal d_ij is ≡ 0 (mod m) exactly when w_i and w_j are the same point of ℙ¹(ℤ/m) (all w_i are primitive mod
every prime, having determinant 1 with a neighbour). |ℙ¹(ℤ/2)| = 3 and |ℙ¹(ℤ/3)| = 4 are smaller than 5, so for
gcd(n, m) = 1 two vertices of every pentagon coincide mod m; they cannot be adjacent (the sides are 1 and n), so a
diagonal is divisible by m and §1.2 solves m/n. T_n is never empty ((1, 1, n + 2) ∈ T_n). This recovers "2/n and 3/n
are always sums of three unit fractions" from one point. |ℙ¹(ℤ/4)| = |ℙ¹(ℤ/5)| = 6 ≥ 5: for m = 4 and m = 5
(Erdős–Straus and Sierpiński) the pentagon can embed, and whether it does for every point of T_n is the whole
question on this slice. (Checked: every point of T_n, 3 ∤ n, n < 6000, has a diagonal divisible by 3.)

### 1.5 The hexagon: every solution (**proved**; **computed** check)

**Type II.** Let a, b, c, e, D ≥ 1 with a + b = ce and abD = n + e. On a hexagon with sides
(s₁₂,…,s₆₁) = (1, 1, n, n, 1, 1) put

    d₁₃ = b, d₁₄ = e, d₁₅ = a, d₂₄ = aD, d₂₆ = cD, d₄₆ = bD, d₃₅ = cn, d₂₅ = acD − 1, d₃₆ = bcD − 1.

**Type I.** Let a + b = ce and abD = en + 1. On a hexagon with sides (1, n, 1, 1, n, 1) put

    d₁₃ = b, d₁₄ = e, d₁₅ = a, d₂₄ = aD, d₂₆ = cD, d₄₆ = bD, d₃₅ = c, d₂₅ = (a²D + 1)/e, d₃₆ = (b²D + 1)/e

(integers, because abD ≡ 1 and b ≡ −a mod e).

In both cases the vectors v₁ = (1, 0), v₂ = (0, 1), v_k = (−d₂ₖ, d₁ₖ) (k = 3,…,6) satisfy det(v_i, v_j) = d_ij for
all i < j, sides included. (Type II: det(v₃, v₄) = abD − e = n, det(v₄, v₅) = aD(ce − a) − e = n, det(v₅, v₆) = 1,
det(v₃, v₅) = abcD − a − b = cn, det(v₃, v₆) = bcD − 1, det(v₄, v₆) = D(ce − a) = bD. Type I:
det(v₃, v₄) = abD − en = 1, det(v₄, v₅) = 1, det(v₅, v₆) = (abD − 1)/e = n, det(v₃, v₅) = (a + b)/e = c,
det(v₃, v₆) = (b²D + 1)/e, det(v₄, v₆) = bD.) So all 15 Ptolemy relations hold: an integral frieze with coefficients
of type A₃. The frieze gives

    1/n = 1/(abD) + 1/(acDn) + 1/(bcDn)   (II),      1/n = 1/(abDn) + 1/(acD) + 1/(bcD)   (I).

**Theorem 2.** Let p be an odd prime. (i) The decompositions 1/p = 1/X + 1/Y + 1/Z with p | Y, Z, p ∤ X
(resp. p | X, p ∤ YZ) correspond bijectively, up to a ↔ b, to the Type II friezes with gcd(a, b, c) = 1 and p ∤ e
(resp. the Type I friezes with gcd(a, b, c) = 1 and p ∤ c). (ii) For a frieze with gcd(a, b, c) = 1 and n odd: all
three denominators are ≡ 0 (mod 4) ⟺ 4 | D ⟺ d₂₄ ≡ d₂₆ ≡ d₄₆ ≡ 0 (mod 4) ⟺ v₂, v₄, v₆ are one point of ℙ¹(ℤ/4).
(iii) Hence the solutions of 4/p = 1/x + 1/y + 1/z are, up to order and a ↔ b, the primitive friezes of the two
kinds with 4 | D: **ES(p) ⟺ some primitive hexagon has its three alternate vertices 2, 4, 6 at one point of
ℙ¹(ℤ/4).**

*Proof.* (i) Type II: write Y = pY′, Z = pZ′, g = gcd(Y′, Z′), Y′ = ga, Z′ = gb. Then (X − p)·gab = X(a + b), so
ab | X, X = abD, (abD − p)g = D(a + b), D | pg and p ∤ D, so g = Dc and e := abD − p = (a + b)/c. Type I: X = pX′,
g = gcd(Y, Z), Y = ga, Z = gb, (X′ − 1)gab = pX′(a + b), ab | X′, X′ = abD, (abD − 1)g = pD(a + b), g = Dc,
p | abD − 1 = pe. Both constructions are inverse to the frieze formulas. (In a primitive frieze gcd(a, b) = 1: a
common prime q of a and b does not divide c, so it divides e; then q | abD − e = p and p | e in Type II, or
q | abD − ep = 1 in Type I.) (ii) If 4 ∤ D and all three of abD, acD, bcD are ≡ 0 (mod 4), at least two of a, b, c
are even. a, b even forces e odd (abD = n + e, resp. en + 1, is even) and then c even: not primitive. a, c even,
b odd (or b, c even, a odd) contradicts a + b = ce. The last equivalence is det(v₂, v₄) = aD, det(v₂, v₆) = cD,
det(v₄, v₆) = bD. (iii) The decompositions with all denominators divisible by p are p·(2, 3, 6),
p·(2, 4, 4), p·(3, 3, 3), none with all denominators ≡ 0 (mod 4). ∎

*Check (computed).* `hex_check.py`: for all 104 primes p ≡ 1 (mod 4) below 1300 and 17 composites, every
decomposition of 1/n found by brute force against every frieze found by an independent enumeration: 37,271 friezes,
0 violations of integrality, the 15 Ptolemy relations, the vector realisation, (i), (ii), (iii).
`hex_sq.c` (complete enumeration of all friezes with 4 | D, every a) reproduces (f_II, f_I) of the Brief 137 census
for all 273 hard primes below 10⁵, and the three known non-square exceptions of Type II (288, 336, 4545; §5).

**Remarks.** (1) The sub-pentagon (1, 2, 3, 5, 6) of a Type II hexagon has sides (1, 1, cn, 1, 1): Type II solutions
for n are the points (a, b, z) of T_{cn} with c | z, and the solution of 4/n needs 4c | z. The case c = 1 is §1.1.
(2) Type I has no solution with D = 4: 4ab = en + 1 and a + b = ce give w² + 1 = e(c²e − n) with w = b − a, so
e ≡ 1 (mod 4), against e ≡ 3 (mod 4).

---

## 2. The two filters

### 2.1 The square test (**proved** for the pentagon; **Lean** `square_wall` for the hexagon; **computed**)

**Lemma J.** Let 4 | m, t ≥ 1, U = mt − 1. Then the Jacobi symbol (m/U) = 1.
*Proof.* m = 2^k m′ with m′ odd, k ≥ 2. (m′/U) = (U/m′)·(−1)^{(m′−1)/2·(U−1)/2} = (−1/m′)·(−1)^{(m′−1)/2} = 1, because
U ≡ −1 (mod m′) and U ≡ 3 (mod 4). (2/U)^k = 1: for k = 2 trivially, for k ≥ 3 because U ≡ −1 (mod 8). ∎

**Proposition S.** Let (x, y, z) ∈ T_n be a good point, n ≡ 1 (mod 4). Then the odd number U of the table is
coprime to n and has the stated Jacobi symbol:

| case | U | U divides | Jacobi symbol |
|---|---|---|---|
| 4 \| z or 4 \| x | u = xz − 1 | n + x | (n/u) = −1 |
| 4 \| y | v = yz − 1 | n + y | (n/v) = −1 |
| 4 \| u | u′ = odd part of u | nz + 1 | (n/u′) = −(2/n)^{v₂(u)} |
| 4 \| v | v′ = odd part of v | nz + 1 | (n/v′) = −(2/n)^{v₂(v)} |

In particular, for n ≡ 1 (mod 8) (all of Mordell's classes) the symbol is −1 in every case (so U > 1), and **if n
is an odd square, T_n has no good point**. No coprimality to 210 is needed. (All five cases checked on every point of
T_n, n < 4000: `props_check.py`, 0 violations.)

*Proof.* gcd(n, uv) = 1 because uv = nz + 1. Cases z, x: m = z or x in Lemma J gives (z/u) = 1 or (x/u) = 1; since
xz ≡ 1 (mod u) both are 1; n ≡ −x (mod u) and u ≡ 3 (mod 4) give (n/u) = (−1/u)(x/u) = −1. Case y: the same with
v and n ≡ −y (mod v). Case 4 | u: write u = 2^k u′, k ≥ 2. From (P), x ≡ −n ≡ 3 and xz = u + 1 ≡ 1 (mod 4), so
z ≡ 3 (mod 4). n ≡ −x and xz ≡ 1 (mod u′) give (n/u′) = (−z/u′) = (u′/z), the last step by reciprocity since
−z ≡ 1 (mod 4). And u′ ≡ −2^{−k} (mod z), so (u′/z) = (−1/z)(2/z)^k = −(2/z)^k. If k ≥ 3 then 8 | u | nz + 1, so
z ≡ −n (mod 8) and (2/z) = (2/n). Case 4 | v by the swap. ∎

*Numbers (computed).* `pent_exist.c`, exhaustive for every n ≡ 1 (mod 4), 5 ≤ n < 10⁹: all 15,810 odd squares have no
good point. That includes the 7,227 squares s² with gcd(s, 210) = 1 and the 19 squares of primes ≡ 1 (mod 840)
(2521², …, 31081²). For the hexagon (every a): `hex_sq.c` finds no frieze with 4 | D of either type for 2521², 3361²,
4201², 5881², nor for any odd square s², 3 ≤ s ≤ 999 (499 squares, 227 of them coprime to 210; the others are
outside the Lean statement and are **computed** only).

### 2.2 Proposition 1 (**proved**: it is Proposition S)

For n = p prime, (p/U) = −1 gives a prime q | U with (q/p) = −1, and U divides the shifted number p + x, p + y or
pz + 1. So the non-residue factor that Proposition 1 demands is not an extra requirement on a frieze: it is read off
a diagonal. When x and z are even the converse holds too (§1.3): (u/p) = −1 for the divisor u of p + x *forces*
4 | x or 4 | z (and the same with y, v). That is the one place where "a non-residue divisor exists" is equivalent to
"a witness exists". It is conditional on having a point of T_p with x, z both even and (u/p) = −1: the subset effect
in another form, since u must be the specific divisor xz − 1 of p + x and not merely have a non-residue factor.

### 2.3 Where primality enters (**proved** + **literature**)

Nowhere as a "main term plus error": the dictionary is an equivalence, so it passes filter 1 by being exact, not by
an estimate. In the one place where a main term appears (§3.3) primality enters as the existence of a genus: the
forms attached to solutions have leading coefficient A ≡ 3 (mod 4), and for n = s² no form [A, B, C] of discriminant
−4s² with gcd(A, B) = 1 has A ≡ 3 (mod 4) (a prime q ≡ 3 (4) dividing A to an odd power divides s² + (B/2)², hence s
and B). For n = p ≡ 1 (mod 4) these forms are the non-principal genus of discriminant −4p, half of the class group
(genus theory: χ₋₄(A) = (A/p) on represented A) [literature].

---

## 3. Three mechanisms such a structure could give, each to a verdict

### 3.1 Dynamics: dead, the structure has finite type (**proved**)

For Markoff-type surfaces the Vieta involutions generate an infinite group that moves solutions
(Bourgain–Gamburd–Sarnak). Here xyz = n + x + y is linear in each variable, so there is no Vieta involution, and
the cluster structure is of finite type: 5 clusters for the pentagon, 14 for the hexagon. Mutation only re-reads the
same solution through another triangulation.

The surface itself does not depend on p over ℚ: (y, x, u, z, v) ↦ (y/p, x/p, u, pz, v) maps T_p into the
classical surface XYZ = 1 + X + Y (n = 1 in (P)). T_p is the set of points of X₁(ℤ[1/p]) in a p-twisted lattice.
X₁ has the dihedral symmetry of the pentagon. Transported to T_p, the rotation is

    ρ(y, x, u, z, v) = (x, pu, pz, v/p, y/p).

It is never integral: it needs p | y and p | v, but v = yz − 1. ρ⁻¹ needs p | x and p | u = xz − 1. ρ² needs p² | y
and p | x; writing x = px₁, y = p²y₁ the equation becomes p²x₁y₁z = 1 + x₁ + py₁, impossible for p ≥ 3 since the
right side is at most (p + 2)x₁y₁. ρ⁻² by the swap. So of the ten symmetries only the identity and the swap
(x, u) ↔ (y, v) preserve T_p. This is the structural reason for the dead end of the previous Fable prompt ("the only
involution's fixed point is in the bad part"): there is no other symmetry to try. The swap's fixed point (1, 1, p + 2)
has F ≡ (1, 1, 2, 3, 2), a Conway–Coxeter class.

### 3.2 An exact formula: dead on the evidence (**computed**, bounded)

Gauss's three-squares theorem follows from an exact class-number formula. If the 11 swap-orbit counts of T_p mod 4
satisfied a linear identity with class numbers and divisor functions, existence of a good point could follow the
same way. Test (`relations.py`): for the 1,125 primes p ≡ 1 (mod 4) below 20,000, the matrix with columns

- the 11 class counts,
- the constant 1,
- h(−4kp) for k = 1, 2, 3, 5, 6, 7, 10,
- τ(p + 1), τ(p + 2), τ(p + 4), τ(2p + 1), τ(4p + 1), τ((p + 3)/4), #{d | p + 1 : d ≡ 3 (4)}, #{d | p + 4 : d ≡ 3 (4)}

has full column rank 27 over 𝔽_q for q = 2⁶¹ − 1 and q = 10⁹ + 7, and already on the 53 hard primes. So there is no
rational linear relation among these functions. Parity: the only laws are the trivial ones from the swap (the class
of (1, 1, p + 2) has an odd count, all others even); #good/2 is odd for 581 of 1,125 primes. In the Brief 137
census (2,370 hard primes < 10⁶) the total count f is odd for 1,214, f_II for 1,222, f_I for 1,164; f mod 3 and
f mod 4 are flat. The reason to expect nothing (**heuristic**): Σ_n |T_n| qⁿ = Σ q^{xyz − x − y} is a sum over a slab
of a cubic, not a theta series; |T_n| = Σ_x #{d | n + x : d ≡ −1 (mod x), …} is a divisor sum with moving modulus
and moving argument. This is a negative within the 27 tested functions, not a proof that no formula exists.

### 3.3 Equidistribution: dead, the target is at the Planck scale (**proved** dictionary; **heuristic** count; **literature** barrier)

Take the slice D = 4 (d = 1): 4ab = n + e, a + b = ce. By §1.5 remark (2) it is purely Type II.

**Proposition H (proved).** Let n be odd. (i) (a, b, c, e) ↦ [A, B, C] = [4ac − 1, 4a, e] is a bijection from the
d = 1 solutions (ordered a, b) onto the forms of discriminant −4n with A, B > 0, 4 | B and A ≡ −1 (mod B). (ii) With w = b − a and
g = c²e − 1, the form [e, 2w, g] has discriminant −4n, and its CM point τ = (−w + i√n)/e satisfies
|τ|² = c² − Im τ/√n. Conversely, a CM point τ = (−w + i√n)/e (e odd, e | n + w²) with

    c² − 2·Im τ/√n < |τ|² < c²   for some integer c ≥ 1                                   (R)

comes from a solution: g − c²e is an integer in (−2, 0), so g = c²e − 1, then (ce − w)(ce + w) = n + e with both
factors even, a = (ce − w)/2, b = (ce + w)/2. (iii) Equivalently n = (ce)² − e − w², and (4ac − 1)·e = n + 4a².
(All identities are asserted for each of the 8,382,765 solutions found by `d1.c`, 0 failures; the three
descriptions (i), (ii) and the direct one are compared by brute force for 116 primes and 14 odd squares in
`propH_check.py`, 0 violations, and no Type I solution with D = 4 turns up.)

For general d the forms are [4acd − 1, 4ad, ed], of discriminant −4dn.

So the d = 1 problem is: **does the full orbit of the CM points of discriminant −4p, in the non-principal genus,
meet the region R = ∪_c {c² − 2 Im τ/√p < |τ|² < c²}?** R is an open set: integrality turns "just inside the circle
|τ| = c" into "a solution". Its relevant part (Im τ ≳ 3/√p, because e ≤ (p + 4)/3) has hyperbolic area ≍ (log p)²/√p:
each annulus has area ≈ (log p)/(c√p) [crude count].

*Count (heuristic, computed support).* Density of CM points × area gives N₁(p) ≈ κ·L(1, χ₋₄ₚ)·(log p)². Complete
counts for all 332,180 primes p ≡ 1 (mod 4) below 10⁷ (`d1.c`, `d1_analyse.py`):

| range | mean N₁ (all / hard) | ratio to L·(log p)²/(2π²) (all / hard) | corr(N₁/log²p, L) | primes with N₁ = 0 (all / hard) |
|---|---|---|---|---|
| 10⁴–10⁵ | 12.86 / 6.41 | 1.775 / 1.268 | 0.841 | 23 / 4 |
| 10⁵–10⁶ | 18.89 / 9.49 | 1.774 / 1.300 | 0.851 | 54 / 11 |
| 10⁶–3·10⁶ | 23.19 / 12.11 | 1.773 / 1.351 | 0.857 | 34 / 5 |
| 3·10⁶–10⁷ | 27.12 / 14.53 | 1.776 / 1.389 | 0.862 | 27 / 3 |

The shape is right (the ratio is constant to 0.2% over three decades), with κ ≈ 0.090 fitted. A crude area count
gives 3/(4π²) = 0.076; I did not chase the factor 1.18. Hard primes sit 22–29% below even the L-corrected value,
because Mordell's congruences remove local solutions that L does not see; the right singular series is the
analogue of M* (Brief 134). **κ·L·(log p)² is the uncorrected main term and by itself fails the square test**
(it is positive for n = s² while N₁(s²) = 0, §2.3); written as (density of the non-principal genus) × area it
vanishes on squares, like M*.

*The d = 1 family alone is not enough (computed).* N₁(p) = 0 for 160 primes below 10⁷ (3, 5, 14, 23, 54, 61 per
decade; the largest is 8,841,673), 25 of them hard (largest 6,193,441).

*Why this is out of reach (literature).* There are h(−4p) ≍ √p·L classes, so a region of area (log p)²/√p is at the
Planck scale: the expected number of points is a power of log p. Duke's theorem (Invent. Math. 92 (1988)) gives
equidistribution in fixed regions. In shrinking balls of radius |D|^{−δ}, Young (J. Eur. Math. Soc. 19 (2017),
arXiv 1405.5457) proves it unconditionally for odd fundamental discriminants and small δ, and under the generalised
Lindelöf hypothesis for all fundamental discriminants and every δ < 1/8, as quoted in Humphries (Math. Ann. 371
(2018), Thm 1.22), who notes that the method applies to genera. (−4p is an even discriminant, so only the conditional
statement applies.) That is area ≥ |D|^{−1/4+ε}, against the |D|^{−1/2+o(1)} needed. Humphries–Radziwiłł (arXiv 1910.01360) reach near-optimal scales only for almost
all balls. The square test has a geometric form here: for D = −4s² the region R, of the same shape and area, contains
no CM point at all (§2.3), so any theorem of the required kind must distinguish −4p from −4s² at the Planck scale.

**So the reformulation is "precisely known-hard":** the d = 1 core is a Planck-scale hitting problem for Heegner
points of one genus, and the full problem is the union over d of the same problem for discriminants −4dp. This is
the same barrier as "M* is of size log p and the error is not controlled" (Briefs 131, 134), seen from the class
group. It is not a clean hypothesis in the sense of (c): each discriminant is asked for a polylogarithmic expected
count, which no standard conjecture supplies.

---

## 4. Computed facts about the a = 1 / c = 1 slice

`pent_exist.c` (exhaustive, exact; 62 s for existence, 177 s with kinds), n ≡ 1 (mod 4), 5 ≤ n < 10⁹:

| kind of n | values | with no good point | lacking 4 \| z (II, c = 1) | lacking 4 \| x or y (II, a = 1) | lacking 4 \| u or v (I, a = 1) |
|---|---|---|---|---|---|
| primes | 25,423,491 | 0 | 14 (largest 8,813,281) | 3 (193, 2521, 66529) | 0 |
| odd squares | 15,810 | 15,810 | all | all | all |
| other composites | 224,560,698 | 1 (n = 105) | 444 | 43 | 29 |

- **The set of n ≡ 1 (mod 4) below 10⁹ with no a = 1 / c = 1 solution is exactly {odd squares} ∪ {105}.** On this
  slice the dichotomy is square / non-square, not prime / composite. The natural strengthening "every non-square
  n ≡ 1 (mod 4) has a good point" is false, at n = 105 only (below 10⁹); 105 has two Type II solutions with a, c > 1.
- The least x of a good point (x ≤ y) is at most 79 (n = 383,820,921); over primes at most 29 (p = 120,965,881).
  Histogram: x = 1: 213,466,234; 2: 23,730,862; 3–4: 11,327,999; 5–8: 1,378,449; 9–16: 78,980; 17–64: 1,663;
  65–256: 1.
- The 14 primes with no point 4 | z (not of the form 4abd − a − b): 409, 577, 5569, 9601, 23929, 83449, 102001,
  329617, 712321, 1134241, 1724209, 1726201, 5212561, 8813281.
- Hardest primes (`pent_hard.py`): all 200 of `es-scout-data/top200.txt` and all 1,077 of `hard-e1ge39.txt`
  (up to 9.99·10⁹) have a good point with x ≤ 24, and points of all three kinds with x ≤ 2000.
- On primes below 3·10⁶: 19,499,595 points, 65.2% good (4 | z: 3,485,300; 4 | x or y: 6,044,118; 4 | u or v:
  6,309,702). The least number of good points on a hard prime is 4 (p = 2521).

The column "4 | u or v" on primes is not new: see §5 (Bello-Hernández–Benito–Fernández, checked by them to 10¹⁴).

---

## 5. Literature and the dated search

**Search, 2026-12-14** (web search aimed at arXiv and Zenodo, the OpenAlex API, general web search; Google Scholar
itself was not queried): queries on Erdős–Straus with frieze, Farey polygon, cluster algebra, Conway–Coxeter,
Ptolemy, ℙ¹(ℤ/4), continued fraction; OpenAlex "erdos-straus frieze" (19 hits, none relevant on the first page),
"Erdős–Straus continued fraction Farey" (2 hits, none relevant); and for the by-products "4xyz − x − y" and
non-square exceptions. **A connection between Erdős–Straus and frieze
patterns / Farey polygons / cluster algebras: not found as of 2026-12-14 in arXiv, Zenodo, OpenAlex and general web
search.** The same holds for Theorem 1 ("bad = Conway–Coxeter mod 4") and the ℙ¹(ℤ/m) pigeonhole of §1.4.
Proposition H (forms of discriminant −4p, CM points in an open region): one further query on Erdős–Straus with binary
quadratic forms, Heegner points and class groups returned nothing relevant; in the project, Brief 110 (`qforms.md`)
treats definite forms from another side and `es-pell-2.md` §4 lists forms of discriminant −4p as not covered. It is
an elementary restatement of (4ac − 1)·e = p + 4a², so "not found" here means little.

What is already known, and must not be called new:

| item | where |
|---|---|
| the surface xyz − x − y = n and the family 4 \| v: p(α, β, γ) = (α+1)(4β+3)(4γ+3) − (α+1) − (4β+3); its values contain no square; **conjecture: they contain every prime 4q + 5, checked to 10¹⁴** | Bello-Hernández, Benito, Fernández, *On Egyptian fractions*, arXiv 1010.2035 (2010, v2 2012). Not cited in the project notes so far |
| decompositions of 1/n with denominators divisible by m; the same surface | the same authors, arXiv 2606.10922 (June 2026) |
| T_p = {xyz = p + x + y} and the a = 1 criteria 4 \| x (Type II), 4 \| yz − 1 (Type I) | project: Brief 114 (`es-cubic.md`); `fable-breakthrough.md` (involution on T_p) |
| Type I/II parametrisations (the content of Theorem 2 (i)) | Rosati, Mordell; Elsholtz–Tao, J. Aust. Math. Soc. 94 (2013), arXiv 1107.1010, §2 |
| no Type I/II solution at odd squares | Schinzel, Yamamoto; Elsholtz–Tao Prop. 1.6; Jiang arXiv 2609.09204 (all 4 \| m); Lean `square_wall` |
| square / non-square dichotomy for Type II with every a: the non-squares not of the form 4M − d, ab \| M, d \| a + b are 288, 336, 4545, with no other below 2·10⁹ | OEIS A287116 (M. Alekseyev, 2017); Dubickas–Novikas, Acta Math. Univ. Comenianae 81 (2012) 203–209. Not cited in the project notes so far. `hex_sq.c` reproduces the three |
| "the only prime with no solution of type I(a) is 193", checked to 10⁸ (another normalisation of the families) | Bradford–Ionascu, arXiv 1411.3403 |
| friezes with coefficients; subpolygons; Farey boat; friezes over ℤ/N and Farey complexes | Cuntz–Holm–Jørgensen, Forum Math. Sigma 8 (2020) e17; Cuntz–Holm arXiv 2003.14208; Morier-Genoud–Ovsienko arXiv 1811.01229; Short–Van Son–Zabolotskii arXiv 2312.12953 |
| no Brauer–Manin obstruction; m ≤ 3 trivial, m = 4 the first case | Bright–Loughran, Bull. LMS 52 (2020); Pomerance–Weingartner arXiv 2511.16817 |
| the "two targets −1 and −p⁻¹" form; the variety 4uavw − 4u²v − w = n | Zenodo preprint (May 2026); Dahan arXiv 2611.08717 (found earlier in this session) |

So §4 is a refinement of known observations to the union of three families, not a discovery; I did not check
whether the composite exceptions of the family 4 | v are listed in arXiv 1010.2035.

---

## 6. What survives, follow-ups, Lean statements

Nothing survives as a route to a proof. Three things survive as facts worth keeping.

**F1 (Lean, one 90-minute brief).** Deliverable: `Pentagon.lean`, no `sorry`, with

    theorem pentagon_z (n x y d : ℕ) (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hd : 0 < d)
        (h : x * y * (4 * d) = n + x + y) :
        (4 : ℚ) / n = 1 / (d * x * y) + 1 / (n * d * y) + 1 / (n * d * x)
    -- and pentagon_x, pentagon_y, pentagon_u, pentagon_v (the other four identities of §1.2)

    theorem pentagon_mod4 (n x y z : ℕ) (hn : n % 4 = 1) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
        (h : x * y * z = n + x + y) :
        (y % 4, x % 4, (x * z - 1) % 4, z % 4, (y * z - 1) % 4) ∈
            ({(1,1,2,3,2), (1,2,3,2,1), (2,1,1,2,3), (2,3,2,1,1), (3,2,1,1,2)} : Finset _)
        ∨ 4 ∣ x ∨ 4 ∣ y ∨ 4 ∣ z ∨ 4 ∣ x * z - 1 ∨ 4 ∣ y * z - 1

    theorem pentagon_square_wall (s x y z : ℕ) (hs : s % 2 = 1) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
        (h : x * y * z = s ^ 2 + x + y) :
        ¬ (4 ∣ x ∨ 4 ∣ y ∨ 4 ∣ z ∨ 4 ∣ x * z - 1 ∨ 4 ∣ y * z - 1)

The first two are `field_simp`/`decide`-level. The third needs Lemma J with Mathlib's `jacobiSym` and quadratic
reciprocity. Kill criterion: if the reciprocity bookkeeping of the case 4 | u does not close in the time box, ship the
first two and leave Proposition S as paper.

**F2 (literature, 30 minutes, no computation).** Add arXiv 1010.2035 and OEIS A287116 / Dubickas–Novikas to
`es-scout.md` and CORE's literature list, and restate the BBF conjecture in project terms: "for every prime
p ≡ 1 (mod 4) some e ≡ 3 (mod 4) has a divisor of (ep + 1)/4 that is ≡ −1 (mod e)", i.e. C(I, e, 1) alone, with
their bound 10¹⁴. Deliverable: the two rows. Kill criterion: none (bookkeeping).

**F3 (compute, one brief, only if the M* line is reopened).** The exact singular series of the d = 1 family (the
genus-restricted local densities, in place of κ·L). Deliverable: N₁(p)/𝔖(p)(log p)² for all p < 10⁷ by Mordell
class, with variance/mean in bins. Kill criterion: if the 25 hard failures are not concentrated in the lowest
decile of 𝔖·(log p)², the d = 1 statistic adds nothing to M* and is dropped.

I do not recommend a brief on finer 2-adic classes of the hexagon: the obstruction on squares is not 2-adic
(a square and a non-square n ≡ 1 mod 8 are 2-adically alike); it is the Jacobi symbol of Proposition S, with a
modulus that depends on the point.

---

## 7. Verdict

**New** (not found as of 2026-12-14 in arXiv, Zenodo, OpenAlex and general web search; Google Scholar not queried):
the reading of the Erdős–Straus solution set as integral friezes with coefficients (Farey pentagons and hexagons
with sides of weight n), Theorem 1 (mod 4 a point is either a Conway–Coxeter frieze or a solution), the ℙ¹(ℤ/m)
pigeonhole that explains why m ≤ 3 is trivial and m = 4, 5 are not, and (an elementary restatement) Proposition H's
open region for CM points. **Not new in substance:** the surface, its three families and the hexagon parametrisation
(BBF 2010 and 2026, Elsholtz–Tao 2013, Brief 114), the vanishing on squares, the square / non-square dichotomy
(OEIS A287116), the sufficiency of the family 4 | v on primes (BBF, to 10¹⁴). **Proved here:** rows 1–7 of §0 and Propositions S and H; all are
elementary. **Computed:** rows 3, 5, 6, 8, 10 in the stated ranges, the largest being every n ≡ 1 (mod 4) below 10⁹.
**Heuristic:** the count κ·L(1, χ₋₄ₚ)(log p)² and everything about why no exact formula should exist. **What it
means for the project:** the idea passes both filters, but as an equivalence, so it carries no information the
witness form did not have; it does not beat the subset effect. The three ways a structure of this kind could have
produced a proof are closed with reasons: no dynamics because the type is finite and the only integral symmetry is
the swap; no exact formula on the evidence of a rank test; equidistribution only at the Planck scale, where even
Lindelöf-conditional results stop at area |D|^{−1/4}. In the prompt's terms this is (b) in its weaker form, a
precise known-hard restatement, and a small (d): the strengthening to non-squares fails at n = 105 on the
a = 1 / c = 1 slice, "d = 1 suffices" fails for 160 primes below 10⁷, and "c = 1 suffices" for 14 primes below 10⁹.
There is nothing under (a) or (c). The weakest point of the write-up is §3.2, which is a bounded computation and
not a theorem, and the fitted constant in §3.3, which I could not derive to better than a factor 1.18.
