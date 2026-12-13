# Erdős–Straus solutions from positive-definite quadratic forms? (Brief 110)

Branch `delegate/es-qforms` (from `research-notes`). For Adeel's own use; not for publication. The conjecture is open and
nothing here proves or disproves it. Labels as in RULES.md: **Lean**, **paper**, **computed**, **computed-bounded**,
**heuristic**, **lit** (a published result quoted).

Notation as in `barriers.md`: a hard prime is p with p mod 840 in Mordell's six classes; for e ≡ 3 (mod 4),
N_II(e) = (p + e)/4, N_I(e) = (ep + 1)/4; W(p, e) = "N_II(e) or N_I(e) has a divisor d ≡ −1 (mod e)" (the a = 1 divisor
condition, `witOK_of_condII`, `witOK_of_condI`).

## 0. Answer

**Negative, with a reason.** No construction "representation of f(p) by a positive-definite form ⇒ ES solution" exists
in any algebraic form, and the arithmetic information a definite form carries about p is measurably unrelated to
whether p has witnesses.

1. **Theorem A [paper].** Suppose p = Q(w) for a quadratic polynomial Q. Then any polynomial witness family over that
   parametrisation is pulled back from a one-variable family in n = Q(w), unless the quadratic part of Q is a product of
   two rational linear forms. A one-variable family is a Mordell-type residue-class family, so the square wall
   (`no_poly_of_unit_square`, `infinite_primes_not_covered`, Lean) applies. Here "polynomial witness family" means
   a, b, c, e polynomials in w and in any extra free variables. The exception is the split rank-2 case, i.e. the
   hyperbolic plane up to scaling. Definite forms are never split, so **definiteness is precisely what kills the
   construction**. For a definite form the coordinate ring of {Q = 0} has only constant units; the known solution
   structure, m·p + 1 = (4km − 1)(em − 1) (`condII_one_iff`), lives on a split quadric whose units are what produce
   the factorisation.
2. **Definite binary forms certify failure, not success [paper + computed].** For e ∈ {11, 19, 43, 67} (class number
   one), p + e primitively represented by u² + e·v² ⇒ no Type II witness at e at all (CORE §7). Checked on all 20,513
   hard p < 10⁷: about 24–30% are so represented at each e, and every one of them lacks an a = 1 Type II divisor
   (0 violations). The general principle is that rational divisors of norms from Q(√−e) are squares mod e, never −1.
3. **The geometry has no definite structure [paper + lit].** The ES surface is Cayley's 4-nodal cubic (Bright–Loughran
   2020). All of its 9 lines and boundary components are defined over Q, and every conic fibration (all of them come
   from the lines) has fibres meeting the boundary in rational points. So no conic bundle of S_p has definite
   (imaginary-quadratic, non-split torus) fibres; the integral-point problem is fibrewise a divisor / S-unit problem
   (cf. `sunit.md`).
4. **The one definite object attached to a solution goes the wrong way [computed + paper].** Every positive solution
   (x, y, z) of 4/p gives the definite quaternion algebra (−xz, −yz) ≅ B_{p,∞}, ramified exactly at p and ∞:
   0 exceptions among all 3,759 solutions for primes < 600. This is the evaluation of Bright–Loughran's Brauer class.
   It maps solutions to positive-definite ternary forms of discriminant related to p, not the reverse, and the quadratic
   part (local conditions) is never the obstruction.
5. **Numerical independence [computed-bounded].** On all 179,468 hard primes < 10⁸, three invariants supplied by
   definite forms are statistically independent of W(p, e) and of the least e: the class of p = a² + b² in Z[i]/(e)
   beyond its norm, (2/p)₄ (x² + 64y²), and 8 | h(−4p) (x² + 32y²). All 18 p-values lie in 0.04–1.00, with
   no pattern. The control (p mod e) gives G ≈ 2·10⁴.

**Kill criterion (brief item 4).** Every candidate either needs an indefinite **split** form, which is the existing
parametrisation, or loses the per-p guarantee. The loss happens in two ways: the family collapses to residue classes
(Theorem A), or the representation selects the failure set (item 2). For polynomial and norm-form constructions this
is a **proof of impossibility** (Theorem A, §2). For arbitrary non-algebraic uses of a representation it is only
failure to find one, backed by item 5: what a definite form sees about p is genus or class-group data (quadratic and
quartic characters, Cl(Q(√−p))). The data show no correlation with witnesses, and §4 explains why: witnesses are
governed by the classes of divisors of p + e in (Z/e)^×, which no theta series of a definite form sees.

## 1. Literature [lit]

* **Nobody relates ES to representations by definite forms.** In searches (Dec 2026) I found nothing on 4/n, Type I/II,
  Mordell's identities or Elsholtz–Tao in connection with Duke–Schulze-Pillot, ternary or quaternary theta series, or
  sums of squares in the definite sense. The closest items:
  - Bright–Loughran, *Brauer–Manin obstruction for Erdős–Straus surfaces*, Bull. LMS 52 (2020) 746–761
    (arXiv 1908.02526). Every S_n is Q-isomorphic to the Cayley cubic (4 A₁ nodes, 9 lines); Br U_n/Br Q ≅ Z/2,
    generated by the quaternion algebra (−u₁/u₃, −u₂/u₃). At positive points this algebra is definite at ∞; §4 below.
    There is no BM obstruction to the conjecture (already in `notes/per-prime.md`).
  - Mballa, arXiv 2502.20935 (2025, unrefereed): "a discriminant must be a perfect square", namely
    t²(4x − n)² − 4nxt = □. This is indefinite (Pell / hyperbola type), and no per-prime statement is claimed.
  - Bradford, *Pythagorean triples, Bézout coefficients and the Erdős–Straus conjecture*, arXiv 2107.05400 (2021,
    expository): solutions ↔ Pythagorean triples. x² + y² = z² is isotropic, so again a split structure.
  - Elsholtz–Tao, J. Aust. MS 94 (2013) 50–105: the lattice-point counts are for the hyperbolic (divisor) forms.
  - Yamamoto (1965) and Schinzel: Legendre-symbol conditions. These are the local / quadratic-character side, already
    in CORE §2 and `barriers.md` §4.
* **Duke–Schulze-Pillot** (Invent. Math. 99 (1990) 49–57): every sufficiently large n primitively represented by the
  genus of a positive ternary form, outside finitely many spinor-exceptional square classes, is represented by the form
  (ineffective). Kloosterman/Tartakowsky: rank ≥ 4, all large locally represented n. Both are per-n theorems about the
  *quadratic* (local) part. §4 shows that for ES the local part is never the obstruction.

## 2. Theorem A: polynomial constructions over a quadric collapse [paper]

**Setting.** Let Q ∈ Q[w₁, …, w_k] have degree 2, with top-degree part Q₂, and allow extra free variables t. Suppose
a, b, c, e, g ∈ Q[w, t] satisfy identically

* Type II: Q + e = 4abc and e·g = a + b, or
* Type I: e·Q + 1 = 4abc and e·g = a + b,

with a + b ≠ 0 (positivity). This covers witnesses given by polynomials in a representation v = v₀ + L·w of n = Q(v)
on a residue class; finitely many classes are handled the same way. Integer-valued divisibility on a Zariski-dense set
forces g ∈ Q[w, t]: restrict to generic lines, where an integer-valued rational function in one variable is a
polynomial.

**Theorem A.** If Q₂ is not a constant times a product of two rational linear forms (true for every definite or
semidefinite Q₂ of rank ≥ 2, every Q₂ of rank ≥ 3, and every anisotropic binary Q₂), then a, b, c, e, g are
polynomials in Q(w) alone. So the family is f(Q(w)) for a one-variable family f, which gives witnesses exactly on
residue classes of n = Q(w). Hence it is covered by `no_poly_of_unit_square` and `infinite_primes_not_covered` (Lean):
finitely many such families miss infinitely many hard primes.

*Proof (Type II, degrees).* Let D = deg(abc). If D ≥ 3, the top part of 4abc must cancel against e, so deg e = D. But
deg e ≤ deg(a + b) ≤ max(deg a, deg b) ≤ D, so two of a, b, c are constant, the third (say a) has degree D, and g is
constant. Then Q = a(4bc − 1/g) − b/g, so a is a polynomial in Q. If D = 2 and one factor is quadratic with the others
constant, either g is constant (same conclusion), e is constant (a = (Q + e)/(4bc)), or deg g = deg e = 1. In the
last case Q₂ ∝ top(g)·top(e), a product of two linear forms, which is excluded. If D = 2 with two linear factors, then
deg e ≤ 1 (since e | a + b) and Q₂ ∝ product of two linear forms, excluded. If D ≤ 1, Q₂ = −top(e) with deg e = 2 > deg(a + b),
which is impossible.

*Proof (Type I, units).* Reducing mod Q gives 4abc ≡ 1 in A = Q[w, t]/(Q). Since Q₂ is irreducible over Q,
gr A = Q[w, t]/(Q₂) is a domain, so degree is additive in A and the units of A are the constants. Hence
a = α + Q·a₁, b = β + Q·b₁, c = γ + Q·c₁ with constants α, β, γ satisfying 4αβγ = 1, and e = (4abc − 1)/Q. Since
e | a + b forces deg e = deg(abc) − 2 ≤ max(deg a, deg b), at most two of a, b, c are nonconstant, and the two smaller
degrees sum to ≤ 2. Every nonconstant one has degree ≥ 2, so either one of a, b, c is nonconstant, or two are and the
smaller has degree exactly 2, i.e. it is β + b₁Q with b₁ a constant. In each case e | a + b with deg e = deg a forces
a + b = g·e with g constant. Solving the identity then expresses the remaining factor as a rational function of Q,
which is a polynomial in Q because Q is nonconstant. (If only c is nonconstant, e divides the constant a + b, so
c = (eQ + 1)/(4ab).) ∎

**Why the split case is different.** For Q₂ = 4w₁w₂ the units w₁, w₂ of Q[w]/(Q − n) exist, and the factorisation
families do too: n = 4w₁w₂ − w₁ − w₂ gives a Type II witness with e = a + b for every value. This is
m·p + 1 = (4km − 1)(em − 1). So the solution set of ES is governed by split tori. A definite (or any non-split) form
has a coordinate ring with no nonconstant units, which is exactly why it cannot produce a factorisation.

**Scope.** Theorem A covers algebraic (polynomial or piecewise-polynomial) maps from representations to witnesses, with
any number of extra parameters. It does not cover maps using gcds, floor functions or searches. §§3–5 address those
heuristically and numerically.

## 3. Norm forms of Q(√−e): the representation selects the failure set [paper + computed]

For e ≡ 3 (mod 4) squarefree and N coprime to e: N is primitively represented by a form of discriminant −e ⟺ −e is a
square mod 4N ⟺ every prime q | N splits in Q(√−e) ⟹ (q/p) = (−e/q) = 1 for all q | N (CORE §7, reciprocity lemma of
Briefs 82/83). That is obstruction R, which kills every C(T, e, a). The divisors produced by such a representation are
norms, hence squares mod e, and −1 is not a square mod e. So the natural definite forms attached to the shifted
numbers give exactly the wrong divisors. For discriminants −D with e ∤ D, norms carry no constraint mod e, but also
no selection: when all prime factors of N split, every rational divisor of N is an ideal norm, so the quadratic
structure adds nothing.

Check (`qforms-data/rcheck.py`, `rcheck-1e7.txt`): all hard p < 10⁷ (20,513), e ∈ {11, 19, 43, 67}. p + e is
primitively u² + e·v² for 6,221 / 6,056 / 5,940 / 4,845 of them, and none of these has a divisor of (p + e)/4 that is
≡ −1 (mod e) **[computed]**.

## 4. Geometry: the ES surface is split; the definite object goes solution → form [paper + lit + computed]

* **Conic bundles are split [paper].** Projectively S_p: 4xyz = pw(xy + yz + zx), which is the Cayley cubic
  1/x + 1/y + 1/z + 1/X₄ = 0 with X₄ = −pw/4 (lit: Bright–Loughran §2). Its nodes are the four coordinate points, and
  its 9 lines are the 6 edges {x_i = x_j = 0} and {x + y = z + X₄ = 0} with permutations, all over Q. Conic fibrations
  of a cubic surface come from pencils of planes through a line. Through an edge, the residual conic is
  (4c − p)yz = pc·w(y + z), a split hyperbola with rational asymptotic points. Through x + y = z + X₄ = 0, the residual
  conic is xy + λzX₄ = 0, meeting the boundary in the 4 rational points (0, λX₄, 0, X₄), (0, λz, z, 0),
  (λX₄, 0, 0, X₄), (λz, 0, z, 0). So every fibre is P¹ minus rational points: a divisor / S-unit problem, never the
  norm form of an imaginary quadratic field. No definite binary form arises from the geometry of S_p itself.
* **The definite quaternion algebra of a solution [computed; consistent with lit].** For every positive solution,
  (−xz, −yz)_q = −1 exactly at q = p and at ∞, so (−xz, −yz) ≅ B_{p,∞}. Equivalently, the positive-definite ternary
  xX² + yY² + zZ² is anisotropic exactly at p and ∞. This is the evaluation of Bright–Loughran's generator
  (−u₁/u₃, −u₂/u₃). Check (`hilbert_check.py`): 3,759 solutions, all primes < 600, 0 exceptions. Consequence: an ES
  solution is an orthogonal Q-basis of the trace-zero part of B_{p,∞}, whose norms (xz, yz, xyz²) satisfy the extra
  cubic 4xyz = p(xy + yz + zx). Reversing this means starting from B_{p,∞} (maximal orders, Gross lattices,
  discriminant p², the positive-definite ternaries attached to p) and producing such a basis with integral x, y, z.
  The quaternion condition is automatic once the cubic holds (it is local and always satisfied: no BM obstruction),
  and Duke–Schulze-Pillot only gives existence of representations, which is the part that is never in doubt. The
  integrality of the cubic is untouched. Not a lever [paper, assessment].

## 5. Numerical test of the invariants a definite form can see [computed-bounded]

`qforms-data/qtest.c` (all 179,468 hard p < 10⁸, 4.5 s) and `stats.py`, output in `stats-1e8.txt`, test three
invariants.

1. **Gaussian representation** p = a² + b². Every e ≡ 3 (mod 4) prime is inert in Z[i], and the class of π = a + bi in
   F_{e²}^× beyond its norm (mod units and conjugation) is g_e = (ab)² mod e. W(p, e) vs g_e, stratified by p mod e,
   gives these G-tests: e = 11: p = 0.99; 19: 0.42; 23: 0.67; 31: 0.66; 43: 0.99; 47: 0.63; 59: 0.996; 67: 0.041.
2. **Quartic character / class group.** For p ≡ 1 (mod 8): (2/p)₄ = 1 ⟺ p = x² + 64y², and 8 | h(−4p) ⟺ p = x² + 32y²
   (Barrucand–Cohn; ternary representation numbers r₃(p) = 12h(−4p) carry exactly this kind of data). Against least e:
   p = 0.26 and 0.49. Against W(p, e) for e = 11, 19, 23, 31, given p mod e: p = 0.22–0.89.
3. **Control.** W(p, e) against p mod e gives G = 16,563–28,612 (p ≈ 0), as expected from admissibility.

So the per-p data a definite form supplies (genus and quartic characters, the Gaussian class mod e, the 2-part of
Cl(Q(√−p))) carry no detectable information about witnesses. Combined with §3, the representation carries information
only through quadratic characters, and those are already fully used (CORE §2, barriers §4).

## 6. Where this sits among the barriers

This adds a row to `barriers.md` §0: **definite quadratic forms / theta series**. They prove per-n representation
theorems. The barrier is that the ES solution set is a split torus, so polynomial constructions collapse to residue
classes (Theorem A), and norm forms select R (§3). What would get past it is a non-algebraic per-p input. That is the
same gap as `barriers.md` §6 ("control of divisors of p + e in (Z/e)^× for one p"). Definite forms see characters of
order ≤ 2 (genus), class groups of Q(√−Dn) and, through Gaussian or Eisenstein representations, quartic or cubic
characters. None of these is the class of a divisor of p + e mod e.

## Files

`qforms-data/`: `hilbert_check.py` (§4), `rcheck.py` + `rcheck-1e7.txt` (§3), `qtest.c` + `stats.py` +
`stats-1e8.txt` (§5). `hard-1e8.tsv` (per-prime table, 179,468 rows) is not committed (≈ 11 MB); regenerate with
`gcc -O3 -o qtest qtest.c -lm && ./qtest 100000000 > hard-1e8.tsv` (5 s).
