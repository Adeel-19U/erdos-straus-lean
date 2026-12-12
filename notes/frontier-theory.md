# The frontier of the covering method: is the limit exactly the squares of units?

Question. Call a primitive residue class *covered* if it is a finite union of classes that are
solvable by polynomials (Elsholtz–Tao 2013, Prop. 1.9). Squares of units are never covered
(`optimality/`). Is every other primitive class covered? Equivalently, in profinite terms (§1):
does every point of Ẑ^× that is a non-square at some prime lie in some family class?

Labels used below.

* **[Lean]**: proved in Lean in this repository.
* **[paper]**: a proof written out here. It has not been checked in Lean. This is a fourth label,
  on purpose: these arguments are short, but nobody has checked them mechanically.
* **[computed]**: an exhaustive computation. It is only as complete as the [paper] reduction and
  bounds it relies on, which are stated next to it. Each one was cross-checked as described.
* **[computed, bounded]**: a bounded search. Anything it finds is certain: each family class is
  re-checked as an exact polynomial identity (`profinite.verify`). Not finding something is only
  evidence.
* **[heuristic]**: not a proof.

## 0. Answer, in short

Neither (a) nor (b) is settled. The evidence points to (a): the limit of the method is **not**
just the squares of units.

* **The candidate obstruction.** Let ξ₅ be the profinite point that is 5 in Z₁₇ and 1 in Z_ℓ for
  every prime ℓ ≠ 17. It is a non-square only at 17.
  * [computed] ξ₅ lies in no family class whose modulus m has v₁₇(m) ≤ 5. The same holds for ξ₇,
    defined the same way with 7 = 5⁻¹ mod 17.
  * [computed] No family class with 17 ∥ m contains any point that is ≡ 5 or 7 (mod 17) and
    ≡ 1 (mod ℓ^k) at every other prime power ℓ^k ∥ m.
  * [heuristic] ξ₅ lies in no family class at all. So do the points (u at 17, 1 elsewhere) for a
    set of u ∈ Z₁₇ of positive measure (§5.4).
* **A finite consequence.** [computed] The class 2521 mod 14280 (n ≡ 1 mod 840, n ≡ 5 mod 17)
  cannot be written as a finite union of family classes whose moduli all have v₁₇ ≤ 5. In
  particular, no refinement of the kind in `Tree.lean` that uses 17 at most to the fifth power
  will ever empty its lineage. Every reason the tree uses on a primitive class is a family class
  whose modulus divides the tree's modulus [paper]:
  * a Type II witness is II1;
  * a Type I witness (1, a, b, c) is I4 with e = (a + b)/c, since c | a + b for primitive n;
  * the families are kinds 5–10;
  * divisor reasons only cover non-primitive classes. This explains the classes 1801801 mod 2,042,040, 36516481 mod 38,798,760 and
  734894161 mod 892,371,480: each is 1 at every prime of its modulus except 17, and each is listed
  at its level [computed: checked against the listed classes].
* **The 3361 lineage is a different phenomenon.** [computed] All 55 classes of the 892,371,480 tree
  that are non-squares only at 13 and reduce to 3361 mod 10920 lie, on their sub-lift that is 1
  at every prime above 23, in one family class: I2 with (a, c, f) = (154, 1, 2015), modulus
  1,241,240 = 2³·5·7·11·13·31, residue 833281. They survive the tree only because 31 is not in its
  modulus. The "fixed share that survives each new prime" is explained in §4: it depends only on
  the class mod 840·13 and on the new prime.

## 1. Setting

A point ξ = (ξ_ℓ) ∈ Ẑ = ∏ Z_ℓ is *in* the class r mod m when ξ ≡ r (mod m), i.e.
ξ_ℓ ≡ r (mod ℓ^{v_ℓ(m)}) for each ℓ | m. Only primitive points matter here, ξ ∈ Ẑ^×.

* A primitive class C is covered if and only if every point of C ∩ Ẑ^× lies in the union U of
  all family classes. [paper] If C ⊂ U, compactness gives finitely many family classes covering C;
  splitting them to a common modulus, every piece is a subclass of a family class, hence solvable.
  Conversely, let C be covered by solvable classes C_i. For each i, Prop. 1.9 puts the large primes
  of C_i in a finite union F_i of family classes. F_i is closed and open, so if C_i ⊄ F_i, the
  difference contains a whole residue class. That class holds infinitely many primes (Dirichlet),
  which is a contradiction.
* A class that is not a square of a unit mod m is a non-square at some prime ℓ | m, at every point
  it contains. [paper: CRT]

So the question becomes: does U contain every point of Ẑ^× that is a non-square at some prime?
A *near-square at p* is a point that is a unit square in Z_ℓ for every ℓ ≠ p, and a non-square in
Z_p. A near-square at 2, 3, 5 or 7 lies in a class mod 840 outside Mordell's six, which is
covered [Lean: `mordell`]. So p ≥ 11 below, and ξ ≡ 1 (mod 8).

The seven families, with n = ξ (Prop. 1.9):

| | small pair | condition |
|---|---|---|
| I1 | (a, d) | n ≡ −f (mod 4ad), f \| 4a²d + 1 |
| I2 | (a, c) | n ≡ −f (mod 4ac), n ≡ −c/a (mod f), (f, 4ac) = 1 |
| I3 | (c, d) | n ≡ −f (mod 4cd), n² ≡ −4c²d (mod f), (f, 4cd) = 1 |
| I4 | (a, b) | n ≡ −1/e (mod 4ab), e \| a + b, (e, 4ab) = 1 |
| II1 | (a, b) | n ≡ −e (mod 4ab), e \| a + b, (e, 4ab) = 1 |
| II2 | (a, d) | n ≡ −4a²d (mod f), 4ad \| f + 1 |
| II3 | (a, d) | n ≡ −4a²d − e (mod 4ade), (4ad, e) = 1 |

## 2. A family class that contains a near-square at p has p in its modulus

**Lemma A.** Let ξ be a near-square at p and r mod m a family class containing ξ. Then p | m.

*Proof* [paper, from a Lean theorem]. If p ∤ m, then for every ℓ | m the residue ξ mod
ℓ^{v_ℓ(m)} is a unit square. By CRT, r ≡ a² (mod m) for some unit a. `no_poly_of_square`
(`optimality/Optimality/Squares.lean`) [Lean] says such a class is not solvable by polynomials. A
family class is solvable by polynomials (Prop. 1.9, converse part, Section 10 identities), so this
is a contradiction. ∎

## 3. Where the prime p must sit: parity rules

For a near-square ξ at p, write v = v_p.

* **II1 and I4: v(ab) is odd.** [paper] Write a = 2^s a₁ and b = 2^t b₁ with a₁, b₁ odd.
  * Since ξ ≡ 1 (mod 8), e ≡ 3 (mod 4), and e ≡ 7 (mod 8) when ab is even.
  * At each odd q | ab, (−e/q) = (ξ/q). So the Jacobi symbol (−e/a₁b₁) equals ∏_{q | a₁b₁} (ξ/q)^{v_q} = (−1)^{v(ab)}.
  * Reciprocity, with e ≡ 3 (mod 4), gives (−e/a₁) = (a₁/e), and likewise for b₁.
  * From a ≡ −b (mod e): (2/e)^s (a₁/e) = (−1/e)(2/e)^t (b₁/e) = −(2/e)^t (b₁/e). Here (2/e) = 1 if s + t > 0.
  * So (a₁b₁/e) = −1, and therefore (−1)^{v(ab)} = −1.
  * For I4, ξ ≡ −1/e has the same quadratic character as −e at every q | ab, so the same proof applies. ∎
* **II2: v(f) is odd.** [paper]
  * f ≡ −1 (mod 4ad), so f ≡ 3 (mod 4) and (a, f) = (d, f) = 1.
  * (ξ/f) = (−4a²d/f) = (−d/f) = −(d/f).
  * Write d = 2^s d₁. If s > 0, then f ≡ 7 (mod 8). Reciprocity and f ≡ −1 (mod d₁) give (d₁/f) = 1.
  * So (ξ/f) = −1, while (ξ/f) = ∏_{q | f} (ξ/q)^{v_q} = (−1)^{v(f)}. ∎
* **I1: v(d) odd. I2: v(a) + v(c) + v(f) odd. II3: v(d) + v(e) odd. I3: v(d) odd and p ∤ f.**
  [computed, bounded] These are the patterns seen in every family class found on 120 random
  near-square points (`frontier_theory.py parity`). The rules for I1, I2 and II3 should follow
  from the same Jacobi computation; I did not write those proofs out.

## 4. Which residues a family with a new prime can cover, and why a fixed share survives

Fix a near-square class h mod H, with H = 840·p, and a new prime q ∤ H. Define

  K(h, q) = { s mod q a unit square : the point (h at the primes of H, s at q) lies in a family
  class whose modulus is supported on H·q, with v_q = v_p = 1 }.

Such a family class has q in its modulus; otherwise h itself would be covered.

* [paper] When q divides the modulus once, the family condition at q is a congruence that fixes
  ξ mod q. The value is given by the parameters: −f, −e, −4a²d, −c/a, or one of the two roots of
  n² ≡ −4c²d for I3.
* So K(h, q) is the list of those values over the finitely many parameter choices whose modulus is
  supported on H·q. It depends only on h mod H and on q. None of the other components of a parent
  class enter.

Consequences:

* **The fixed share.** At each new prime q, every class above h loses the lifts with s ∈ K(h, q),
  whatever its other components are. On top of that come lifts killed by families that also use
  the parent's other primes. So the surviving share is about 1 − |K(h, q)|/((q − 1)/2), the same
  for all classes above h.
  * [computed, bounded] (`frontier_theory.py kset 3361 13 11 80`, pairs ≤ 3000) for h = 3361 mod 10920:

| q | 11 | 17 | 19 | 23 | 29 | 31 | 37 | 41 | 43 | 47 | 53 | 59 | 61 | 67 | 71 | 73 | 79 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| \|K\| | 3 | 1 | 7 | 2 | 2 | 3 | 3 | 5 | 6 | 3 | 4 | 5 | 2 | 0 | 22 | 3 | 1 |
| (q−1)/2 | 5 | 8 | 9 | 11 | 14 | 15 | 18 | 20 | 21 | 23 | 26 | 29 | 30 | 33 | 35 | 36 | 39 |

  * K(3361, 11) = {1, 3, 5}. The square 4 mod 11 is removed by families that also use 17, 19 or 23.
    The square 9 mod 11 is never removed at the 892,371,480 level. That is why all the uncovered
    lifts there are ≡ 9 (mod 11). It is an artefact of that finite level: §0 shows the same classes
    covered once 31 is allowed.
  * The same experiment over the 55 classes, with moduli supported on the primes ≤ q
    (the `survivors.py` restriction), gives surviving shares 0.790 (q = 29), 0.549 (31) and
    0.723 (37) [computed, bounded]. Each time, a few residues are covered for all 55 classes at
    once: {16, 23} at 29, and {1, 4, 5, 9, 10, 14} at 31.
* **Almost every point is covered.** [heuristic] Under Haar measure, the components at different
  primes are independent. So a random point above h escapes K(h, q) at every q with probability
  ∏_q (1 − |K(h, q)|/((q−1)/2)). The partial sums of |K|/((q−1)/2) in the table keep growing:
  4.0 by q = 79. If they diverge, the uncovered set above h has measure 0. That says nothing about
  whether it is empty. An uncovered point would have to avoid K(h, q) at every q, and also the
  families that use several new primes together. §5 gives the natural candidate.

## 5. The points that are 1 at every prime but p

For u ∈ Z_p^× a non-square, let ξ(u) be the point that is u in Z_p and 1 in Z_ℓ for every
ℓ ≠ p. Note that 1 is a square with no Erdős–Straus solution at all: 4/1 = 1/x + 1/y + 1/z has none.

### 5.1 Reduction [paper]

Let m be a family modulus, P = p^j ∥ m, and m' = m/P. Then ξ(u) ≡ r (mod m) if and only if
r ≡ 1 (mod m') and r ≡ u (mod P). Substituting n = 1 at every prime of m', and n = u at p, into
the seven families gives three parameter types. For each, the *centre* c is a residue mod P;
the family class then contains ξ(u) exactly when u ≡ c (mod P).

* **Type ab** (II1, the case p ∤ f of I2, and I4).
  * Parameters: a = p^α a₁, b = p^{j−α} b₁ with p ∤ a₁b₁, and e = 4a₁b₁k − 1.
  * Conditions: e | a + b and (e, 4ab) = 1.
  * Centre −e (II1, I2) or −1/e (I4).
  * (m' = 4a₁b₁ must divide e + 1, because n = 1 at the primes of m'. For I2 with p ∤ f, the
    condition f | an + c becomes f | a + c, which is II1's form.)
* **Type B** (II2, the case p | e of II3, the case p | f of I2, and the case p | f of I3).
  * Parameters (a, d, g) with p ∤ g, g | 4a²d + 1 and 4ad | gP + 1.
  * Centre −4a²d. For I3, the centres are the u with u² ≡ −4a²d.
  * For I2 with p | f, take (a, d, w) = (c, (gP+1)/(4ac), a); the centre −c/a becomes −4a²d.
* **Type ad** (I1, the case p ∤ e of II3, and the case p ∤ f of I3).
  * Parameters: a = p^α a₁, d = p^{j−α} d₁ with p ∤ a₁d₁, and m' = 4a₁d₁.
  * Condition: f | 4a²d + 1, with f ≡ −1 (mod m').
  * The cofactor h = (4a²d+1)/f also satisfies h ≡ −1 (mod m'). Writing f = m'x − 1 and
    h = m'y − 1, the condition becomes x + y = a₁(4d₁xy − p^{α+j}).
  * Centres −f and −h (≡ −x/y and −y/x mod P).

Symmetry [paper]: the map u ↦ 1/u permutes the centres of each level. II1 ↔ I4, and the
reflections (a ↔ w in type B, x ↔ y in type ad) do the rest. So the uncovered set is closed under
inversion: 7 ≡ 5⁻¹ (mod 17).

### 5.2 Bounds that make each level finite [paper]

* **ab.** Assume X·a₁ ≥ Y·b₁, where X = p^α and Y = p^{j−α}; the other case is symmetric.
  * From e ≤ a + b ≤ 2Xa₁: 4b₁k ≤ 2X + 1.
  * Write c = (a + b)/e. Then a₁ = (c + Yb₁)/(4b₁kc − X).
  * a₁ ≥ 1 gives c ≤ (X + Yb₁)/(4b₁k − 1).
* **B.**
  * w = (gP + 1)/(4ad) satisfies g | a + w, so 4adw ≤ (a + w)P + 1.
  * With m₀ = min(a, w): 4dm₀ ≤ 2P + 1.
  * Then g | 4dm₀² + 1, and max(a, w) = (gP + 1)/(4dm₀).
* **ad.**
  * Assume x ≤ y; record both centres.
  * Then 4d₁x² ≤ p^{α+j} + 2x, and p^{α+j}/(4d₁x) < y ≤ (p^{α+j} + x)/(4d₁x − 1).
  * Equivalently, in the form used by the cross-check: A = a·P divides P²(x + y), and xy ≤ P²/2.

Every parameter set produced is re-checked against the original conditions.

### 5.3 Results

`frontier_tree p J` follows the tree. U_j is the set of non-residues u mod p^j, lifting U_{j−1},
that are not congruent to any centre of level ≤ j. [computed]

**p = 17** (the level-j covered count is among the lifts of U_{j−1}):

| level j | lifts | covered at level j | survive | share surviving |
|---|---|---|---|---|
| 1 (mod 17) | 8 | 6 | 2: {5, 7} | 0.250 |
| 2 (mod 289) | 34 | 8 (type ad) | 26 | 0.765 |
| 3 (mod 4913) | 442 | 46 (16 B, 30 ad) | 396 | 0.896 |
| 4 (mod 83521) | 6732 | 68 (type ad) | 6664 | 0.990 |

At even levels only type ad can occur, as the parity rules of §3 predict: ab and B need odd
v_p. `frontier_point 17 5 5 7`: neither 5 nor 7 is a centre at level 5 [computed]. With levels
1–4 this gives the claim about ξ₅ and ξ₇ in §0.

**Other primes**, levels 1 and 2 (lifts → survivors) [computed]:

| p | 11 | 13 | 19 | 23 | 29 | 31 | 37 | 41 | 43 |
|---|---|---|---|---|---|---|---|---|---|
| level 1 | 5 → 0 | 6 → 0 | 9 → 4 | 11 → 2 | 14 → 6 | 15 → 4 | 18 → 6 | 20 → 14 | 21 → 10 |
| level 2 | | | 76 → 52 | 46 → 30 | 174 → 152 | 124 → 86 | 222 → 198 | 574 → 552 | 430 → 402 |

The level-1 survivors are {2, 3, 10, 13} for p = 19, {5, 14} for 23, {2, 3, 8, 10, 11, 15} for 29,
{3, 6, 21, 26} for 31 and {2, 8, 13, 14, 19, 20} for 37. Each set is closed under u ↦ 1/u. For
p = 11 and 13, every ξ(u) is covered already with p ∥ m. So the obstruction, if real, begins at 17.

Cross-checks:

* Three independent programs agree on every number above that they can all reach:
  * `frontier_tree.c` (the parametrisations of §5.1);
  * `frontier_tree_alt.c` (type ad by divisors of P²(x + y), a different enumeration of type B);
  * `frontier_point.c` (targeted).
  They agree exactly for p = 17 at levels 1–3 and for all the primes above at levels 1–2.
* The bounded search of `profinite.py` works directly from the seven family definitions, without
  the reduction of §5.1. It finds the same level-1 sets for all ten primes. For p = 17 it finds no
  hit on any of the 26 level-2 survivors (pairs ≤ 2000, including pairs carrying 17 and 17²).
* `frontier_point` reports a known level-5 centre as covered, through each of its code paths.

### 5.4 Why the points survive [heuristic]

* **Level j.** In each type, the conditions at the primes of m' are "≡ 1". They force the large
  parameter to divide a small integer (4a²d + 1, or a + b) and to lie in a fixed class modulo the
  small pair. Counting the parameter sets that pass, as one would count a divisor problem,
  suggests polylog(p^j) centres at level j, against φ(p^j)/2 residues to cover. So the measure
  covered at level j would be about polylog(p^j)/p^j, which is summable. For large p this leaves a
  set of u of positive measure. For p = 17, the exact shares above (covered fractions 0.235, 0.104
  and 0.010 at levels 2–4) fit this picture. If the covered fraction keeps falling, about 68% of
  {u ≡ 5, 7 mod 17} is never covered: 0.765 · 0.896 · 0.990 ≈ 0.68.
* **One point.** For the single point ξ₅, the expected number of centres at levels ≥ 6 is tiny on
  the same count. A proof would have to handle every level. For rational u like 5, each type turns
  into Diophantine conditions in which p^j appears linearly. For example, type ad with centre 5
  reduces to m | tP − 4, 5m | KP + 4 and 5p^α a₁m = K(tP − 5) − t, which forces m | K + t. That
  looks like the most promising route to a proof of (a). I have not completed it.

## 6. Status of (a) and (b)

* **(b) "every non-square point is in a family class".** If true, any proof must use moduli
  divisible by 17⁶ for ξ₅ [computed]. The heuristic of §5.4 says it is false. The measure
  heuristic of §4 does not contradict this: it only says that almost every point is covered.
* **(a) "an explicit uncovered point".** ξ₅ is the candidate. What is proved is the finite
  statement: no family class with v₁₇(m) ≤ 5 contains it [computed]. A full proof needs the
  all-level argument sketched in §5.4.
* **Nothing above is proved in Lean**, apart from the square obstruction used in Lemma A. All of
  it concerns the covering method, not the conjecture: ξ₅ is not an integer, and every prime
  n ≤ 10^17 has a solution. The conjecture itself stays open.

## 7. How to check

```
cd scripts/analysis
gcc -O2 -o /tmp/ft frontier_tree.c && /tmp/ft 17 4          # table of §5.3 (about 40 s)
gcc -O2 -o /tmp/fp frontier_point.c && /tmp/fp 17 5 5 7     # level 5 for ξ₅ and ξ₇ (about 5 min)
gcc -O2 -o /tmp/fa frontier_tree_alt.c && /tmp/fa 17 3      # independent cross-check, levels 1-3
for p in 11 13 19 23 29 31 37 41 43; do /tmp/ft $p 2; done
python3 frontier_theory.py t1 11 45 3000                    # bounded level-1 check from the family definitions
python3 frontier_theory.py points 300                       # §0: the listed classes as points
python3 frontier_theory.py kset 3361 13 11 80 3000          # §4: K(3361, q)
python3 frontier_theory.py parity                           # §3: parity patterns
```

`profinite.py` is the exact membership test for points that are given integers at finitely many
primes and a fixed value (or unknown) elsewhere. Each family reduces to a finite check per small
pair, because the large parameter must divide a profinite number whose divisors can be listed.
