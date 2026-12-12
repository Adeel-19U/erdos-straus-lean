# ξ₅ and types B, ad at every level: the Pell orbits

Brief 11, branch `delegate/xi5-pell`. Builds on `notes/xi5-all-levels.md`, which is copied onto this
branch from `delegate/xi5-all-levels` at 54a3555, and on `notes/frontier-theory.md` (branch
`delegate/frontier-theory`, 3b22896). The notation is the same: ξ(u) is u in Z₁₇ and 1 at every other
prime, ξ₅ = ξ(5) and ξ₇ = ξ(7), P = 17^j, and "level j" means v₁₇(m) = j. τ is the integer target 5 or 7.

Labels:

* **[Lean]**: proved in Lean.
* **[paper]**: proved here and not machine-checked.
* **[computed]**: an exhaustive computation. It is complete relative to the [paper] lemmas named next to it.
* **[computed, bounded]**: evidence only.
* **[literature]**: a published theorem that is cited here but was not checked.
* **[heuristic]**: not a proof.

## 0. Answer, in short

Question (a) is **still open**. I have no proof that ξ₅ lies in no type-B or type-ad class, and I found no
counterexample. What is new:

1. **I3 with 17 | f is empty at every level** [Lean + paper]. The I3 parity rule in
   `optimality/Optimality/Parity.lean` (on main) says p ∤ f for a near-square. Directly: a type-B centre is
   always a non-residue mod 17 (§1.2), but the I3B condition u² ≡ −4a²d needs a residue. So type B only has
   the targets τ and τ⁻¹ (§1.2).
2. **Type B, organised by k = drs** [paper]. Lemma 3.1 shows that the type-B data with centre τ are exactly
   the positive solutions of A² − (4k − τ − 1)AW + τW² = −rs with r | A + W and s | A + τW, where k = drs
   and P = (A + τW)/s. For τ = 5, k ≥ 4 (and τ = 7, k ≥ 5), A/W is a continued-fraction convergent of a
   fixed quadratic irrational θ_k (Lemma 3.2). Smaller k gives no 17-power.
3. **Type B, bounded k, all levels up to a huge bound** [computed]:
   * no type-B class with drs ≤ 10⁸ contains ξ₅ or ξ₇ at any level j ≤ 22 (§3.3);
   * for drs ≤ 200 (≤ 572 for ξ₅), none at any level j ≤ 10⁴⁷ (§5). Every orbit there either has v₁₇(P) ≤ 22 throughout
     (rigorous for all levels), or has a 17-adic zero. For the second kind, levels up to the stated bound are
     excluded by 17-adic digits plus growth. Finiteness for each orbit at all levels is Baker–Yu type
     [literature].
4. **Type ad, reduced to (d₁, s) with every a₁ at once** [paper]. Lemma 4.1: with G = gcd(X, Y), the reduced
   pair (u, v) satisfies M = 4κuv − (u + τv)² > 0, where κ = 17d₁s². Here M divides
   L = 17s²(68d₁s² + (τ−1)²), and u + τv = s″·17^i with s″ | s. Then κ((κ − τ)(u + τv)² − τM) must be a
   square. a₁ drops out as a free parameter; it is read off at the end.
5. **Type ad, small invariants** [computed]: no type-ad class with d₁ ≤ 200 and s ≤ 100 (every a₁) contains
   ξ₅ or ξ₇ at any level j ≤ 40 − v₁₇(s) (§4.3).
6. **Route 1 (congruence obstructions) fails, and why** [computed + paper]:
   * The prime p = 7909457 is ≡ 17 (mod 280), and 5 is a level-1 type-B centre mod p. For τ = 7, the
     prime 4478281657 ≡ 17 (mod 280) does the same. So no argument that uses only "17 is a prime ≡ 17 mod
     280", congruences and quadratic reciprocity can exclude type B (§2.1).
   * Inside 17, some type-B orbits approach P = 0 17-adically. On them, the terms with 17²⁰ | P still meet
     17^j mod N′ for every N′ ≤ 200 prime to 17 (§2.2). So no obstruction exists modulo 17²⁰·N′.
   * For type ad, no transfer prime was found: none of the 338 primes p ≡ 17 (mod 280) below 4·10⁵ has 5
     or 7 as a level-2 type-ad centre (§4.4). Route 1 is therefore not refuted for type ad; it is the one
     open lead.
7. **Route 2 (descent)** [paper]. The Vieta / continued-fraction descent reduces each fixed k to finitely
   many orbits, but it does not preserve the power of 17 (§3.2, §5). Also P ≤ τA² + (τ+1)A + τ in every
   type-B solution (Lemma 3.4), so A ≥ √(P/τ) − 1. The proof uses the same "eliminate the modulus" step as
   type ab, but here k is not bounded.

The conjecture itself is untouched, and nothing here is in Lean except item 1's parity rule.

## 1. Setting and two reductions

### 1.1 Data

Type B (frontier-theory §5.1; xi5-all-levels §4.1):

* a, d, g ≥ 1 with g | 4a²d + 1, 17 ∤ g, 4ad | gP + 1, and w = (gP + 1)/(4ad);
* the centre is −4a²d ≡ −a/w (mod P); the reflection a ↔ w inverts it;
* for I3 with 17 | f, the centres are the u with u² ≡ −4a²d.

Type ad, with δ = 1 (enough, by xi5-all-levels Lemmas 2.2–2.3):

* Q = 17^(2j−1), and 4d₁xy = Q + D, x + y = a₁D, 17 ∤ a₁d₁;
* the centres are −x/y and −y/x (mod P).

### 1.2 Type-B centres are non-residues; I3B is empty [paper; the I3 rule is Lean]

Let d = 2^t d′ with d′ odd. Since 4a²d ≡ −1 (mod g), (−d/g) = 1. Since gP ≡ −1 (mod 4) and P ≡ 1 (mod 4),
g ≡ 3 (mod 4). The same computation as xi5-all-levels Lemma 2.3 gives:

* (−1/g) = −1;
* (2/g) = 1 if t ≥ 1 (then 8 | gP + 1 and g ≡ 7 mod 8);
* (d′/g) = (g/d′)(−1/d′) = (−P/d′)(−1/d′) = (17/d′)^j = (d′/17)^j.

So (d/17)^j = −1: j is odd and d is a non-residue. Then the centre −4a²d has Legendre symbol (−d/17) = −1.
A residue τ² can never be a type-B centre. So I3 with 17 | f never contains a point ξ(u). This is also the
"p ∤ f" half of the I3 parity rule, which is in Lean (`Parity.lean`, NearSquare form). All 152 type-B
parameter sets at level 3 have an II2/II3B/I2B centre; none is I3B [computed].

From here on, type B means the targets τ and τ⁻¹. τ⁻¹ is τ with a and w exchanged, so the data are an
unordered pair {a, w} = {A, W} with **P | A + τW**.

## 2. Route 1: congruence obstructions

### 2.1 The transfer argument [paper + computed]

A congruence obstruction in the brief's sense is a modulus N such that every solution of the type-B
system (the conic of §3 with its divisibility conditions, any P) has P ≢ 17^j (mod N). The same goes for
anything proved from congruences plus quadratic reciprocity, where 17 enters only through "17 is prime"
and 17 mod N.

Such an argument applies verbatim to any prime p ≡ 17 (mod N), at level 1. To cover the symbols (−1/·),
(2/·), (5/·) and (7/·) that such arguments use, take N = 280·N₀. Lemma 2.3 of xi5-all-levels is an
example: it uses only p ≡ 1 (mod 4), (2/p) = 1 and the target. The type-B search of §3 lists every
solution with P prime, P ≤ 10¹⁵, for k ≤ 3·10⁶:

* **τ = 5:** 56 primes. They include all six of the level-1 table (13, 37, 47, 53, 107, 283, so the method
  agrees with `xi_levels`). Exactly one of them is ≡ 17 (mod 280):

  p = 7909457 = 17 + 280·28248, with (A, W, d, g) = (35472, 1574797, 3, 84751).

  Checks: 4AdW = gp + 1, g | A + W, p | A + 5W, and −4A²d ≡ 5 (mod p), so g | 4A²d + 1. `xi_levels B
  7909457 1 5` finds the same class independently. The II2 class is n ≡ −4A²d ≡ 655235236799 (mod
  670334390207), which is 5 mod p and 1 mod g.
* **τ = 7:** 52 primes; p = 4478281657 ≡ 17 (mod 280), with (A, W, d, g) =
  (8825670027, 18699041, 15, 2211092267). Same checks.

So an obstruction for type B, if there is one, must use more about 17 than its residue mod 280: its size,
or higher power residues. [paper for the logic; computed for the two primes]

Remarks [computed, bounded]:

* Hit primes are sparse, about 4–5 per decade up to 10¹⁵.
* Primes ≡ 1 (mod 8) are under-represented: 6 of 56 for τ = 5 and 3 of 52 for τ = 7. That is a bias, not an
  obstruction.
* The type-ad analogue at level 2 is in §4.4.

### 2.2 Inside 17: orbits that approach P = 0 17-adically [paper + computed]

On the conic (B3) of §3, P ≡ 0 (mod 17) means A ≡ −τW. Then (B3) gives 4kτW² ≡ −rs, i.e.
W² ≡ −1/(4τd) (mod 17). This is solvable exactly when (d/17) = −1, as §1.2 requires.

* If d is a residue, v₁₇(P) = 0 on the whole conic, and that conic is excluded at every level.
* If d is a non-residue, the conic has the 17-adic points (A, W) = (−τw₀, w₀) with w₀² = −1/(4τd), where
  P = 0. An orbit (§5) whose 17-adic closure contains one of them has v₁₇(P_n) unbounded.

Such orbits exist. For τ = 5 they occur at k = 18, 21, 28, 30, …; §5 counts them. On them, no modulus
17^K excludes anything.

Mixed moduli N = 17^K·N′. `xi_bresidues.py` takes such orbits at K = 20 and samples 1500 terms of the
subsequence with 17²⁰ | P.

* τ = 5, k ∈ {18, 21, 28, 30, 165, 195, 210}: for **every** N′ ≤ 200 prime to 17, some sampled P has
  P ≡ 17^j (mod N′) for some j ≥ 20.
* τ = 7: the same holds with the first eight values of k that have a zero.

[computed]

One near-miss shows why such samples must be wide. Using only k ≤ 200, the classes with 17^K | P never met
17^j mod 144 (`mod72.py`; 402 classes). The first class that does is k = 210 (d = 6, r = 35, s = 1),
with P ≡ 17 (mod 144).

**Conclusion of route 1.** No congruence obstruction exists:

* modulo 17^K·N′ for K ≤ 20 and any N′ ≤ 200 prime to 17;
* for any argument that sees 17 only through its residue mod 280 and its primality (§2.1).

The 17-adic part fails because some orbits accumulate at P = 0. The prime-to-17 part fails because the
terms near that zero still spread over the residues mod N′.

## 3. Type B by the invariant k = drs

### 3.1 The equation [paper]

**Lemma 3.1.** Let τ ≥ 2 be an integer and P ≥ 2.

(i) Take type-B data with P | A + τW. Put r = (A+W)/g, s = (A+τW)/P and k = drs. Then

  **A² − (4k − τ − 1)AW + τW² = −rs.**  (B3)

(ii) Conversely, suppose A, W, d, r, s ≥ 1 satisfy (B3) with k = drs, r | A + W and s | A + τW. Put
g = (A+W)/r and P = (A+τW)/s. Then 4dAW = gP + 1, g | 4A²d + 1, g | 4W²d + 1, and −4A²d ≡ τ (mod P).
For P = 17^j and τ ∈ {5, 7}, also 17 ∤ g.

*Proof.* (B3) ⇔ (A+W)(A+τW) = 4kAW − rs ⇔ rg·sP = 4drs·AW − rs ⇔ gP + 1 = 4dAW.

* From 4dA(A+W) = 4dA² + gP + 1 we get 4dA² + 1 = g(4dAr − P). Likewise for W.
* Mod P: 4dAW ≡ 1 and A ≡ −τW, so −4dA² ≡ 4dAW·τ ≡ τ.
* g | 4A²d + 1 ≡ 1 − τ (mod P) gives gcd(g, P) | τ − 1, which is prime to 17. ∎

This is (B3) of xi5-all-levels §4.1 with ν = 1, λ = τ, and with the converse added.

**Lemma 3.2 (convergents).** Let T = 4k − τ − 1 and Δ = T² − 4τ.

* If T > 0, Δ > 0 is not a square and 2k + 1/2 < √Δ, then in every solution of (B3) with A, W > 0 we have
  (A, W) = e(x, y) with gcd(x, y) = 1, e² | rs, and x/y a convergent of θ₊ = (T + √Δ)/2 or of
  θ₋ = (T − √Δ)/2.
* For τ = 5 this covers every k ≥ 4, and for τ = 7 every k ≥ 5.
* For smaller k there is no solution with P a power of 17.

*Proof.* f(x, y) = x² − Txy + τy² = (x − θ₊y)(x − θ₋y), and |f(x, y)| = rs/e² ≤ k. Say x/y is closer to θ₁ (one
of the roots), and put δ = |x/y − θ₁|. Then |x/y − θ₂| ≥ √Δ − δ and δ ≤ √Δ/2. So δ(√Δ − δ) ≤ k/y².

If δ ≥ 1/(2y²), monotonicity on [0, √Δ/2] gives k ≥ (√Δ − 1/(2y²))/2 ≥ (√Δ − 1/2)/2, which is false.
So δ < 1/(2y²), and Legendre's theorem makes x/y a convergent.

For τ = 5 the inequality reduces to 12k² − 50k + 63/4 > 0, i.e. k ≥ 4. For τ = 7 it reduces to
12k² − 66k + 143/4 > 0, i.e. k ≥ 5.

Small k:

* τ = 5: for k = 1, 2, Δ < 0 and f > 0. For k = 3, f = (A − W)(A − 5W) = −rs with rs ∈ {1, 3}. This gives
  (A, W) ∈ {(2, 1), (4, 1)} and P ∈ {7, 9, 3}.
* τ = 7: for k ≤ 3, f > 0. For k = 4, f = (A − W)(A − 7W) = −rs with rs | 4. That has no integer
  solution. ∎

### 3.2 What descent does [paper]

Fix k. Lemma 3.2 turns the Vieta descent into the continued fraction of θ±, which is eventually periodic.
Every solution lies in one of finitely many orbit classes: a position c modulo twice the period, plus a
choice of e, d, r, s. Along a class, (A, W) is multiplied by a fixed integer matrix B (a power of the
fundamental automorph). So P is a non-degenerate binary recurrence, growing like λⁿ.

The fundamental solutions are the convergents in the first period; their size is bounded in terms of k.
The power-of-17 condition is not preserved by the moves. Along a class v₁₇(P_n) behaves like
v₁₇(n − n*) + c (§5) for a 17-adic number n*, so descent cannot carry "P = 17^j" to a smaller solution.
This is the honest reason route 2 stops: P is not an invariant, and k is.

### 3.3 Search by k [computed, relying on Lemmas 3.1–3.2]

`xi_bconv.c` enumerates, for each k, all convergents of θ± with e(x + τy) ≤ k·17^J. It then checks every
e, d, r, s with e²|f(x, y)| = rs = k/d and the divisibility conditions, and tests whether P is a power of
17. The arithmetic is 128-bit; f is computed mod 2^128, which is exact because |f| ≤ k. Every solution
found is re-checked as 4dAW = gP + 1. P ≤ 17^J implies A + τW ≤ sP ≤ k·17^J, so the search is complete
for P ≤ 17^J.

**Result.** For τ = 5 and τ = 7, every k ≤ 10⁸ and J = 22: no solution has P = 17^j.

| τ | convergents | solutions of the system (any P) | v₁₇(P) = 0 / 1 / 2 | run time |
|---|---|---|---|---|
| 5 | 3.36·10⁹ | 1270 | 1232 / 37 / 1 | 92 s |
| 7 | 3.86·10⁹ | 2045 | 1980 / 62 / 3 | 106 s |

With xi5-all-levels this gives, for type B: ξ₅ and ξ₇ (and their inverses) lie in no type-B class with
v₁₇(m) ≤ 13, nor with drs ≤ 10⁸ and v₁₇(m) ≤ 22.

**Cross-checks** [computed]:

* PMAX mode (P any prime ≤ 400, k ≤ 2·10⁵) gives exactly the level-1 type-B primes of xi5-all-levels
  §4.2: {13, 37, 47, 53, 107, 283} for τ = 5 and {11, 13, 23, 173, 179, 239, 331, 349} for τ = 7. The
  largest k needed is 45.
* For p = 17, levels 1–6, and 25 integer targets τ ∈ {3, 5, 6, 7, 10, …, 56} (non-residues), the
  search agrees with `xi_levels B` on 23 targets.
* The other two (τ = 11, 23) disagree only through small k outside Lemma 3.2's range. A brute force for
  those k (`bsmall.py`, Nagell bound) recovers the missing level-1 hits.
* For τ = 5 and 7 no k is outside the range.

### 3.4 Eliminating the modulus, as for type ab [paper]

For type-B data with P | A + τW, put t = (4dA² + τ)/P. This is an integer, and t = 4dAs − τg. Put
e = rt − A. Then

  **sP·e = τA² + eA + τrs, with e ≥ 1**, hence **P ≤ τA² + (τ+1)A + τ**.

*Proof.*

* τg = 4dAs − t and rg = A + W = ((τ−1)A + sP)/τ, so r(4dAs − t) = (τ−1)A + sP.
* Substituting 4dA = (tP − τ)/A gives sP(rt − A) = (τ−1)A² + rtA + τrs. The right side is positive, so
  e ≥ 1.
* Then P = τA²/(se) + A/s + τr/e. Finally r = (A + e)/t ≤ A + e. ∎

This is the analogue of (★) in xi5-all-levels §3.2. There, every variable is bounded once the modulus is
gone. Here, A is bounded below in terms of P, but nothing bounds A, r, s from above. The relation
k ≈ τ(A + e)/(4e) shows that k ranges up to about τP/16. So it does not close the case. It was checked on
all 152 level-3 parameter sets [computed].

## 4. Type ad by the invariants (d₁, s)

### 4.1 Reduction [paper]

**Lemma 4.1.** Take type-ad data (δ = 1) at level j with target τ: X + τY = sP, {X, Y} = {x, y}. Put
G = gcd(X, Y), X = Gu and Y = Gv. Put κ = 17d₁s² and M = 4κuv − (u + τv)². Then:

1. 17a₁d₁s²·4XY − 17s²(X + Y) = a₁(X + τY)², and G·a₁·M = 17s²(u + v). In particular M > 0.
2. gcd(M, u + v) divides 68d₁s² + (τ−1)², so **M divides L = 17s²(68d₁s² + (τ−1)²)**.
3. u + τv divides s·17^j, so u + τv = s″·17^i with s″ | s.
4. v = (κY₀ ± z)/(2κτ) with Y₀ = u + τv and z² = κ((κ − τ)Y₀² − τM).
5. a₁ = 17s s″(u+v)/(M·17^(j−i)), and j − i is forced by 17 ∤ a₁.

Conversely, the data are recovered: D = (X+Y)/a₁ and 4d₁XY = Q + D, with Q = (X+τY)²/(17s²).

*Proof.*

1. Q = P²/17 = (X + τY)²/(17s²). Substitute into 4d₁XY − (X+Y)/a₁ = Q and clear denominators. Divide by
   G²; the right side is positive.
2. Mod u + v, u ≡ −v, so M ≡ −(68d₁s² + (τ−1)²)v². Also gcd(v, u+v) = 1. And M | 17s²(u+v) by 1.
3. G(u + τv) = s·17^j.
4. Substitute u = Y₀ − τv into M = 4κuv − Y₀².
5. Solve 1 for a₁. ∎

So for fixed (d₁, s) the search is finite at each level: a choice of M | L, s″ | s and i, then one square
test. a₁ is no longer a parameter. Every type-ad class (any a₁, d₁, s) at level j has its invariants
(d₁, s) and i ≤ j + v₁₇(s).

The residual equation is again Pell-type: z² − κ(κ−τ)Y₀² = −κτM with Y₀ = s″·17^i. For fixed (d₁, s, M),
the solutions lie on finitely many orbits, as in type B.

### 4.2 Why the brief's (a₁, d₁, s) are not the right invariants

Along one Pell orbit of (u, v), a₁ = 17ss″(u+v)/(M·17^(j−i)) changes. The conic of the brief,
a₁(x + τy)² = 17s²(4a₁d₁xy − x − y), is the δ = 1 identity. It holds on every level-3 parameter set with
δ = 1 [computed, `verify_ids.py`], but it does not fix a₁. (d₁, s, M) are the invariants.

### 4.3 Search [computed, relying on Lemma 4.1 and xi5-all-levels Lemmas 2.2–2.3]

`xi_adpell.py p τ D₁ S I` runs every d₁ ≤ D₁ (17 ∤ d₁), s ≤ S, M | L, s″ | s and i ≤ I. It re-checks every
hit from the definitions (fh = 4a²d + 1 form: 4d₁XY = Q + D, X + Y = a₁D).

**Result.** For τ = 5 and τ = 7, with d₁ ≤ 200, s ≤ 100 and I = 40: no hit.

* Only 12 (τ = 5) and 6 (τ = 7) conic points occur in the whole range.
* So ξ₅ and ξ₇ lie in no type-ad class with d₁ ≤ 200 and s ≤ 100 (any a₁) at any level
  j ≤ 40 − v₁₇(s).
* Run time: 7.5 and 7.9 minutes.

**Cross-checks** [computed]:

* For p = 11 and 23 with τ = 7, it finds exactly the level-1 type-ad parameter sets of `xi_levels`: (x, y) =
  (1, 3), (1, 4) at 11 and (2, 3) at 23.
* For p = 17, 20 integer targets and levels 1–6, it agrees with `xi_levels ad` (AL = j − 1) on every hit
  with d₁, s ≤ 40 (`cross_ad.py`; 9 hits, no extra, none missing).

### 4.4 Transfer for type ad: no transfer prime found [computed, bounded]

`xi_levels ad p 2 5 7` with AL = 1 was run for each of the 338 primes p ≡ 17 (mod 280) with
17 < p < 400000. AL = 1 means δ = 1, level 2, the first level that is not bounded the way type ab is.
**No hit, for either target.** At level 1, type ad is bounded like type ab (α = 0 makes every variable
bounded), so a level-1 transfer prime is not expected.

So route 1 is *not* refuted for type ad by the transfer argument; only the bounded searches of §4.3 and
xi5-all-levels (levels ≤ 9) stand. This is the one place where a congruence-plus-reciprocity obstruction
could still exist. A search for one would start from Lemma 4.1:
z² = κ((κ−τ)s″²17^(2i) − τM) with κ = 17d₁s², and M | 17s²(68d₁s² + (τ−1)²).

## 5. Type B: every orbit for k ≤ 200, at all levels up to 10⁴⁷

`xi_borbits.py` splits, for each k, the convergents of θ± into orbit classes. A class is a position c
modulo L₂ (twice the period) and e, d, r, s. Along a class, n = c + L₂(c₂ + ρu), where c₂ ranges over the
residues mod ρ = ord(B mod rs) at which r | A + W and s | A + τW. For each class it then works out the
sets

  Z_K = {u mod ω·17^(K−1) : 17^K | P(u)},  K = 1, 2, …, 40,

by 17-adic lifting.

* **Bounded classes.** If Z_K = ∅ for some K ≤ 23, then v₁₇(P) ≤ 22 on the class. Every level is then
  excluded by §3.3, which covers j ≤ 22 for k ≤ 10⁸.
* **Classes with a 17-adic zero.** Otherwise Z_K ≠ ∅ up to K = 40. Convergent denominators give
  P ≥ φ^(n−1)/s. A solution P = 17^j with j ≥ 23 has u in some class of Z_j. The program checks, level by
  level up to 40, that the least representative already gives P > 17^j. Nested classes only grow, so this
  bound covers every level up to J_cert = ((n_min − 1)·log φ − log s)/log 17, with n_min taken over
  Z₄₀ [paper for the logic, computed for the numbers].

**Result** [computed]:

| τ | k | orbit classes | bounded (all levels) | 17-adic zero | J_cert (min) |
|---|---|---|---|---|---|
| 5 | 4–200 | 8140 | 7414 (+ the rest have no index meeting r, s) | 402 | 6.2·10⁴⁷ |
| 7 | 5–200 | 6620 | 10420* | 740 | 2.2·10⁴⁷ |

*"Bounded" counts sub-classes c₂, so it can exceed the class count.

An extended run for τ = 5 reached k = 572 before it was stopped: 26472 orbit classes, 3292 of them with a
17-adic zero, J_cert ≥ 6.2·10⁴⁷, no failure. So the statement below holds for τ = 5 with 572 in place of 200.

So **ξ₅ and ξ₇ lie in no type-B class with drs ≤ 200 at any level j ≤ 2·10⁴⁷.** On the classes with a
17-adic zero, P is a non-degenerate binary recurrence. The equation P_n = 17^j then has finitely many,
effectively bounded solutions. That follows from Baker's method in its 17-adic form (Kunrui Yu's lower
bounds for linear forms in p-adic logarithms), in the standard way for u_n = c·p^j [literature]. I did not
compute the explicit constant. With it, the digit computation above would finish these classes at all
levels.

## 6. What is left

What a full proof would still need:

* **type B:** every k > 200, or a uniform argument in k. The data are sparse: only 1270 solutions with
  P ≤ 17²² for k ≤ 10⁸. Sparseness is not a proof.
* **type ad:** every (d₁, s) outside the box at levels above 9.
* **both:** the classes with 17-adic zeros at levels beyond the computed bounds; Yu's theorem handles
  each class separately.

Route 1 cannot do this (§2), and route 2 reduces each invariant to finitely many binary recurrences (§3.2,
§4.1) but not the infinitely many invariants.

[heuristic] The 17-adic zero classes are where a counterexample would live: there v₁₇(P) is unbounded. For
k ≤ 200 they need P ≈ φ^(17^K)-sized indices to reach 17^K, so a hit at level j would need the 17-adic
digits of n* to vanish for about j − log j places. That is the same "probability 10⁻⁶"-type estimate as
xi5-all-levels §8.

## 7. How to check

```
git fetch origin delegate/xi5-pell && git checkout delegate/xi5-pell
cd scripts/analysis
pip install --break-system-packages gmpy2 sympy
gcc -O2 -o /tmp/xbc xi_bconv.c -lm
/tmp/xbc 17 5 1 100000000 22; /tmp/xbc 17 7 1 100000000 22        # §3.3 (about 100 s each)
PMAX=400 /tmp/xbc 2 5 4 200000 1 | grep PRIME                       # §3.3 cross-check (level-1 primes)
PMAX=1000000000000000 /tmp/xbc 2 5 1 3000000 1 | grep 'P=7909457 '  # §2.1 transfer prime
python3 xi_adpell.py 17 5 200 100 40; python3 xi_adpell.py 17 7 200 100 40   # §4.3 (8 min each)
python3 cross_ad.py                                                  # §4.3 cross-check (1 min)
python3 xi_borbits.py 17 5 4 200 40; python3 xi_borbits.py 17 7 5 200 40     # §5 (about 1 min each)
python3 xi_bresidues.py 17 5 20 200 400 18,21,28,30                  # §2.2
python3 verify_ids.py hits3.txt                                      # identities on the level-3 centres
```

`hits3.txt` is produced by `collect.py 3 scan3.txt hits3.txt` from `xi_levels scan 17 3 > scan3.txt`.
Everything is single-threaded and uses a few MB of memory.
