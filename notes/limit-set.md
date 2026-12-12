# The set X: what the computations say, and a conjecture

Brief 13 (branch `delegate/limit-set`). X is the set of primitive profinite points that are a
non-square at some prime and lie in no family class (`notes/frontier-theory.md` §1, on branch
`research-notes`). The conjecture itself is untouched by everything here: X consists of profinite
points, and the questions below are about the limits of finite coverings.

Labels:

* **[Lean]**: proved in Lean. *Nothing in this note is.*
* **[paper]**: a proof written out here, not machine-checked.
* **[computed]**: an exhaustive computation, complete relative to the [paper] reductions and bounds it
  names. Every parameter set it uses is re-checked against its defining conditions.
* **[computed, certificate]**: an explicit finite list of family classes, each checked as an exact
  polynomial identity (`profinite.verify`: the Section 10 polynomials satisfy 4xyz = n(xy+yz+zx)
  identically). No search completeness is involved.
* **[computed, bounded]**: a bounded search or sample; evidence only.
* **[heuristic]**: not a proof.

Notation. For a finite set S of primes, the *slice* Σ_S is the set of ξ ∈ Ẑ^× with ξ_ℓ = 1 for every
ℓ ∉ S, and X_S = X ∩ Σ_S. For S = {p, q}, a point of Σ_S is written (u, v): u at p, v at q, 1
elsewhere. Its *level* in a family class r mod m is (v_p(m), v_q(m)). The survivor set Surv_{j,k}(p, q)
is the set of pairs (u mod p^j, v mod q^k), u a non-residue mod p, v a unit, such that no family class
of level ≤ (j, k) contains (u, v). Membership depends only on these residues, so Surv is well defined,
and (u, v) ∈ X_{p,q} iff (u mod p^j, v mod q^k) ∈ Surv_{j,k} for all j, k. For q = 0 this is the
single-prime set U_j(p) of frontier-theory §5.

## 0. Answer, in short

1. **Two-prime points** (part 1; `limit_set.c`) [computed, levels v₁₇ ≤ 3 and v_q ≤ 1, plus v_q ≤ 2
   or 3 where stated].
   * For q = 7, 11, 13, every surviving pair at level (j, 1), j ≤ 3, has v ≡ 1 (mod q). The survivors
     are exactly U_j(17) × {1}: 2, 26, 396.
   * Larger q, and q = 5, let other v survive. At level (1,1), for u = 5 and 7: q = 19 gives
     v ∈ {1, 4, 9, 13, 17} and {1, 3, 13, 16}; q = 41 gives 18 and 23 values. Tables in §3.
   * **Survival is not monotone, in either direction.**
     * At level (1,2), q = 11, the lifts v ≡ 23, 78 (mod 121) of v ≡ 1 are covered for u = 5. Since
       ξ₅ survives, a surviving ξ(u) does not carry all of its "v near 1" relatives.
     * Conversely, (1025, 4 mod 5) survives at level (3,1) although ξ(1025) does not. Further
       examples: (2251, 16) for q = 19 and (192, 2) for q = 23.
   * Yet the surviving share of each new q-lift tends to 1. For q = 11 it is 0.77, then 0.98 (u level
     1) and 0.76, then 0.97 (u level 2). So the v-set of a surviving u looks like a positive-measure
     subset of 1 + 11Z₁₁ [heuristic], not the single point 1.
2. **Single-prime points at p = 19, …, 43** (part 2) [computed, level 3 for all p, level 4 for 19, 23,
   29 and 31]. U_j(p) is non-empty at every level, and the share of surviving non-residues settles
   fast:

   | p | 17 | 19 | 23 | 29 | 31 | 37 | 41 | 43 |
   |---|---|---|---|---|---|---|---|---|
   | share at deepest level | 0.170 | 0.276 | 0.106 | 0.363 | 0.182 | 0.291 | 0.664 | 0.439 |

   Each U_j(p) is closed under u ↦ 1/u, at every level and for every p.
3. **The two-prime survivor sets are not closed under joint inversion** (u, v) ↦ (1/u, 1/v)
   [computed, every pair (p, q) except at a few low levels; checked with an independent search, §3.4].
   The mixed I2 type has only the partial symmetry u ↦ 1/u at the prime of f.
4. **The obstruction is not confined to one prime.** U₁₁ = U₁₃ = ∅: every ξ(u) is covered, by explicit
   classes [computed, certificate]. But the slice {11, 13} has survivors at every level computed: 1,
   15 and 98 pairs at levels (1,1), (2,2) and (3,2), with q-lift shares 0.38 → 0.74 [computed]. The
   reason is a mutual escape: the classes covering ξ(2) at 11 and ξ(2) at 13 (both mod 143) need the
   other component to be ≡ 1, and every survivor is ≡ 2 at both primes.
5. **Conjecture** (§5). Every slice X_S is either empty or of positive Haar measure, and X is not
   contained in the union of the single-prime slices. So the brief's sample description ("1 at every
   prime but p, u in U_p") is not all of X [heuristic, supported by 1–4]. **Easy direction, proved by
   certificate** (Theorem 5.2):
   * every ξ ≡ 1 (mod N₁₁ = 2⁴·3·5·7·13·1069) that is a non-residue at 17 lies in a family class,
     unless ξ₁₇ ≡ 5, 7 (mod 17) and ξ₁₁ ≡ 1 (mod 11) (78 classes);
   * the same with 13 in place of 11 (94 classes, N₁₃ = 2⁴·3·7·11²·19·73·181).
6. **Integers** (part 4). Proposition 6.1 [paper + computed] is a computable criterion. If n ≡ 1
   modulo every prime power ℓ^k ≤ B with ℓ ≠ p, and n mod p^j ∈ U_j(p), then every Type I/II witness
   of n has 4ab ≥ min(B + 1, 4p^{j+1}).
   * It is never violated on the 1,587,581 primes ≤ 10⁹ in Mordell's classes [computed].
   * At that size it is weak: B ≲ log n.
   * The level-1 structure of X is clearly visible in the data. Among primes whose least
     quadratic non-residue is p, those with n mod p ∈ U₁(p) need larger witnesses:
     * median least 4ab: 184 vs 136 (p = 17);
     * 236 vs 152 (p = 19);
     * 332 vs 116 (p = 29).

## 1. Setting

The seven families and the reduction for one prime are those of frontier-theory §1 and §5.1.
X ∪ {unit squares} = Ẑ^× ∖ U is closed, U being open.

**Lemma 1.1** [paper]. Let U_S be the union of the family classes whose modulus is supported on S, and
ξ^S the point that agrees with ξ on S and is 1 elsewhere. Then ξ ∈ U iff ξ^S ∈ U_S for some finite S.
In particular, a non-square ξ with ξ^S ∉ U for every finite S lies in X.

*Proof.* A family class r mod m containing ξ contains ξ^S for S = primes(m): the congruence only
involves components in S. Conversely, a class in U_S containing ξ^S contains ξ. ∎

So the slices Σ_S are the natural pieces, and this note computes X_S for |S| ≤ 2.

## 2. The reduction for two primes [paper]

Let S = {p, q}, odd primes, and ξ = (u, v) ∈ Σ_S. A family class contains ξ iff its residue is ≡ 1
modulo the S-free part of its modulus and ≡ (u, v) at the S-part. Write x = x_S·x' (S-part times
S-free part) for each parameter. Substituting ξ into the seven families (table in frontier-theory §1),
as frontier-theory §5.1 does for one prime:

| type | families | parameters | conditions | centre(s) |
|---|---|---|---|---|
| ab | II1, I4, I2 with f_S = 1 | a = A a₁, b = B b₁, L = AB | e = 4a₁b₁k − 1, e \| a + b, (e, 4ab) = 1 | −e, −1/e mod L |
| ad | I1, II3 with e_S = 1, I3 with f_S = 1 | a = A a₁, d = D d₁, L = AD | f \| 4a²d + 1, f ≡ −1 (mod 4a₁d₁) | −f, −h mod L |
| B | II2; II3, I2, I3 with L = 1 | (a, d, g), R = f_S | g \| 4a²d + 1, 4ad \| gR + 1 | −4a²d mod R; I3: its square roots |
| mx3 | II3, I3 with L, R ≠ 1 | a = A a', d = D d', L = AD, e or f = gR | g \| 4a²d + 1, 4a'd' \| gR + 1 | −gR mod L; −4a²d (II3) or its roots (I3) mod R |
| mx2 | I2 with L, R ≠ 1 | a = A a', c = C c', L = AC, f = gR | g \| a + c, 4a'c' \| gR + 1 | −gR mod L; −c/a mod R |

Here L is the S-part of the small pair (in the modulus), R the S-part of the large parameter, and
a₁, b₁, d₁, a', c', d', g are S-free. L and R are coprime. With two primes, a class whose S-part is on
both sides puts p on one side and q on the other: these are the mixed types, which do not occur for
one prime. The derivations are those of frontier-theory §5.1 line by line. I2 with L = 1 becomes type B
through (a, d, w) = (c, (gR + 1)/(4ac), a), as there. In II2 the small pair is not in the modulus, so
a and d may contain S-primes that are not in R.

**Lemma 2.1 (only a²d matters in ad, mx3).** Moving squares of S-primes from d to a keeps a²d and the
S-free parts. It replaces L by a divisor, so the new class contains the old. So D may be taken squarefree:
D | pq. [paper; as Lemma 2.2 of `xi5-all-levels.md`.]

**Lemma 2.2 (parity in type ad).** If a type-ad class contains (u, v), then
(u/p)^{v_p(d)} · (v/q)^{v_q(d)} = −1. In particular d has a non-trivial S-part, so D ≠ 1.

*Proof.* As Lemma 2.3 of `xi5-all-levels.md`, with two S-primes. −d is a square modulo every prime
of f, so the Jacobi symbol (−d/f) is 1. Also f ≡ 3 (mod 4), (−1/f) = −1, and (2/f) = 1 if 2 | d₁.
(d₁'/f) = 1 since f ≡ −1 (mod d₁'). For ℓ ∈ S with ℓ | d, reciprocity gives (ℓ/f) = (−f/ℓ), and
−f ≡ ξ_ℓ (mod ℓ). So 1 = −(u/p)^{v_p d}(v/q)^{v_q d}. ∎

**Lemma 2.3 (bounds).** Each type is finite at a fixed (L, R):
* **ab, ad, B.** The bounds of frontier-theory §5.2 hold verbatim with p^α, p^{j−α} replaced by any
  split of the S-unit L, and P by R. They never used that P is a prime power.
* **mx3.** Put K = A²D and w = (gR + 1)/(4a'd'). Then:
  * 4a'd'w ≡ 1 (mod g) turns g | 4Ka'²d' + 1 into **g | Ka' + w**.
  * If w ≤ Ka', then 4d'w ≤ 2KR + 1. In that case g | 4d'w² + K and g ≡ −1/R (mod 4d'w), and
    a' = (gR + 1)/(4d'w).
  * If w > Ka', then 4a'd' ≤ 2R. In that case g is a divisor of 4Ka'²d' + 1 in a known class mod 4a'd'.
* **mx2.** g | Aa' + Cc'.
  * If Aa' ≤ Cc', then 4a'w ≤ 2CR + 1 and g | 4Aa'²w + C, with g ≡ −1/R (mod 4a'w).
  * Symmetrically, if Aa' > Cc', with (A, a') and (C, c') exchanged.

In each divisor search, g or its cofactor is ≤ the square root, in a known residue class. The
converse of each reformulation is the same computation read backwards: a divisor g of the right class
gives an integer a' (or c') that satisfies the original conditions. The program does not rely on
it: every parameter set found is re-checked against the original conditions. ∎

**Program.** `scripts/analysis/limit_set.c p q J K` marks, for every level (j, k) ≤ (J, K), every centre
of every type, and counts the survivors. q = 0 gives the single-prime sets.

**Cross-checks** [computed]:
* **q = 0 against the earlier programs.** It reproduces frontier-theory's p = 17 numbers at levels
  1–4 (2, 26, 396, 6664) and the level-1–2 numbers for p = 19, …, 43. `frontier_tree.c`, which uses
  no Lemma 2.1/2.2 reductions, gives the same level-3 counts for p = 19, 23, 29 and 31 (902, 616,
  4282, 2622).
* **Parity lemma.** With `NOPARITY=1` (D = 1 searched as well) the output is identical: p = 17 to
  level 3, and (17, 11) to level (2,2).
* **Against the family definitions.** `profinite.hits` works from the seven family definitions with
  a bounded small pair and was written independently.
  * It agrees cell by cell on all 80 cells at (1,1) for q = 11 and all 880 at (1,2), on all 144 at
    (1,1) for q = 19, and on random samples at (2,1) (300) and (3,1) (200).
  * Every disagreement goes the expected way: the program covers the cell and the bounded search
    misses it (5 cells in total). There is no case of a direct hit on a pair the program calls a
    survivor.
  * The hits it found and checked with `verify` include mixed classes, e.g. II3 (1, 51, 95) mod
    19380 for (7, 5) at (17, 19).

## 3. Part 1: p = 17 and a second prime q

### 3.1 Survivor counts [computed]

Targets at level (j, k): 8·17^{j−1} non-residues u times φ(q^k) values v.

| q | (1,1) | (2,1) | (3,1) | (1,2) | (2,2) | (3,2) | (1,3) | (2,3) |
|---|---|---|---|---|---|---|---|---|
| 5 | 3 | 37 | 560 | 6 | 70 | 1037 | | |
| 7 | 2 | 26 | 396 | 6 | 75 | 1136 | | |
| 11 | 2 | 26 | 396 | 17 | 217 | | 183 | 2326 |
| 13 | 2 | 26 | 396 | 18 | 233 | | 221 | 2848 |
| 19 | 9 | 89 | 1350 | | | | | |
| 23 | 6 | 72 | 1070 | | | | | |
| 29 | 11 | 112 | 1671 | | | | | |
| 31 | 7 | 76 | 1143 | | | | | |
| 37 | 21 | 256 | 3828 | | | | | |
| 41 | 41 | 483 | 7250 | | | | | |
| 43 | 17 | 191 | 2884 | | | | | |

Level (1,1), the v that survive with u = 5 and u = 7:

| q | u = 5 | u = 7 |
|---|---|---|
| 5 | 1, 4 | 1 |
| 7, 11, 13 | 1 | 1 |
| 19 | 1, 4, 9, 13, 17 | 1, 3, 13, 16 |
| 23 | 1, 2, 9, 14 | 1, 13 |
| 29 | 1, 5, 8, 11, 15, 20 | 1, 5, 8, 9, 15 |
| 31 | 1, 8, 28 | 1, 6, 9, 19 |
| 37 | 1, 2, 8, 10, 12, 21, 33, 34, 36 | 1, 2, 4, 7, 11, 13, 14, 20, 21, 33, 34, 36 |
| 41 | 18 values | 23 values |
| 43 | 1, 8, 13, 24, 30, 36, 38 | 1, 5, 6, 7, 9, 14, 17, 27, 30, 33 |

The surviving v include squares ≠ 1 and non-residues at q (for q = 19, 13 ∈ U₁(19); for q = 23,
14 ∈ U₁(23)). Which v survive depends on u.

### 3.2 Which pairs survive at levels 1–3

* For q = 7, 11, 13 and k = 1: Surv_{j,1} = U_j(17) × {1} for j = 1, 2, 3 (2, 26, 396 pairs). Every v ≢ 1
  (mod q) is covered by a class of level ≤ (j, 1). For q = 11 and 13 this holds beyond the slice:
  Theorem 5.2.
* For q = 5 and q ≥ 19, the u-projection of Surv_{3,1} is slightly larger than U_3(17): 402, 400, 398
  for q = 5, 19, 23. The extra u are covered as ξ(u) by a class that needs ≡ 1 at q, but survive with
  another v: (1025, 4) and (3031, 4) for q = 5; (2251, 16), (2861, 13), (3747, 3), (4136, 4) for q = 19;
  (192, 2), (4478, 13) for q = 23.

### 3.3 Monotonicity: no, in either direction; but the near-1 relatives have almost full measure

* **ξ(u) surviving does not imply its near-1 relatives survive.** At level (1,2) with q = 11, u = 5:
  v ∈ {1, 12, 34, 45, 56, 67, 89, 100, 111} survive. The lifts 23 and 78 of 1 mod 11 are covered;
  for u = 7, 8 of the 11 lifts survive. In general:

  | (p, q), u level j | share of surviving q-lifts at k = 2 | at k = 3 |
  |---|---|---|
  | (17, 11), j = 1 | 17/22 = 0.773 | 183/187 = 0.979 |
  | (17, 11), j = 2 | 217/286 = 0.759 | 2326/2387 = 0.974 |
  | (17, 13), j = 1 | 18/26 = 0.692 | 221/234 = 0.944 |
  | (17, 13), j = 2 | 233/338 = 0.689 | 2848/3029 = 0.940 |
  | (17, 7), j = 1, 2, 3 | 0.43, 0.41, 0.41 | |
  | (17, 5), j = 1, 2, 3 | 0.40, 0.38, 0.37 | |

* **A surviving pair does not need ξ(u) to survive**: the examples in §3.2.
* What does hold [paper, trivial]: if ξ(u) survives at levels ≤ j (all moduli prime to p), then
  (u, v) survives at every level (j, k) for which v ≡ 1 (mod q^k). Such a class's q-condition is
  "≡ 1 mod q^k", which ξ(u) also satisfies.

### 3.4 Inversion

* **One prime.** U_j(p) is closed under u ↦ 1/u for every p and level computed (§4), as
  frontier-theory §5.1 predicts.
* **Two primes.** Surv_{j,k}(p, q) is *not* closed under (u, v) ↦ (1/u, 1/v) at most levels. At (1,1):
  * q = 19: 4 of the 9 inverses survive;
  * q = 41: 32 of 41.
  * Example: (7, 5 mod 19) lies in II3 (a, d, e) = (1, 51, 95), modulus 19380. Its inverse (5, 4)
    lies in no class of level ≤ (1,1). The direct search (small pair ≤ 40000 at (17, 11),
    level (1,2)) also finds nothing for the asymmetric survivors (5, 12), (5, 45), (7, 45).
* **Partial symmetry** [paper]. Exchanging a ↔ c in mx2 maps the R-centre −c/a to −a/c and keeps
  the L-centre −gR. Example: I2 (121, 3, 527) covers (7, 78 mod 121), and I2 (3, 121, 527) covers
  (5, 78). The mixed II3/I3 types have no such reflection: their L-centre −gR and R-centre −4a²d
  are not both inverted by any parameter move I found.
* Whether X itself is closed under inversion is open. The finite-level asymmetry only shows that
  no level-preserving symmetry exists.

## 4. Part 2: one prime, p = 19, …, 43 [computed]

Survivors among the non-residues mod p^j, and in brackets the share of the lifts of level j − 1
survivors that survive:

| p | U₁(p) | level 1 | level 2 | level 3 | level 4 |
|---|---|---|---|---|---|
| 17 | 5, 7 | 2/8 | 26/136 (0.765) | 396/2312 (0.896) | 6664/39304 (0.990) |
| 19 | 2, 3, 10, 13 | 4/9 | 52/171 (0.684) | 902/3249 (0.913) | 17030/61731 (0.994) |
| 23 | 5, 14 | 2/11 | 30/253 (0.652) | 616/5819 (0.893) | 14114/133837 (0.996) |
| 29 | 2, 3, 8, 10, 11, 15 | 6/14 | 152/406 (0.874) | 4282/11774 (0.971) | 123982/341446 (0.998) |
| 31 | 3, 6, 21, 26 | 4/15 | 86/465 (0.694) | 2622/14415 (0.984) | 81178/446865 (0.999) |
| 37 | 2, 8, 13, 14, 19, 20 | 6/18 | 198/666 (0.892) | 7172/24642 (0.979) | |
| 41 | 3, 6, 7, 11, 12, 13, 14, 15, 17, 19, 22, 24, 28, 29 | 14/20 | 552/820 (0.962) | 22312/33620 (0.986) | |
| 43 | 5, 7, 8, 12, 18, 26, 27, 30, 33, 37 | 10/21 | 402/903 (0.935) | 17054/38829 (0.987) | |

Observations:
* Every set is closed under u ↦ 1/u.
* The covered share of lifts falls by a factor of about p per level from level 2 on: for p = 19
  it is 0.316, 0.087, 0.0063. This fits the polylog(p^j)/p^j picture of frontier-theory §5.4
  [heuristic]. If it continues, U_p has positive measure, roughly the level-4 share: 0.276 of the
  non-residues for p = 19 [heuristic].
* There is no monotone trend in p. p = 41 keeps 66% of its non-residues, p = 23 only 11%.
* The level-1 sets agree with frontier-theory §5.3, which reported only 17–37.

## 5. Part 3: a conjecture, tests, and the easy direction

**Conjecture 5.1** [heuristic].
1. For every prime p ≥ 17, X_{p} = {ξ(u) : u ∈ U_p}, where U_p = ∩_j U_j(p) is a closed set of
   positive Haar measure, closed under u ↦ 1/u. X_{p} = ∅ for p ≤ 13.
2. For every finite S, X_S is either empty or of positive Haar measure in ∏_{ℓ∈S} Z_ℓ^×.
3. X is not contained in ∪_p Σ_{p}. Precisely, X_{17,q} ⊋ X_{17} ∪ X_{q} for q ∈ {5, 7, 11, 13, 19, …, 43}.
   Also X_{11,13} ≠ ∅, although X_{11} = X_{13} = ∅.
4. X has Haar measure 0 in Ẑ^× (frontier-theory §4).

So X is "thin but fat in every finite-dimensional slice". The brief's sample description, "1 at every
prime but p, u ∈ U_p", is item 1 only.

**Tests against the data** [computed]:
* Item 1 is the content of §4.
* Item 2 predicts that, in each slice, the share of surviving lifts in each coordinate direction tends
  to 1. Observed:
  * p-direction: 0.77 → 0.90 → 0.99 (p = 17); 0.27 → 0.61 for the {11, 13} slice.
  * q-direction: 0.77 → 0.98 (q = 11); 0.69 → 0.94 (q = 13); 0.38 → 0.74 for {11, 13}.
  * For q = 5 and 7, the q-direction share at k = 2 is about 0.4 at every u level. Level k = 3 was
    not computed for q = 5 and 7 (cost).
* Item 3 rests on item 2 plus the observed survivors with v ≢ 1. Those survivors are certain only at
  their own levels: no pair has been shown to lie in X.
* The {11, 13} slice [computed]:
  * Survivors: 1 at (1,1), namely (2, 2); 5 at (1,2); 3 at (2,1); 15 at (2,2); 20 at (3,1);
    98 at (3,2); 48 at (1,3); 140 at (2,3).
  * Every one has u ≡ 2 (mod 11).
  * Every one has u ≡ 2 (mod 11) and v ≡ 2 (mod 13): (2, 2) at level (1,1), then 15, 28, 54, 132,
    145 mod 169 at (1,2), all ≡ 2 mod 13.
  * The explanation is a mutual escape [computed, certificate; Theorem 5.3]:
    * ξ(2) at 11 lies in II2 (4, 1, 143), the class 79 mod 143. It needs the 13-component ≡ 1.
    * ξ(2) at 13 lies in II2 (9, 2, 143), the class 67 mod 143. It needs the 11-component ≡ 1.
    * In the slice, every other pair with u ≡ 2 (mod 11) is covered at level ≤ (1,1) by some other
      class, but (2, 2) is not: it escapes both 143-classes, and no other class of level ≤ (1,1)
      catches it.
    * Higher levels then remove only a shrinking share of its lifts.
  * For q = 5, 7, 19 the slice {11, q} is empty already at (2,2), (2,2) and (2,1) [computed]: there
    the u = 2 class still applies, because the point is 1 at 13.

**Theorem 5.2 (easy direction at p = 17)** [computed, certificate; `limit_cert.py`].
* Let N₁₁ = 2⁴·3·5·7·13·1069. Let ξ ∈ Ẑ^× satisfy ξ ≡ 1 (mod N₁₁), with ξ₁₇ a non-residue mod 17.
  Then ξ lies in a family class, unless ξ₁₇ ≡ 5 or 7 (mod 17) and ξ₁₁ ≡ 1 (mod 11).
* The same holds with 13 in place of 11 and N₁₃ = 2⁴·3·7·11²·19·73·181.

*Proof.* For each of the 78 (resp. 94) pairs (u mod 17, v mod 11) other than (5, 1), (7, 1), the file
`notes/limit-set-data/cert-17-11.txt` (resp. `cert-17-13.txt`) gives a class r mod m and its family.
* Each class is checked to be solvable by polynomials (`verify`).
* Each is checked to contain the pair: v₁₇(m), v₁₁(m) ≤ 1, r ≡ 1 modulo the S-free part m'' of m,
  r ≡ u at 17 if 17 | m, r ≡ v at 11 if 11 | m.
* m'' | N₁₁. So ξ ≡ r (mod m), whatever its other components. ∎

Consequently, X ∩ {ξ ≡ 1 mod N₁₁, ξ₁₇ a non-residue} ⊂ {ξ₁₇ ≡ 5, 7 (17), ξ₁₁ ≡ 1 (11)}. This is the
"⊂" half of item 1 for the 17-component, together with the rigidity at 11 seen in §3.2, on an open
set. The other half, that some point of that set really lies in X, is the hard direction. It is
open: ξ₅ is the candidate, excluded to v₁₇ ≤ 9 only.

A few certificate classes:
* For u = 5: v = 4 uses I2 (11, 13, 51), the class 1093 mod 29172; v = 5 uses II3 (60, 17, 11759).
  Non-residues v at 11 are covered by classes using 11 alone.
* For 13: the pair (5, 10) uses II3 (39, 181, 8687), the class 244176241 mod 245286132. That is a
  mixed class (13 in a, 17 in e) with small pair 39·181 = 7059.

**Theorem 5.3 (U₁₁ = U₁₃ = ∅)** [computed, certificate]. Every ξ(u), u a non-residue mod 11 or 13,
lies in an explicit II2 class. For p = 11:
* u = 7, 8, 10: II2 (1, 1, 11), (3, 1, 11), (1, 3, 11), mod 11;
* u = 2, 6: II2 (4, 1, 143), (9, 1, 143), mod 143.

For p = 13:
* u = 2, 7: II2 (9, 2, 143), (2, 2, 143);
* u = 5, 6, 8, 11: II2 (1, 2, 39), (1, 5, 39), (5, 2, 39), (2, 5, 39).

(frontier-theory §5.3 found this by exhaustive search; here each class is listed and verified.)

## 6. Part 4: integers

**Proposition 6.1** [paper; uses the computed sets U_j(p)]. Let n ≥ 1, p prime, j ≥ 1, and N' prime to p.
Suppose n ≡ 1 (mod N') and n mod p^j ∈ U_j(p). Then n lies in no family class r mod m with
v_p(m) ≤ j and m_{p'} | N'. In particular every Type I/II witness (a, b, e) of n has 4ab ∤ p^j N'.

*Proof.* Let u ≡ n (mod p^j). If n ∈ r mod m with m | p^j N', then ξ(u) ≡ n ≡ r (mod m): at p because
v_p(m) ≤ j, at the primes of m_{p'} because both are 1. So ξ(u) lies in a family class of level ≤ j,
contradicting u ∈ U_j(p). A witness gives the II1 or I4 class −e or −1/e mod 4ab containing n. ∎

**Criterion.** Let B_p(n) be the largest B such that n ≡ 1 (mod ℓ^k) for every prime power ℓ^k ≤ B,
ℓ ≠ p. Let j_p(n) be the largest j with n mod p^i ∈ U_i(p) for all i ≤ j. Then the least witness
modulus satisfies

  W(n) ≥ δ(n) := max_p min(B_p(n) + 1, 4p^{j_p(n)+1}),

since a witness modulus not dividing p^j N'_B has a prime power > B away from p, or v_p ≥ j + 1.
* This is computable from n and the tables of §4.
* It extends verbatim to two primes, using Surv_{j,k}(p, q).
* By Dirichlet, for every B and j with U_j(p) ≠ ∅ there are infinitely many primes with
  δ(n) ≥ min(B + 1, 4p^{j+1}).
* Since ξ₅ survives to v₁₇ ≤ 9 [computed, xi5-all-levels], j can be 9 for p = 17.

The trivial version (p excluded nowhere, i.e. n near the point 1) gives the same order of bound. What
X adds is that n may be a non-residue at p and still be forced to have a large witness. So the
answer to "which primes ≡ 1 (mod 24) must have a large least witness" is: those close to X ∪ {unit
squares}. Proximity to X is n ≡ 1 at all small prime powers except at one prime p ≥ 17 (or a pair of
primes as in §3), where n sits in the survivor set.

**Data** [computed; `least_witness13.c`, `limit-set-data/least-witness.txt`]. W(n) = least 4ab over Type I
and II witnesses, for all 1,587,581 primes n ≤ 10⁹ in Mordell's six classes:
* **Range.** Every one has W(n) ≤ 14628, the largest at n = 278893729.
* **Sanity check.** W(n) ≥ δ(n) holds for all of them.
* **The criterion is weak at this size.** δ(n) ≤ 23 for all of them.
* **Least quadratic non-residue.** What drives W at this size is how long n stays a quadratic
  residue: the median W grows from 68 (least non-residue 11) to 332–824 (least non-residue 37–71).
  This is the Lemma A mechanism of frontier-theory §2 (a near-square needs its non-square prime in
  the modulus).
* **The level-1 structure of X is visible.** Among primes whose least non-residue is p:

  | p | n mod p ∈ U₁(p): count, median W, mean W | n mod p covered at level 1: count, median W, mean W |
  |---|---|---|
  | 17 | 49759, 184, 298 | 148988, 136, 149 |
  | 19 | 44242, 236, 341 | 55391, 152, 181 |
  | 23 | 9036, 248, 410 | 40628, 184, 257 |
  | 29 | 10671, 332, 471 | 14069, 116, 242 |
  | 31 | 3228, 356, 532 | 8987, 248, 375 |
  | 37 | 1958, 376, 548 | 3941, 296, 428 |

* **Deeper structure is invisible here.** Level 2 of U(p) and the two-prime structure (n ≡ 1 mod 11
  for n ≡ 5, 7 mod 17) make no measurable difference at n ≤ 10⁹. Medians 188 vs 184 for n ≡ 1 mod 11
  or not; the control group shows no difference either. This is expected: the certificate classes of
  Theorem 5.2 have S-free parts like 1069, which integers this small do not see.

## 7. What is not done

* **No point is proved to lie in X.** Every "survivor" is certain only up to its level. Item 2 of
  Conjecture 5.1 (positive measure, hence X_{17,q} ≠ X_{17}) is heuristic.
* **Bounds.** The mixed-type bounds (Lemma 2.3) and the parity lemma are [paper], not Lean. The
  cross-checks of §2 are the evidence that the enumeration is complete.
* **Levels not reached.** q-level 3 for q = 5 and 7, and q-level 3 at u level 3 for every q. Single-prime
  level 4 for p = 37, 41 and 43, where type ad costs about p⁷ steps. Levels (3,3) and beyond for
  any pair: type ad there costs about L²/p steps.
* **No Lean.** Theorems 5.2 and 5.3 are finite lists of polynomial identities, a natural first
  Lean target: the main package's famOK kinds already state the families.
* **Two-prime criterion.** The two-prime version of Proposition 6.1 was not run on the integer data.

## 8. How to check

```
git fetch origin research-notes            # profinite.py, frontier_tree.c live there
cd scripts/analysis
gcc -O3 -march=native -o /tmp/ls limit_set.c -lm
/tmp/ls 17 0 4 0                           # single prime, p = 17: 2, 26, 396, 6664 (5 s)
for p in 19 23 29 31 37 41 43; do /tmp/ls $p 0 3 0 /tmp/d$p.bin; done          # §4 (seconds)
for p in 19 23 29 31; do /tmp/ls $p 0 4 0; done                                 # level 4 (10 s - 5 min)
/tmp/ls 17 11 1 3 /tmp/d.bin && python3 limit_analyse.py pair 17 11 1 3 /tmp/d.bin   # §3.3
/tmp/ls 17 19 3 1 /tmp/d19.bin             # §3.1 (about 1.5 min; q = 43: about 5 min)
/tmp/ls 17 11 2 3                          # 6 min
/tmp/ls 11 13 3 2                          # {11, 13} slice, 2.5 min
NOPARITY=1 /tmp/ls 17 11 2 2               # parity lemma cross-check
python3 limit_cert.py 11; python3 limit_cert.py 13; python3 limit_cert.py single 11   # §5, needs profinite.py, sympy
gcc -O3 -o /tmp/lw least_witness13.c && /tmp/lw 1000000000 20000 > /tmp/lw9.txt    # §6, 20 s, 1 GB
```

`notes/limit-set-data/runs/p_q_JK.txt` is the output of `limit_set p q J K` (q = 0: one prime). The
`cert-*.txt` files are the certificates of §5, and `least-witness.txt` is the output of
`limit_witness_stats.py /tmp/lw9.txt <dumpdir>`.

Peak memory is a few MB for `limit_set` (the grid for (17, 11, 2, 3) is 0.3 MB). Each run is
single-threaded, and two were run in parallel on the 2 cores. The outputs of every run quoted above
are in `notes/limit-set-data/`.
