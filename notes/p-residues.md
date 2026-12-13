# The P residues (Briefs 27, 49)

Branches `delegate/p-residues` (Brief 27) and `delegate/p-residues2` (Brief 49, §6). Background: `notes/hard-primes.md` (Brief 22) on research-notes, §3–4.
Labels as there: **[paper]**, **[computed]**, **[computed, bounded]**, **[paper + computed]**, **[heuristic]**.
Nothing here proves the conjecture or any new case of it.

## 0. Answer, in short

- **The question as posed has a trivial answer.** For s ∈ P_ℓ, ξ_ℓ(s) *is* in a witness class: that is
  how P is defined (P = NR ∖ (G ∪ W), W = "ξ_ℓ(s) uncovered"). Its witness uses Z = ℓ¹, so every
  ξ_ℓ(τ) with τ ≡ s (mod ℓ) is covered too [paper + computed, Brief 22]. Example: ξ₂₃(7) ∈ II(2, 115, 39).
  That witness has 5 | ab, so it needs n ≡ 1 (mod 5). This is why the uncovered part of U(23, 7) sits
  at n ≡ 4 (mod 5).
- **The real question** is whether some other point of U(ℓ, s) is uncovered at every level. The
  natural test points have a second special prime: η(τ; T) = the integer τ at every prime of T, 1
  elsewhere. Here T = {ℓ} ∪ (one or two of 3, 5, 7, 13), and τ is small (11 to 1346).
- **Why the proved bounds stop [paper].** After the reduction gcd(a, b) = 1, the T-part of ab is split
  as A | a, B | b.
  - **One-sided** (A = 1): this is exactly (★) of Brief 22 with Z = B any T-smooth number. The bounds
    hold, so this case is decided at **all levels**.
  - **Split** (A, B > 1): the equation becomes (K a₁ − B)(K b₁ − A) = AB + Kc, with K = 4kc and
    T-congruences mod AB. This is an S-unit equation in A and B with Pell-type freedom. No bound
    follows; it is the two-prime equation that Brief 22 could not bound either. For fixed (A, B) it is
    finite and exactly enumerable, for any a₁ and b₁.
- **Result.** One explicit point per residue, for 16 of the 18 residues in P, with
  1. no one-sided witness class at any level [paper + computed];
  2. no split witness class with T-parts A, B ≤ 10⁷ (two-prime T) or ≤ 10⁵ (three-prime T), with a₁ and
     b₁ unbounded, so ab up to roughly 10²⁸ [computed, bounded];
  3. no witness of any shape with ab ≤ 10⁷ [computed, bounded; Brief 22 had 10⁶].

  None is "covered". None is proved uncovered: the split case is open above the bound. So every
  residue stays in P, but now with points of small height and a single open case. **The G/W/P table
  and Conjecture A are unchanged.**
- **P₅₉ = {18, 23}:** no test point with at most four special primes and τ < 6000 avoids witnesses
  with ab ≤ 10⁵. Only Brief 22's 17-prime point is left. These two stay as Brief 22 left them.
- (P₅₃ = {34, 39} is in Brief 22's table, though the brief does not list ℓ = 53; it is included here.)
- **Brief 49 update (§6).**
  - A faster exhaustive split search (`pr_split2.c`) pushes the split bound for all 16 points from
    10⁷ / 10⁵ to **T-parts A, B ≤ 10¹²** (two- and three-prime T alike), with a₁, b₁ unbounded. Still
    no split class [computed, bounded].
  - **P₅₉ now has points too.** All earlier test points are 1 at the prime 2, and one witness,
    (3, 472, 95) with 4ab = 2⁵·3·59, catches almost all of them. Putting 2 into T avoids it:
    η(313; {2, 59}) ∈ U(59, 18) and η(377; {2, 59}) ∈ U(59, 23). For each: no one-sided class at any
    level [paper + computed]; no split class with T-parts ≤ 10¹² [computed, bounded]; no witness
    with ab ≤ 10⁸ [computed, bounded].
  - So all 18 P residues now have explicit points of height ≤ 1346 with two or three special primes,
    each with the single open case "split, T-parts > 10¹²". None is settled; all 18 stay in P.

## 1. Points

For s ∈ P_ℓ, η(τ; T) lies in U(ℓ, s) iff τ ≡ s (mod ℓ), τ is a non-zero square mod each q ∈ T ∖ {ℓ, 3},
τ ≡ 1 (mod 3) if 3 ∈ T, and gcd(τ, ∏T) = 1. The point is 1 at 2, and 1 is a square everywhere.

`pr_sweep.py` and `pr_sweep2.py` list all such τ < 1500 (T = {5,ℓ}, {7,ℓ}, {5,7,ℓ}) and
τ < 6000 (ten larger T, for the six residues with no candidate). `hp_point` (Brief 22) then marks
those with no witness of ab ≤ 3·10⁵ or 10⁵ (`res3e5.txt`, `res2.txt`). The special prime matches
Brief 22's `unc_share_by_res`. For (23, 7) and (23, 10), the share of the 5-value 1 is 0, so T ∋ 5. For
(23, 17) and (23, 19), the share of the 7-value 1 is 0, so T ∋ 7.

Covered test points occur; they are not counter-examples, only points that are not uncovered. For
example η(359; {5,7,47}) ∈ U(47, 30) lies in I(3, 118675, 1211), with ab = 356,025 and
118675 = 5²·47·101.

## 2. The two cases [paper]

Let x = η(τ; T) and let (a, b, e) be a witness class containing x. A prime dividing both a and b
does not divide e: if it is outside T, e ≡ −1 there; if it is in T, e ≡ −τ or −1/τ there and τ is a
unit. So it can be divided out, and the class only grows. Hence gcd(a, b) = 1 WLOG.

Write a = A a₁ and b = B b₁, with A, B the T-parts. Since x = 1 at 2 and at every prime of a₁b₁, both
types need e = 4k a₁b₁ − 1. With c e = a + b this gives

  (K a₁ − B)(K b₁ − A) = AB + Kc, K = 4kc, and both factors are ≥ 1.

From a₁, b₁ ≥ 1 we get (K − A)(K − B) ≤ AB + Kc, so c(4k − 1) ≤ A + B. The T-condition is
AB | τ + e (Type II) or AB | τe + 1 (Type I).

- **A = 1 (one-sided).** Here B | τ + e and c e = a₁ + B b₁ is (★) of Brief 22 with Z = B. Brief 22's
  bounds use only positivity, so `hp_xi_ab.solutions(τ)` lists every solution. x is in a one-sided
  class iff some solution has Z T-smooth and gcd(a₁b₁, ∏T) = 1. `pr_onesided.py` checks this and
  re-checks every hit directly.
- **A, B > 1 (split).** For each pair (A, B), `pr_split.c` runs over every (k, c) and every
  factorisation with the right residues mod K. It is exhaustive for that pair. No bound on A, B is
  known: with A = q₁^i and B = q₂^j this is an S-unit problem.

**Checks [computed].**
- On all 718 two- and three-prime points of the first sweep, `pr_split` (with A = 1 included,
  L = 3000) agrees with `hp_point` (ab ≤ 3·10⁵): 0 misses, 0 extras.
- It finds 122 split classes there, for example II(161, 1350, 1511) with A = 23, B = 25.
- `pr_onesided` agrees with `hp_point` on every point where both were run.

## 3. Table

| ℓ | s | test point η(τ; T) | one-sided, all levels | split, T-parts ≤ L (Brief 27 → 49) | any ab ≤ 10⁷ | status |
|---|---|---|---|---|---|---|
| 23 | 7 | 99; {5,23} | none | none, 10⁷ → 10¹² | none | P (open split case) |
| 23 | 10 | 79; {5,23} | none | none, 10⁷ → 10¹² | none | P |
| 23 | 17 | 86; {7,23} | none | none, 10⁷ → 10¹² | none | P |
| 23 | 19 | 65; {7,23} | none | none, 10⁷ → 10¹² | none | P |
| 31 | 23 | 364; {3,5,31} | none | none, 10⁵ → 10¹² | none | P |
| 31 | 27 | 709; {3,5,31} | none | none, 10⁵ → 10¹² | none | P |
| 47 | 11 | 11; {5,7,47} | none | none, 10⁵ → 10¹² | none | P |
| 47 | 15 | 109; {5,47} | none | none, 10⁷ → 10¹² | none | P |
| 47 | 22 | 69; {5,47} | none | none, 10⁷ → 10¹² | none | P |
| 47 | 30 | 1346; {5,7,47} | none | none, 10⁵ → 10¹² | none | P |
| 47 | 35 | 129; {5,13,47} | none | none, 10⁵ → 10¹² | none | P |
| 47 | 39 | 39; {7,47} | none | none, 10⁷ → 10¹² | none | P |
| 47 | 41 | 88; {7,47} | none | none, 10⁷ → 10¹² | none | P |
| 47 | 43 | 419; {5,13,47} | none | none, 10⁵ → 10¹² | none | P |
| 53 | 34 | 34; {5,53} | none | none, 10⁷ → 10¹² | none | P |
| 53 | 39 | 39; {5,53} | none | none, 10⁷ → 10¹² | none | P |
| 59 | 18 | 313; {2,59} (Brief 49) | none | none, 10¹² | none (also 10⁸) | P |
| 59 | 23 | 377; {2,59} (Brief 49) | none | none, 10¹² | none (also 10⁸) | P |

Inverse residues (7 ↔ 10, 17 ↔ 19, … mod 23) were each tested with their own integer point, not
with the inverse of the partner's point (by Lemma 1.3 of Brief 22 that one would behave identically).

## 4. What this says about Conjecture A

Conjecture A says U(ℓ, s) is finitely coverable iff s ∈ G_ℓ. Nothing found here moves a P residue
into G. No test point is covered, and no witness turned up that could cover U(ℓ, s). The evidence
for "P behaves like W" is stronger than in Brief 22 in three ways.
- The witnesses now avoided are not just those with ab ≤ 10⁶. They are every witness that puts all
  special primes on one side of ab, at every level, and every split witness up to T-parts 10⁷ (10⁵).
- The test points have small height (τ ≤ 1346, two or three special primes) instead of 10¹⁵–10²⁸.
- The single open case is a split S-unit equation that is expected to have only small solutions
  [heuristic: for fixed (k, c) the residue and divisibility conditions cost about 1/(AB) each].

(Brief 49: the split bound is now 10¹² for all 16 points, and ℓ = 59 has two-prime points with
the same single open case; §6.)

So P = W is plausible, and proving it is now one concrete problem: bound the split equation
(K a₁ − B)(K b₁ − A) = AB + Kc with AB | τ + e (or τe + 1), A and B powers of two fixed primes. The
same equation blocks Brief 9's types B and ad and Brief 22's W × W, so a method for it would settle
all three. (Brief 27 said ℓ = 59 needed more special primes first; Brief 49 found that it needs the
prime 2 instead, §6.3.)

## 5. Reproduce

```
git show origin/research-notes:scripts/analysis/hp_point.c  > scripts/analysis/hp_point.c
git show origin/research-notes:scripts/analysis/hp_xi_ab.py > scripts/analysis/hp_xi_ab.py
cd scripts/analysis
gcc -O3 -march=native -o hp_point hp_point.c && gcc -O3 -march=native -o pr_split pr_split.c -lm
D=../../notes/p-residues-data
python3 pr_sweep.py 1500 /tmp/pts.txt && ./hp_point 300000 - < /tmp/pts.txt > /tmp/r1.txt   # 21 s, = $D/res3e5.txt
python3 pr_sweep2.py 6000 /tmp/p2.txt && ./hp_point 100000 - < /tmp/p2.txt > /tmp/r2.txt    # 3 s, = $D/res2.txt
python3 pr_onesided.py < $D/final.txt                                   # one-sided, all levels (20 s)
./hp_point 10000000 - < $D/final.txt                                     # ab <= 1e7 (2 min)
# Brief 49 (§6)
gcc -O3 -march=native -o pr_split2 pr_split2.c -lm
./pr_split2 1000000000000 < $D/final.txt              # 16 points, split, T-parts <= 1e12 (25 s) = $D/split_1e12.txt
python3 pr_sweep59.py 3000 3 /tmp/a.txt   && ./hp_point 10000 - < /tmp/a.txt   # 24,335 points, 2 not in T: all covered
python3 pr_sweep59.py 20000 2 /tmp/b.txt 1 && ./hp_point 10000 - < /tmp/b.txt  # 2 in T: 3,448 survivors = $D/p59_sweep_surv1e4.txt
./pr_split2 1000000000000 1 < $D/p59_points.txt       # one-sided + split, T-parts <= 1e12 (4 s) = $D/p59_split_1e12.txt
python3 pr_onesided.py < $D/p59_points.txt            # one-sided, all levels = $D/p59_onesided.txt
./hp_point 10000000 - < $D/p59_points.txt             # ab <= 1e7 (20 s) = $D/p59_hp1e7.txt
./hp_point 100000000 - < $D/p59_points.txt            # ab <= 1e8 (3 min, 1 GB) = $D/p59_hp1e8.txt
awk 'split($2,a,",")==2' $D/final.txt | ./pr_split 10000000              # split, T-parts <= 1e7 (5 min)
awk 'split($2,a,",")==3' $D/final.txt | ./pr_split 100000                # split, T-parts <= 1e5
```

## 6. Brief 49: split classes to 10¹², and points for ℓ = 59

### 6.1 A faster exhaustive split search (`pr_split2.c`) [paper + computed]

`pr_split.c` runs over every (k, c) with c(4k − 1) ≤ A + B, so it costs about (A + B) log(A + B) per
pair (A, B). `pr_split2.c` solves the same problem exactly at about √B per pair (A ≤ B), using the
congruences that the T-condition forces. Let r = −τ (II) or −1/τ (I), so that e ≡ r (mod AB). Then
c e = A a₁ + B b₁ gives A a₁ ≡ c r (mod B) and B b₁ ≡ c r (mod A).

- **a₁ ≤ b₁.** Then 3 c a₁ ≤ A + B and a₁ ≡ c·r/A (mod B). The lattice points (c, a₁) are listed
  through c ≤ √N or a₁ ≤ √N, with N = (A + B)/3. For each one, b₁ = (A a₁ + c)/(4kc a₁ − B), and the
  program runs over k or over b₁ ≡ c·r/B (mod A), whichever list is shorter.
- **b₁ ≤ a₁.** Put d = 4kc b₁ − A, so a₁ = (B b₁ + c)/d and 1 ≤ d ≤ B + (A + B)/3. From a₁d ≡ c (mod B)
  and A a₁ ≡ c r (mod B) we get c(r d − A) ≡ 0 (mod B). So with g = gcd(c, B), d ≡ A/r (mod B/g) and
  4g | d + A. For each divisor g of B the program lists that progression (CRT; usually a handful of terms),
  factors m = (d + A)/4 = k c b₁, and tries every split of m.

Every candidate is re-checked from the definition, as in `pr_split.c`. All arithmetic fits in 128
bits for L ≤ 10¹²; the program refuses a larger L.

**Checks [computed].**
- Against `pr_split.c` with A = 1 included (all classes, every hit listed) on all 718 points of the
  Brief 27 sweep: identical sets at L = 3000 (1,562 classes), 3·10⁴ (1,565) and 10⁶ (1,565, of which
  159 split). At 10⁶ the old program takes 15 min and the new one 1.3 s.
- Planted classes: for (A, B) = (5⁸, 23⁵) and (23³, 5¹³) a Type II split class was built by hand
  (with sympy) and τ set to −e mod AB. The program finds both, with ab ≈ 2.5·10³⁰ and 1.6·10³⁴.
- With 2 ∈ T (§6.3; the off-T part of 4ab is a₁b₁, the T-part 4AB, plus the extra subcase
  k a₁ = 1 or k b₁ = 1): against a brute-force list (`pr_brute.c`) of every reduced class with ab ≤ 2·10⁵ on 123
  random points with T ∋ 2. All 236 brute-force classes are found (122 split). The one extra
  output is a genuine class that is not reduced, (15, 12288, 1367) with gcd 3.

**Result [computed, bounded].** No split class contains any of the 16 points of §3 with T-parts
A, B ≤ 10¹² (two- and three-prime T alike), with a₁ and b₁ unbounded (`split_1e12.txt`; 25 s in
total). Brief 27 had 10⁷ (two-prime T) and 10⁵ (three-prime T). The open case is now split classes
with a T-part above 10¹². In a control run (2,300 points η(τ; {5, 23}), τ < 3000) the largest
T-part of any split class found up to 10¹² is 5⁶ = 15625. This is consistent with the heuristic of
§4 that the split equation has only small solutions [heuristic].

### 6.2 ℓ = 59 without the prime 2: all covered [computed, bounded]

`pr_sweep59.py` lists η(τ; T) ∈ U(59, s) for s ∈ {18, 23}, τ < 3000, and T = {59} plus one to three
primes from 3, …, 73. Primes above 59 put no condition on τ, because U(59, s) only constrains
n at 2, 3, the primes 5 ≤ q < 59, and 59. All 24,335 points have a witness with ab ≤ 10⁴, and in
21,570 cases it is the same one: (a, b, e) = (3, 472, 95), Type II (s = 23) or Type I (s = 18), with
4ab = 2⁵·3·59. It needs n ≡ −95 ≡ 1 (mod 32), but U(59, s) only asks n ≡ 1 (mod 8). Every point
that is 1 at the prime 2 satisfies it. This explains Brief 27's failure at ℓ = 59.

### 6.3 ℓ = 59 with 2 ∈ T: two points

Points η(τ; T) with 2 ∈ T need τ ≡ 1 (mod 8); take τ ≡ 9, 17, 25 (mod 32). With T = {2, 59} plus
zero to two primes from 3, …, 73 and τ < 20000, 3,448 of 4,262 points survive ab ≤ 10⁴
(`p59_sweep_surv1e4.txt`). The smallest ones:

| ℓ | s | point | τ mod 32 | one-sided, all levels | split, T-parts ≤ 10¹² | any ab ≤ 10⁷ |
|---|---|---|---|---|---|---|
| 59 | 18 | η(313; {2, 59}) | 25 | none | none | none |
| 59 | 23 | η(377; {2, 59}) | 25 | none | none | none |

(18 · 23 ≡ 1 (mod 59), so by Lemma 1.3 the two residues are equivalent; each was tested with its own
integer point.)

- **One-sided, all levels [paper + computed].** §2's reduction still holds with 2 ∈ T: a common
  prime of a and b does not divide e, since e is odd. The prime 2 is now in T, so a₁b₁ is odd and
  4·2^v₂(ab) goes into the T-condition. Since τ ≡ 1 (mod 8), both types force e ≡ −1 (mod 4).
  With a₁b₁ | e + 1 and a₁b₁ odd, this gives e = 4k a₁b₁ − 1, exactly as before. So every
  one-sided class is a solution of (★) with Z = B, and `pr_onesided.py` applies unchanged; its direct
  check includes the 2-power of 4ab in the T-part. For each point it finds 4 solutions with Z
  {2, 59}-smooth, (1, 2, 3), (3, 472, 95) and (5, 472, 159) in one type or the other. All fail only
  at 2 (`p59_onesided.txt`).
- **Split, T-parts ≤ 10¹² [computed, bounded].** `pr_split2` with A = 1 included finds nothing
  (`p59_split_1e12.txt`; 393 pairs; 4 s).
- **Any witness [computed, bounded]:** none with ab ≤ 10⁸ (`hp_point`; `p59_hp1e7.txt`,
  `p59_hp1e8.txt`; 3 min for both points at 10⁸).

So P₅₉ is now in the same state as the other 16: an explicit point of small height, with the split
case above 10¹² as the only open case. All 18 residues stay in P; G/W/P and Conjecture A are
unchanged. (The same trick does not help elsewhere: for the other 16 residues, no point
η(τ; {2, ℓ}) with τ < 40000 avoids witnesses with ab ≤ 2·10⁴.)

### 6.4 Not done

- No bound for the split equation, so nothing is proved uncoverable. A larger L needs wider
  arithmetic (products reach about L³), not more time: the 10¹² runs take seconds.
- No new Lean.
