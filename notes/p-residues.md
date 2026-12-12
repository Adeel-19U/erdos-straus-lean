# The P residues (Brief 27)

Branch `delegate/p-residues`. Background: `notes/hard-primes.md` (Brief 22) on research-notes, §3–4.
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

| ℓ | s | test point η(τ; T) | one-sided, all levels | split, T-parts ≤ L | any ab ≤ 10⁷ | status |
|---|---|---|---|---|---|---|
| 23 | 7 | 99; {5,23} | none | none, L = 10⁷ | none | P (open split case) |
| 23 | 10 | 79; {5,23} | none | none, 10⁷ | none | P |
| 23 | 17 | 86; {7,23} | none | none, 10⁷ | none | P |
| 23 | 19 | 65; {7,23} | none | none, 10⁷ | none | P |
| 31 | 23 | 364; {3,5,31} | none | none, 10⁵ | none | P |
| 31 | 27 | 709; {3,5,31} | none | none, 10⁵ | none | P |
| 47 | 11 | 11; {5,7,47} | none | none, 10⁵ | none | P |
| 47 | 15 | 109; {5,47} | none | none, 10⁷ | none | P |
| 47 | 22 | 69; {5,47} | none | none, 10⁷ | none | P |
| 47 | 30 | 1346; {5,7,47} | none | none, 10⁵ | none | P |
| 47 | 35 | 129; {5,13,47} | none | none, 10⁵ | none | P |
| 47 | 39 | 39; {7,47} | none | none, 10⁷ | none | P |
| 47 | 41 | 88; {7,47} | none | none, 10⁷ | none | P |
| 47 | 43 | 419; {5,13,47} | none | none, 10⁵ | none | P |
| 53 | 34 | 34; {5,53} | none | none, 10⁷ | none | P |
| 53 | 39 | 39; {5,53} | none | none, 10⁷ | none | P |
| 59 | 18 | — (Brief 22's point only) | — | — | (10⁶) | P, unchanged |
| 59 | 23 | — | — | — | (10⁶) | P, unchanged |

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

So P = W is plausible, and proving it is now one concrete problem: bound the split equation
(K a₁ − B)(K b₁ − A) = AB + Kc with AB | τ + e (or τe + 1), A and B powers of two fixed primes. The
same equation blocks Brief 9's types B and ad and Brief 22's W × W, so a method for it would settle
all three. ℓ = 59 needs test points with more special primes first.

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
awk 'split($2,a,",")==2' $D/final.txt | ./pr_split 10000000              # split, T-parts <= 1e7 (5 min)
awk 'split($2,a,",")==3' $D/final.txt | ./pr_split 100000                # split, T-parts <= 1e5
```
