# Does every non-square τ have an exceptional prime? (Brief 64)

Labels: **Lean**, **paper** (argument written here, not formalised), **computed** (exact),
**computed-bounded**, **heuristic**.

Programs (all in `scripts/analysis/`):
`nonsq_sieve.c` (sieve search over all τ ≤ T), `nonsq_check.c` (independent checker of its output),
`nonsq_extra.py` (per-τ search with more pairs), `nonsq_small_check.py` (checks against Brief 46/59 data),
`nonsq_full_pairs.py` (§3), `nonsq_stats.py` (§5). Data: `notes/nonsq-data/`.

    gcc -O3 -march=native -o ns scripts/analysis/nonsq_sieve.c -lm && ./ns 10000000 60 /tmp/h7.txt
    python3 scripts/analysis/nonsq_extra.py 9121 393465 1663300 2018241 6940609 7126596   # the 6 left
    gcc -O2 -o nc scripts/analysis/nonsq_check.c && (cat /tmp/h7.txt; <the 6 lines "tau a c Z">) | ./nc 10000000
    gcc -O2 -o za scripts/analysis/zlists_all.c && ./za 200 > /tmp/all.txt
    python3 scripts/analysis/nonsq_small_check.py /tmp/all.txt notes/zlists-data/zlists.txt

## 0. Summary

(★) 4μk·abc = μa + μc + ab + τbc, a, b, c, k, μ ≥ 1, a + τc = μZ. An exceptional prime of τ is an odd prime
ℓ ∤ τ with some ℓ^t in the Z-list (Brief 46). Brief 55 (Lean): ℓ exceptional ⇒ (τ/ℓ) = −1, so squares have none.

| | statement | status |
|---|---|---|
| Lemma 1 | Z is in the Z-list of τ ⟺ ∃ a, c ≥ 1, d \| a + c with Z \| a + τc and 4ac \| Z + d | paper (elementary); checked as a bijection on all 10,023 solutions for τ ≤ 200 |
| Thm 2 | every τ ≡ 2, 3 (mod 4), τ ≡ 5 (mod 8) or τ ≡ 8, 12 (mod 16) has an exceptional prime ℓ ≤ 2τ + 1, a prime factor of τ + 1, 2τ + 1 or τ/2 + 1 (density 3/4 of all τ) | paper (elementary, no Dirichlet) |
| Thm 3 | the non-square τ ≤ x with no exceptional prime number O_A(x/(log x)^A) for every A | paper (large sieve; standard inputs) |
| Comp | every non-square τ ≤ 10⁸ has an exceptional prime | computed-bounded (check program independent to 10⁷) |
| Open | the remaining classes τ ≡ 1 (mod 8), 4 (mod 16), 0 (mod 16) (density 1/4, all squares lie here) | open |

So the converse of Brief 55 is **proved for three quarters of all τ, for almost all τ in a strong sense, and
checked to 10⁸; it is not proved in general.** Dirichlet's theorem is not the missing ingredient: for a fixed
τ the Z-list is finite (Z ≤ (τ+1)(3τ+1)/4, Brief 59), so the question is whether one of finitely many numbers
a + τc has a prime factor in a given set of classes, which no standard conjecture is known to settle (§4).

## 1. Lemma 1: the Z-list as a divisor condition (paper)

**Lemma 1.** Let τ, Z ≥ 1. The tuples (μ, k, a, b, c) solving (★) with a + τc = μZ correspond bijectively to
the tuples (a, c, d) with a, c, d ≥ 1, d | a + c, Z | a + τc and 4ac | Z + d, via

  μ = (a + τc)/Z,  k = (Z + d)/(4ac),  b = (a + c)/d;  conversely d = 4kac − Z.

*Proof.* Substituting a + τc = μZ in (★): μa + μc + ab + τbc = μa + μc + bμZ, so (★) is μ·(4kabc) = μ(a + c + bZ),
i.e. b(4kac − Z) = a + c. Given a solution, d := 4kac − Z is a positive divisor of a + c with 4ac | Z + d.
Given (a, c, d), the formulas give positive integers (k ≥ 1 because 4ac | Z + d > 0) and b(4kac − Z) = bd = a + c. ∎

Checked [computed]: every one of the 10,023 solutions with μ | a + τc for τ ≤ 200 (`zlists_all.c`) has d ≥ 1,
d | a + c, b = (a + c)/d, and the Z-lists rebuilt from them equal `zlists-data/zlists.txt`.

Write S(a, c) = {−d mod 4ac : d | a + c, gcd(d, 4ac) = 1}. Lemma 1 says: **every prime power ℓ^t with ℓ odd,
ℓ^t | a + τc and ℓ^t mod 4ac ∈ S(a, c) is in the Z-list of τ** (ℓ ∤ τ is automatic when ℓ ∤ a: ℓ | a + τc and ℓ | τ
would give ℓ | a). Conversely every exceptional prime arises this way.

*Remark.* "4ac | ℓ + d, d | a + c" is exactly the Type II divisor condition of Erdős–Straus for n = ℓ
(SUMMARY §1, with (a, b, e) = (a, c, d)). So ℓ is exceptional for τ iff ℓ has a Type II representation
(a, c, d) with a/c ≡ −τ (mod ℓ). Brief 55 then says −a/c is never a square mod ℓ for such a representation,
which is the classical fact that the classes −d mod 4ac (d | a + c) contain no squares.

**Brief 46/59's families in this form.** Brief 46's τ = 4s − 1 family (1, 1, s, 2s + 1, s + 1) is
(a, c, d) = (s, s + 1, 1) with Z = a + τc = (τ² + 6τ + 1)/4. Brief 59's Thm 3 case μ = 1, j = 1, m = 2 is the same
family with general k. The family Z = 2τ + 1 (τ ≡ 3 mod 4) is (a, c, d) = (1, 2, 1).

## 2. Theorem 2: three quarters of all τ (paper)

**Theorem 2.** Let τ ≥ 1.
1. If τ ≡ 2 (mod 4) or τ ≡ 5 (mod 8), every prime ℓ ≡ 3 (mod 4) dividing τ + 1 is exceptional, and there is one.
2. If τ ≡ 3 (mod 4), every prime ℓ ≡ 5, 7 (mod 8) dividing 2τ + 1 is exceptional, and there is one.
3. If τ ≡ 8, 12 (mod 16), every prime ℓ ≡ 5, 7 (mod 8) dividing τ/2 + 1 is exceptional, and there is one.

In each case ℓ ≤ 2τ + 1 and the solution of (★) is explicit.

*Proof.* Existence: in case 1, the odd part of τ + 1 is ≡ 3 (mod 4) (τ + 1 ≡ 3 mod 4, resp. τ + 1 = 2(4m + 3)),
so it has a prime factor ≡ 3 (mod 4). In case 2, N = 2τ + 1 ≡ 7 (mod 8), so the Jacobi symbol (−2/N) = −1;
(−2/·) is multiplicative and (−2/ℓ) = −1 exactly for ℓ ≡ 5, 7 (mod 8), so some prime factor is ≡ 5, 7 (mod 8).
In case 3, N = τ/2 + 1 ≡ 5, 7 (mod 8) and the same argument applies.

Exceptional: apply Lemma 1 with Z = ℓ and
1. (a, c) = (1, 1), N = τ + 1: S(1, 1) = {3} mod 4 (d = 1). Solution (μ, k, a, b, c) = ((τ+1)/ℓ, (ℓ+1)/4, 1, 2, 1).
2. (a, c) = (1, 2), N = 1 + 2τ: S(1, 2) = {7, 5} mod 8 (d = 1, 3). Solution ((2τ+1)/ℓ, (ℓ+d)/8, 1, 3/d, 2).
3. (a, c) = (2, 1), N = 2 + τ = 2(τ/2 + 1): S(2, 1) = {7, 5} mod 8. Solution ((τ+2)/ℓ, (ℓ+d)/8, 2, 3/d, 1).

In all three ℓ is odd and a ∈ {1, 2}, so ℓ ∤ a and hence ℓ ∤ τ. ∎

Checked [computed]: for all 150 τ ≤ 200 in these classes, every prime the theorem names is in Brief 46's
Z-list, and each constructed tuple satisfies (★). The classes contain no squares (squares are 0, 1, 4, 9 mod 16),
as Brief 55 requires. In the sieve run of §5, every τ ≤ 10⁸ in these classes is resolved by one of the three pairs.

## 3. Why this stops at class B (paper + computed)

Call **class B** the τ ≡ 1 (mod 8), τ ≡ 4 (mod 16) and τ ≡ 0 (mod 16) (density 1/4; all squares are here).

The argument of Theorem 2 needs a pair (a, c) for which S(a, c) is the *whole* set
NR(a, c) = {x mod 4ac : (−ac/x) = −1}. For a prime ℓ | a + τc (ℓ ∤ 2acτ) one only knows (−ac/ℓ) = (τ/ℓ), so
a character argument can force a prime factor into NR(a, c), never into a proper subset of it.
* S(a, c) ⊆ NR(a, c) always (this is Brief 55's theorem through Lemma 1). Equality holds, among coprime
  pairs with a, c < 40, **only for (1, 1), (1, 2), (2, 1)** [computed, `nonsq_full_pairs.py`].
* For these three pairs and τ in class B the forcing symbol is +1: τ ≡ 1 (8) gives odd part of τ + 1 ≡ 1 (4),
  2τ + 1 ≡ 3 (16), τ + 2 ≡ 3 (8); τ ≡ 4 (16) gives τ + 1 ≡ 5 (16), 2τ + 1 ≡ 1 (8), τ/2 + 1 ≡ 3 (8);
  τ ≡ 0 (16) gives τ + 1 ≡ 1 (16), 2τ + 1 ≡ 1 (8), τ/2 + 1 ≡ 1 (8) [paper]. So the three pairs give an even
  number (possibly zero) of good prime factors.

So for class B no fixed finite set of pairs can work for every τ by a parity argument, and no single pair
works by any argument: e.g. (1, 1) fails whenever the odd part of τ + 1 has only prime factors ≡ 1 (mod 4),
which happens for ≍ x/√(log x) of the τ ≤ x in class B (Landau). Class B is exactly where squares live; the
2-adic part of τ alone cannot separate squares from non-squares there, and the odd part would need pairs
(a, c) with a ranging over a non-residue class mod τ, which are not full.

## 4. Theorem 3: almost all τ (paper) and what a full proof would need

**Theorem 3.** For every A > 0, #{τ ≤ x : τ not a square, τ has no exceptional prime} ≪_A x/(log x)^A.

*Proof (sketch; standard sieve inputs).* Fix a finite set P of coprime pairs with distinct ratios a/c. For a
prime ℓ larger than every a, c and every |ac′ − a′c| (pairs in P), put
Ω(ℓ) = {−a·c⁻¹ mod ℓ : (a, c) ∈ P, ℓ mod 4ac ∈ S(a, c)}; the residues are distinct, so ω(ℓ) = |Ω(ℓ)| ≤ |P|.
If τ mod ℓ ∈ Ω(ℓ), then ℓ | a + τc and ℓ ∈ S(a, c), so ℓ is exceptional for τ (Lemma 1). Hence every τ without
an exceptional prime avoids Ω(ℓ) for all such ℓ ≤ Q. By the prime number theorem in progressions to the fixed
moduli 4ac, ω has mean κ(P) = Σ_{(a,c)∈P} |S(a, c)|/φ(4ac) over primes. The large sieve (Montgomery) bounds the
count by (x + Q²)/L(Q) with L(Q) = Σ_{q≤Q} μ²(q) ∏_{ℓ|q} ω(ℓ)/(ℓ − ω(ℓ)) ≫ (log Q)^{κ(P)} (Wirsing-type mean
value bound); take Q = √x. Since |S(a, c)| ≥ 1 and Σ_{coprime a,c} 1/φ(4ac) ≥ Σ 1/(4ac) diverges, P can be chosen
with κ(P) ≥ A. ∎

With P = {(1, 1)} alone this is the elementary bound ≪ x/√(log x) (τ + 1 with no prime factor ≡ 3 mod 4).
Nothing here uses Dirichlet beyond fixed moduli; the bound is ineffective only through the sieve constants.

**What a proof for every τ needs.** For a fixed τ the question is finite: is some prime power ℓ^t with
ℓ^t | a + τc and ℓ^t ∈ S(a, c), for some 4ac ≤ ℓ^t + a + c ≤ (τ+1)(3τ+1)/4 + a + c? Brief 59's bounds make this
a statement about O(τ²) explicit numbers. Dirichlet (primes in a progression) does not apply, because the
prime must *divide* a given number; a quadratic-form version (Z represented by a form) only restates Lemma 1.
It has the same shape as Erdős–Straus itself (Remark in §1: ℓ needs a Type II representation with a prescribed
ratio −a/c ≡ τ mod ℓ), and like (H_e) we know of no standard conjecture (GRH, Schinzel, Elliott–Halberstam)
that implies it. [heuristic] The expected number of hits grows (Brief 46: ~10 exceptional primes per τ near 200;
§5: survival after K pairs falls like a power of log τ), so the statement is expected to be true.

## 5. Computation (computed-bounded)

`nonsq_sieve.c T 60` sieves a + τc over all τ ≤ T for the first 60 coprime pairs (ordered by 4ac) and records
the first odd prime power ℓ^t | a + τc with ℓ^t mod 4ac ∈ S(a, c), ℓ ∤ τ. Leftovers go to `nonsq_extra.py`
(all coprime pairs with 4ac ≤ 4000, exact factorisation, (★) checked for the tuple).

* **T = 10⁷** (32 s): 6 non-squares left after 60 pairs, all resolved by `nonsq_extra.py`
  (`extra-1e8.txt`). `nonsq_check.c` independently checks all 9,996,838 hits (Z | a + τc, Z an odd prime power
  ℓ^t with ℓ ∤ τ, d | a + c with 4ac | Z + d, (★) for the built tuple in 128-bit) and that every non-square
  τ ≤ 10⁷ occurs: **0 missing**. No square τ is ever hit (as Brief 55 requires).
* **T = 10⁸** (6 min, log `sieve-1e8-log.txt`): 12 non-squares left after 60 pairs, all resolved by
  `nonsq_extra.py` (largest pair needed (1, 44), 4ac = 176). **Every non-square τ ≤ 10⁸ has an exceptional
  prime** [computed-bounded; hits to 10⁸ produced by the sieve program, independently re-checked to 10⁷].
  Again no square is hit.
* τ ≤ 200: every hit is in Brief 46's Z-list (`nonsq_small_check.py`, plus the 10⁴ hits in `hits-1e4.txt`).

Fraction of class-B τ ≤ X not resolved by the first K pairs (`stats-1e7.txt`):

| X | K = 1 | K = 3 | K = 10 | K = 20 | K = 40 |
|---|---|---|---|---|---|
| 10⁵ | 0.383 | 0.069 | 0.0064 | 0.00049 | 0.00008 |
| 10⁶ | 0.354 | 0.056 | 0.0038 | 0.00025 | 0.00004 |
| 10⁷ | 0.328 | 0.045 | 0.0025 | 0.00015 | 0.00001 |

(all class-B non-squares pooled; the four class-B residues behave alike, see `stats-1e7.txt`). The slow decay in X at fixed K is the
(log X)^{−κ} of Theorem 3. Class-A τ are always resolved by K ≤ 3, as Theorem 2 says.

## 6. Not done / follow-ups

* Class B for every τ: open (§4).
* Lean: Lemma 1 and Theorem 2 are elementary and short (Theorem 2 needs "N ≡ 3 mod 4 has a prime factor
  ≡ 3 mod 4" and multiplicativity of (−2/·), both in Mathlib via `jacobiSym`). With `hard_of_starFree`'s chain
  in reverse they would give: for τ in class A, an explicit prime ℓ ≤ 2τ + 1 where the (★) route is silent.
  Not attempted (paper brief).
* Whether ξ_ℓ(τ) is actually covered by a witness at these exceptional primes (Briefs 43/44 for τ ≤ 13) is
  not addressed; this note is about the (★) obstruction only, not the conjecture.
