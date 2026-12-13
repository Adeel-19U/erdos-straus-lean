# Class B: τ ≡ 1 (mod 8), 4 (mod 16), 0 (mod 16) (Brief 68)

Follows `notes/nonsq.md` (Brief 64); notation from there: (★), Lemma 1, S(a, c), class A / class B.
Labels: **paper** (argument written here, not formalised), **computed** (exact), **computed-bounded**, **heuristic**.
Nothing here is in Lean.

Programs (in `scripts/analysis/`), data in `notes/nonsq-b-data/`:

    python3 scripts/analysis/nonsq_b.py 200 notes/zlists-data/zlists.txt   # Thm 4 vs Brief 46's Z-lists (instant)
    python3 scripts/analysis/nonsq_b.py 1000000                            # 26 s -> thm4-1e6.txt
    gcc -O2 -o nbf scripts/analysis/nonsq_b_full.c && ./nbf 6000 100 3000   # 3 s -> full-residues.txt

## 0. Summary

| | statement | status |
|---|---|---|
| Lemma A | an explicit family of Type II representations: if j = 4abk − 1 divides bℓ + a and b \| a + (bℓ + a)/j, then ℓ is exceptional for every τ ≡ −j (mod ℓ) | paper (one line) |
| Thm 4 | for r = p/q in {1, 2, 1/2, 4, 1/4, 3, 1/3, 7, 1/7, 15, 1/15}: if the Jacobi symbol (−pq / N\*) = −1, N\* = (qτ + p) with the primes of 2pq removed, then some prime factor of N\* is exceptional for τ | paper (elementary, no Dirichlet) |
| Cor 5 | a class-B τ has an exceptional prime if τ ≡ 2 (mod 3), or (τ/7) = −1, or (τ/15) = −1, or τ ≡ 20 (mod 32). This is 11/15 of class B. Thm 4 as a whole covers about 89% of class B | paper; the 89% is computed (τ ≤ 10⁶) |
| Comp | the 11 residues of Thm 4 are the only "full" ones among p/q with p, q ≤ 100 and n, 1/n with n ≤ 3000 (primes ℓ < 6000) | computed-bounded |
| No-go | an argument of Theorem 2/4 type (one linear form qτ + p, residue classes, characters) works only for full r; several forms don't help each other | paper (short; it covers only this kind of argument) |
| τ → τ/4 | "ℓ exceptional for τ′ ⇒ ℓ exceptional for 4τ′" is false (τ′ = 7, ℓ = 11) | computed |
| Open | class B in general. The residue left by Thm 4 (about 11% of class B) contains every square, so no congruence condition can close it | open |

Together with Theorem 2: **every non-square τ outside a set of density about 1/4 · 0.106 ≈ 2.7% has an exceptional prime by
an elementary explicit argument** [paper; the density is computed]. For Cor 5 alone, the exact density is
1/4 · 4/15 = 1/15.

## 1. Lemma A: one more family of Type II representations (paper)

**Lemma A.** Let a, b, k ≥ 1, j = 4abk − 1, and ℓ an odd prime with ℓ ∤ j. Suppose j | bℓ + a. Put c = (bℓ + a)/j and suppose
b | a + c. Put d = (a + c)/b. Then 4ack = ℓ + d, d | a + c, and a ≡ jc (mod ℓ). So by Lemma 1 (Z = ℓ), ℓ is in the
Z-list of every τ ≡ −j (mod ℓ). Since ℓ ∤ j, also ℓ ∤ τ, so ℓ is an exceptional prime of τ.

*Proof.* b·4ack = c(j + 1) = bℓ + a + c = b(ℓ + d), so 4ack = ℓ + d. Also a − jc = a − (bℓ + a) = −bℓ. ∎

In fact every Type II representation has this shape: with b = (a + c)/d, the equation 4ack = ℓ + d becomes
c(4abk − 1) = bℓ + a, so a/c ≡ 4abk − 1 (mod ℓ). Lemma A is the case where we fix j = 4abk − 1 and ask for the
congruence ℓ ≡ −a/b (mod j). (Brief 64's d = 1 family is the case b = a + c.)

Lemma 1 is symmetric in a and c. So E(ℓ) := {τ mod ℓ : ℓ is exceptional for τ, using Z = ℓ} is closed under x ↦ 1/x.

## 2. Theorem 4: the eleven full residues (paper)

For a rational r = p/q (gcd(p, q) = 1), let P_r be the set of odd primes ℓ ∤ pq with −r ∈ E(ℓ), that is, ℓ is exceptional
for every τ ≡ −p/q (mod ℓ). By Brief 55 (through Lemma 1), every ℓ ∈ P_r has (−pq/ℓ) = −1. Call r **full** if
P_r = NR_r := {odd ℓ ∤ pq : (−pq/ℓ) = −1}.

**Proposition.** The eleven residues 1, 2, 1/2, 4, 1/4, 3, 1/3, 7, 1/7, 15, 1/15 are full.

*Proof.* Inverses follow from the symmetry, so we only need 1, 2, 4, 3, 7, 15. In each case ℓ is an odd prime ∤ pq with
(−pq/ℓ) = −1. The representations below are for Z = ℓ:

* r = 1, 2: Theorem 2 of `nonsq.md`. ℓ ≡ 3 (mod 4) uses (a, c, d) = (1, 1, 1). ℓ ≡ 5, 7 (mod 8) uses (2, 1, d) with d = 3, 1.
* r = 4: (−4/ℓ) = −1 means ℓ ≡ 3 (mod 4). Take (a, c, d) = (1, (ℓ + 1)/4, 1). Then 4ac = ℓ + 1, and
  1 + τ(ℓ + 1)/4 ≡ 1 − 4 · 4⁻¹ ≡ 0 (mod ℓ) for τ ≡ −4. Here c depends on ℓ: this is the "a, c depending on τ" of the brief.
* r = 3: (−3/ℓ) = −1 means ℓ ≡ 2 (mod 3). Apply Lemma A with (a, b, k) = (1, 1, 1): j = 3 | ℓ + 1.
  This gives (a, c, d) = (1, (ℓ + 1)/3, (ℓ + 4)/3).
* r = 7: (−7/ℓ) = (ℓ/7) = −1 means ℓ ≡ 3, 5, 6 (mod 7). Apply Lemma A with abk = 2:
  (1, 1, 2) for ℓ ≡ 6; (2, 1, 1) for ℓ ≡ 5; (1, 2, 1) for ℓ ≡ 3. In the last case c = (2ℓ + 1)/7 is odd, so 2 | 1 + c.
* r = 15: (−15/ℓ) = (ℓ/15) = −1 means ℓ ≡ 7, 11, 13, 14 (mod 15). Apply Lemma A with abk = 4:
  (1, 1, 4) for ℓ ≡ 14; (4, 1, 1) for ℓ ≡ 11; (2, 1, 2) for ℓ ≡ 13; (1, 2, 2) for ℓ ≡ 7, with c = (2ℓ + 1)/15 odd. ∎

Why these j: when j ≡ 3 (mod 4), Lemma A covers the classes ℓ ≡ −a/b (mod j) with ab | (j + 1)/4. For j = 3, 7, 15 these are
exactly the non-residue classes of (−j/·). For j = 11 they are 3 of the 5 (7, 8, 10 but not 2, 6). For j = 31 they are
the 5 classes −2^i, out of 15.

**Theorem 4.** Let τ ≥ 1, let r = p/q be one of the eleven, let N = qτ + p, and let N\* be N with every prime factor of 2pq
removed. If the Jacobi symbol (−pq / N\*) = −1, then N\* has a prime factor ℓ with (−pq/ℓ) = −1, and every such ℓ is an
exceptional prime of τ, with the explicit solution of (★) from the Proposition and Lemma 1.

*Proof.* (−pq/·) is multiplicative on odd numbers coprime to pq, so some prime ℓ | N\* has (−pq/ℓ) = −1. Then
ℓ ∈ NR_r = P_r, and τ ≡ −p/q (mod ℓ) because ℓ | qτ + p. ∎

Theorem 2 of `nonsq.md` is the case r ∈ {1, 2, 1/2}.

**Corollary 5 (class B).** A τ in class B has an exceptional prime in each of these cases:
1. τ ≡ 2 (mod 3), with a prime ℓ ≡ 2 (mod 3) dividing τ + 3. In class B, τ + 3 is 4·odd (τ odd) or odd (4 | τ), so
   N\* ≡ τ + 3 ≡ 2 (mod 3), and (−3/N\*) = (N\*/3) = −1.
2. (τ/7) = −1, with a prime ℓ ≡ 3, 5, 6 (mod 7) dividing τ + 7. Here (−7/N\*) = (N\*/7) = (N/7) = (τ/7), since (2/7) = 1.
   This case needs no 2-adic condition, so it holds for **every** τ, not only class B.
3. (τ/15) = −1 (Jacobi symbol), with a prime ℓ | τ + 15 with (ℓ/15) = −1. Same argument, since (2/15) = 1. This also holds
   for every τ.
4. τ ≡ 20 (mod 32), with a prime ℓ ≡ 3 (mod 4) dividing τ + 4 = 8·(4u + 3).

*Density.* Case 4 is 1/8 of class B. Cases 1–3 miss τ mod 105 with probability
(1/3)(4/7) + (1/3)(3/5)(4/7) = 32/105, independently of the 2-adic class. So Cor 5 covers 11/15 of class B
(1 − 32/105 for τ ≡ 1 (8) and τ ≡ 0 (16); 1 − 16/105 for τ ≡ 4 (16)). Computed at 10⁶: 0.698, 0.698, 0.851; overall 0.736.
The full Theorem 4 also uses the cases 3 | τ, 5 | τ, 7 | τ, where N\* loses a factor 3, 5 or 7. For example, if τ = 3u with
u ≡ 1 (mod 3), then (τ + 3)/3 ≡ 2 (mod 3). Then r = 3 and r = 7 each fire on exactly half of class B [paper], and r = 15 on about half (0.502 [computed]). With these
cases, Thm 4 covers **0.894 of class B at τ ≤ 10⁶** (0.878, 0.878, 0.941 by class, `thm4-1e6.txt`). The forms
1, 2, 1/2, 1/4, 1/3, 1/7, 1/15 never fire in class B. For 1/7 and 1/15 this is because N ≡ 1 (mod 7, resp. 15) and 2 is a
square there. For 1/3, v₂(3τ + 1) is even in class B. For 1/4, 4τ + 1 ≡ 1 (mod 4).

*Checks.* [computed] For every τ ≤ 10⁶ and every r that fires, `nonsq_b.py` takes every prime ℓ | N\* with
(−pq/ℓ) = −1 (5,026,145 pairs), builds the (a, c, d) of the Proposition, and checks Lemma 1's conditions and (★) for
(μ, k, a, b, c) in exact integers. It also checks that no square τ is ever forced (Brief 55) and that Cor 5 ⇒ Thm 4 on
class B. For τ ≤ 200, every named prime is in Brief 46's Z-list (`zlists-data/zlists.txt`). For τ ≤ 10⁴, all 41,899 named
primes < 6000 lie in the independently enumerated table E(ℓ) of `nonsq_b_full.c`, and every resolved τ is in
`nonsq-data/hits-1e4.txt`.

## 3. Why the construction stops here (paper + computed)

**Only eleven full residues** [computed-bounded]. `nonsq_b_full.c` enumerates E(ℓ) for all primes ℓ < 6000 (all Type II
representations with Z = ℓ). It tests every coprime p/q with p, q ≤ 100, and n and 1/n for n ≤ 3000. Exactly the eleven
above are full, and there are no near misses (no r fails at only 1 or 2 primes) (`full-residues.txt`). Caveat: the test uses
only Z = ℓ, not prime powers ℓ^t, t ≥ 3. Those could in principle rescue single primes, but cannot change a whole residue
class mod 4ac, because ℓ^t ≡ ℓ · (ℓ²)^{(t−1)/2}.

**No-go for character arguments** [paper]. Fix one form N = qτ + p and any modulus M. Suppose an argument shows "some prime
ℓ | N\* lies in a set C of classes mod M, all of whose primes are in P_r", using only N\* mod M and multiplicativity. Then
C ⊇ G \ H for a subgroup H of G = (ℤ/M)^× with N\* ∉ H. But P_r ⊆ NR_r = G \ K, where K is the kernel of (−pq/·)
(Brief 55). So G \ H ⊆ G \ K, hence K ⊆ H, so H = K, and C ⊇ NR_r means r is full. With several forms
N₁, …, N_s (the brief's "products of two pairs"), distinct forms share only the finitely many primes dividing p_iq_j − p_jq_i.
The class data of the forms are then independent. An assignment of "bad" prime classes that is consistent for each form
separately is consistent for all of them together, so the argument must already succeed for one form. So **Theorem 4 is
the most that residue-class + character arguments on linear forms give**. Pairs (a, c) that depend on τ do not escape this
either: every exceptional ℓ comes from some ratio a/c ≡ −τ (mod ℓ), and a fixed form needs a full r. A proof for all of
class B needs input about the prime factors of qτ + p beyond their residue classes. This is the same obstruction as in
`nonsq.md` §4 (it is Erdős–Straus-shaped).

**Squares.** The uncovered set must contain every square, since squares have no exceptional prime (Brief 55). The square
classes are exactly what Cor 5 leaves: τ ≡ 0, 1 (mod 3), (τ/7) ≠ −1, (τ/15) ≠ −1, τ ≢ 20 (mod 32). So no finite list of
congruence conditions can finish class B. A proof has to use non-squareness through some prime q with (τ/q) = −1. Thm 4
does this for q = 3, 5, 7 and the 2-adic part, and §3 says the method cannot reach a general q.

**Reduction τ → τ/4** [computed]. False in the strong form. From Brief 46's Z-lists (τ ≤ 200), exceptional primes of τ′ that
are not exceptional for 4τ′ include τ′ = 7: {11, 23}; 8: {19}; 10: {17}; 11: {13}; 15: {19, 23, 47, 79}. It fails for 31
of the 50 τ′ ≤ 50, so E(ℓ) is not closed under multiplication by 4. The reduction is not needed for Cor 5.2/5.3, which are
2-adically blind, nor for Cor 5.1 inside class B. One correct partial transfer: if τ′ ≡ 5 (mod 8), then every prime
ℓ ≡ 3 (mod 4) dividing τ′ + 1 is exceptional for 4τ′ (r = 4). That is Cor 5.4.

## 4. What is left

* Class-B τ in the residue of Thm 4: about 10.6% of class B at 10⁶. The fraction is stable in X: it depends only on
  τ's 2-, 3-, 5- and 7-adic digits. The first are 105, 240, 385, 585, 708, 736, 753, 889, 897, 1009. All are resolved by the
  computation of `nonsq.md` §5 (every non-square ≤ 10⁸).
* Theorem 3 of `nonsq.md` (almost all τ, large sieve) is unchanged. Thm 4 sharpens only the explicit part.
* Lean: Lemma A, the Proposition and Theorem 4 are elementary. Each case is a congruence check plus multiplicativity of a
  Jacobi symbol, so they fit Brief 67's setting. Not attempted here.
