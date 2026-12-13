# The sharp bound for (★) (Brief 59)

Labels: **Lean** (branch `delegate/sharp-bound-lean`, file `optimality/Xi5/SharpBound.lean`),
**paper** (argument written here), **computed** (complete enumeration, τ ≤ 200),
**heuristic**.

Programs: `scripts/analysis/zlists_all.c` (every solution of (★), τ ≤ T, from the complete box of
`zlists.md` §1) and `scripts/analysis/sharp_bound_check.py` (checks everything below against it
and against `zlists-data/zlists.txt`).

    gcc -O2 -o za scripts/analysis/zlists_all.c && ./za 200 > /tmp/all.txt
    python3 scripts/analysis/sharp_bound_check.py /tmp/all.txt notes/zlists-data/zlists.txt

## 0. Summary

(★) 4μk·abc = μa + μc + ab + τbc, a, b, c, k, μ ≥ 1, a + τc = μZ.

| | statement | status |
|---|---|---|
| Thm 1 | every solution has **4Z ≤ (τ+1)(3τ+1)**; equality for every τ ≡ 3 (mod 4) | **Lean** (`star_Z_sharp`, `star_sharp_attained`) |
| Thm 2 | τ ≢ 3 (mod 4) ⇒ **4Z ≤ (τ+2)(2τ+1)**; equality for every τ ≡ 2 (mod 4) | **Lean** (`star_sharp_ne3`, `…_attained`) |
| Cor | τ ≥ 1, ℓ prime, 4ℓ > (τ+1)(3τ+1) ⇒ ξ_ℓ(τ), ξ_ℓ(τ⁻¹) in no witness class | **Lean** (`tau_hard_sharp`) |
| Thm 3 | Z odd, gcd(Z, a) = 1, τ ≥ 3 ⇒ **4Z ≤ τ² + 6τ + 1**; equality for τ ≡ 3 (mod 4) | paper (τ ≥ 7) + computed (3 ≤ τ ≤ 200) |
| Cor 3 | τ ≥ 3: every exceptional prime ℓ ∤ 2τ has 4ℓ ≤ τ² + 6τ + 1; so τ is hard at every prime ℓ with 4ℓ > τ² + 6τ + 1 | paper (τ ≥ 7) + computed |

So the brief's "largest Z ≈ τ²/4" needs a correction: the largest **Z** is (τ+1)(3τ+1)/4 ≈ 3τ²/4
(Thm 1, sharp), attained by Z = s(3τ + 1), which is composite. The largest **odd prime power not
dividing a** (in particular the largest exceptional prime) is (τ² + 6τ + 1)/4 ≈ τ²/4 (Thm 3, sharp).
Brief 45's bound τ(4τ + 1) is off by a factor 16/3 for Z and 16 for the exceptional primes.

## 1. Normal form (Lean: `star_jD`)

From (★), c(4μkab − μ − τb) = a(μ + b) > 0, so D := 4μkab − μ − τb ≥ 1 and then j := 4μka − τ ≥ 1. So

  (1) 4μka = τ + j,  D = jb − μ ≥ 1,  cD = a(μ + b),  μZ = a + τc.

Two consequences, both elementary (multiply out):

  (2) jc ≤ a(jμ + μ + 1), hence c ≤ a(2μ + 1)   [jcD = a(jμ + μ) + aD ≤ a(jμ + μ + 1)D]  (`star_c_le_small`)
  (3) if j = μ + i, i ≥ 1: ic ≤ a(μ + 1)          [(μ+1)D − i(μ+b) = μ(μ+i+1)(b−1) ≥ 0]  (`star_c_le_big`)

and a ≤ τ (Brief 45, `star_a_le`), 4μa ≤ τ + j (k ≥ 1).

## 2. Theorem 1: 4(a + τc) ≤ μ(τ + 1)(3τ + 1) (Lean: `star_sharp`)

* **j ≤ μ.** By (2) c ≤ a(2μ+1), and 4μa ≤ τ + μ. So 4μ(a + τc) ≤ (τ+μ)(1 + (2μ+1)τ) ≤ μ²(τ+1)(3τ+1),
  the last step term by term (2μ + 1 ≤ 3μ², 1 + μ + 2μ² ≤ 4μ², μ ≤ μ²). Equality needs μ = 1,
  j = 1, k = 1, b = 2.
* **j > μ, μ ≥ 2.** By (3) and 4μa ≤ τ + μ + i: 4μc·i ≤ (μ+1)(τ+μ+i) ≤ i(μ+1)(τ+μ+1), so
  4μc ≤ (μ+1)(τ+μ+1); with a ≤ τ, 4μ(a + τc) ≤ 4μτ + τ(μ+1)(τ+μ+1), and
  μ²(τ+1)(3τ+1) − [that] = τ²(3μ²−μ−1) + τ(3μ²−6μ−1) + μ² > 0 for μ ≥ 2. (Z ≤ (3τ² + 17τ)/16.)
* **μ = 1, j = 2.** c ≤ 2a, 4a ≤ τ + 2: 4Z ≤ (τ+2)(2τ+1) ≤ (τ+1)(3τ+1) for τ ≥ 2; τ = 1 is impossible
  (4ka = 3).
* **μ = 1, j ≥ 3.** (j−1)c ≤ 2a ≤ (τ+j)/2 gives 4c ≤ τ + 3, so 4Z ≤ 4τ + τ(τ+3) ≤ (τ+1)(3τ+1).

**Sharp.** For τ = 4s − 1, (μ,k,a,b,c) = (1,1,s,2,3s): both sides of (★) are 24s², and
Z = s(3τ + 1) = (τ+1)(3τ+1)/4 (`star_sharp_attained`). So for τ ≡ 3 (mod 4) this is the exact
maximum of the Z-list.

**Theorem 2** (Lean: `star_sharp_ne3`). The only case reaching (τ+1)(3τ+1) needs μ = j = 1, i.e.
4k·a = τ + 1, impossible for τ ≢ 3 (mod 4). Redoing the other cases with target (τ+2)(2τ+1): the case
μ = 1, j = 2 gives it exactly; the others are smaller (μ²(τ+2)(2τ+1) minus the case bound is
τ²(2μ²−2μ−1) + τ(3μ²−μ−1) + 2μ² − μ for j ≤ μ, μ ≥ 2, and τ²(2μ²−μ−1) + τ(4μ²−6μ−1) + 2μ² for j > μ ≥ 2).
Attained for τ = 4s − 2 by (1,1,s,1,2s) (`star_sharp_ne3_attained`).

**Exact maxima [computed, τ ≤ 200].** max Z = (τ+1)(3τ+1)/4 for every τ ≡ 3 and (τ+2)(2τ+1)/4 for
every τ ≡ 2 (mod 4) (as proved). For τ ≡ 1 (mod 4) the data give max Z = (τ+1)(τ+3)/4 (from
(1,1,(τ+3)/4,1,(τ+3)/4)) for every τ ≡ 1 (mod 4) up to 197, but the μ ≥ 2 cases above are not sharp
enough to prove it. For τ ≡ 0 (mod 4) the maximum depends on τ mod 12 and is not
simple; for τ ≡ 8 (mod 12) it is (τ+4)(2τ+3)/12, from (1,1,(τ+4)/4,1,(τ+4)/6), for every such τ ≤ 200.

## 3. Lean corollary: the sharp threshold for hardness (Lean: `tau_hard_sharp`)

`hard_of_starFree` runs Brief 45's chain (abL_shape → family classes → witnesses) for any hypothesis
`StarFree τ ℓ` (no solution of (★) has Z a positive power of ℓ). With Thm 1, every prime ℓ with
4ℓ > (τ+1)(3τ+1) satisfies it (and ℓ ∤ 4τ), so

  **τ ≥ 1, ℓ prime, 4ℓ > (τ+1)(3τ+1) ⇒ NoWitnessAt ℓ τ ∧ NoWitnessAtInv ℓ τ**,

plus Brief 37's corollaries (`tau_infinite_primes_no_small_witness_sharp`, `tau_inv_…_sharp`).
This is the best threshold the size of Z alone can give (Thm 1 is attained); the next step needs
arithmetic, which is Thm 3.

## 4. Theorem 3: odd Z prime to a (paper)

**Claim.** If (★) holds with μ | a + τc, Z odd, gcd(Z, a) = 1 and τ ≥ 3, then 4Z ≤ τ² + 6τ + 1.

In the application Z = ℓ^t with ℓ an odd prime, ℓ ∤ τ and ℓ > τ ≥ a, so the hypotheses hold.

From (1), μZ·D = aD + τcD = a(D + τ(μ + b)); since gcd(a, Z) = 1, **a | μD**. Write μD = am (m ≥ 1).
Then c = μ(μ + b)/m and

  (4) Z = a/μ + τ(μ + b)/m.

* **μ = 1, j = 1.** D = b − 1 = am, c = a + 2/m, so m ∈ {1, 2}. With 4ka = τ + 1:
  m = 1 gives Z = 4ka² + 2τ, even (excluded); m = 2 gives c = a + 1, b = 2a + 1 and
  **Z = 4ka² + τ = (τ+1)²/(4k) + τ ≤ (τ² + 6τ + 1)/4**, equality iff k = 1. This is Brief 46's family
  (1, 1, s, 2s+1, s+1). (The m = 1 solution (1, 1, s, s+1, s+2), Z = (τ² + 10τ + 1)/4, exists and is
  always even.)
* **μ = 1, j ≥ 2.** D = am, b = (am + 1)/j, c = a/j + (j+1)/(jm), so with 4a ≤ τ + j and m ≥ 1:
  Z = a(1 + τ/j) + τ(j+1)/(jm) ≤ (τ+j)²/(4j) + τ(j+1)/j. For 2 ≤ j ≤ τ this is convex in j, so at most
  max((τ² + 16τ + 4)/8, 2τ + 1); for j ≥ τ use a ≤ τ: Z ≤ 2a + τ + 1 ≤ 3τ + 1. Both are
  ≤ (τ² + 6τ + 1)/4 for τ ≥ 7.
* **μ = 2, j = 1.** D = b − 2, 2D = am, c = a + 4a/D = a + 8/m, so m | 8; 8ka = τ + 1 (τ odd) and
  Z = 4ka² + 4τ/m: m = 1, 2 give Z even, m = 8 gives τ/2 ∉ ℤ, m = 4 gives
  Z = 4ka² + τ ≤ (τ+1)²/16 + τ.
* **μ ≥ 3, j = 1.** (2) gives Z ≤ (τ+1)(1 + (2μ+1)τ)/(4μ²) ≤ (τ+1)(7τ+1)/36. (No arithmetic needed.)
* **2 ≤ j ≤ μ.** From (2), c ≤ a(μ + (μ+1)/j) ≤ a(3μ+1)/2, and a ≤ (τ+μ)/(4μ):
  Z ≤ (τ+μ)(2 + (3μ+1)τ)/(8μ²) ≤ (7τ² + 16τ + 4)/32.
* **j > μ ≥ 2.** Z ≤ (3τ² + 17τ)/16 (§2).

All bounds are ≤ (τ² + 6τ + 1)/4 for τ ≥ 7, which proves the claim for τ ≥ 7 [paper]. For
3 ≤ τ ≤ 200 the claim, and every case formula above (the value of m, the forms of Z), is checked
on all solutions [computed, 3602 solutions with Z odd and prime to a]. τ = 2 is a real exception:
(1,1,1,1,2) has Z = 5 > 17/4.

**Corollary 3.** For τ ≥ 3, every odd prime ℓ ∤ τ with some ℓ^t in the Z-list has
4ℓ ≤ 4ℓ^t ≤ τ² + 6τ + 1 (if ℓ ≤ τ this is trivial; if ℓ > τ ≥ a, Thm 3 applies). So
max E(τ) ≤ (τ² + 6τ + 1)/4, with equality exactly when τ ≡ 3 (mod 4) and (τ² + 6τ + 1)/4 is prime
(25 of the 50 such τ ≤ 199, Brief 46). Every τ ≥ 3 is hard at every prime ℓ with 4ℓ > τ² + 6τ + 1
[paper for τ ≥ 7; computed for τ ≤ 200; Lean for τ ≤ 13 through Brief 39's exact lists].

## 5. Not done

* Thm 3 is not in Lean. It plugs into `hard_of_starFree` directly (the `∃ t, Z = ℓ^t` hypothesis
  gives gcd(Z, 2a) = 1 when ℓ > τ is odd); the work is the divisibility a | μD and the six cases,
  roughly the size of `star_sharp` plus the m | 2, m | 8 case splits. Small τ (3 ≤ τ ≤ 6) would need
  either Brief 39's tables or a sharper j ≥ 2 estimate.
* Exact maxima for τ ≡ 0, 1 (mod 4) (computed pattern for τ ≡ 1 only).
* Everything here is about the covering method (sizes of witnesses), not the conjecture.
