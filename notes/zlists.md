# Z-lists and exceptional primes for τ ≤ 200 (Brief 46)

Labels: **Lean** (on a branch or main), **paper** (argument written here, not formalised),
**computed** (exact enumeration, complete because of the stated bounds), **computed-bounded**
(exhaustive only inside a box), **heuristic**.

Programs: `scripts/analysis/zlists.c` (the enumeration), `scripts/analysis/zlists_check.c`
(independent bounded check), `scripts/analysis/zlists_stats.py` (statistics).
Data: `notes/zlists-data/zlists.txt` (every τ: exact Z-list, exceptional primes, one solution
(μ, k, a, b, c) per Z), `summary.csv`, `table.md` (readable table).

## 0. What is computed

Briefs 36/39 (`Xi5/ThreeFiveHard.lean`, `Xi5/HardResidues.lean`). `abL_shape` (Lean, `TwoHard.lean`,
any τ) reduces "a type-ab family class at ℓ contains ξ_ℓ(τ) or ξ_ℓ(τ⁻¹)" to a solution of

  (★) 4μk·abc = μa + μc + ab + τbc,  a, b, c, k, μ ≥ 1,  a + τc = μZ,  Z = ℓ^t, t ≥ 1,

for primes ℓ ∤ 4τ. So the **Z-list** of τ is the set of all Z = (a + τc)/μ over solutions of (★)
with μ | a + τc, and the **exceptional primes** are

  E(τ) = {2} ∪ {primes dividing τ} ∪ {ℓ prime : ℓ^t is in the Z-list for some t ≥ 1}.

Outside E(τ) the argument shows ξ_ℓ(τ) and ξ_ℓ(τ⁻¹) lie in no witness class. **Lean** for τ ≤ 13
only (Brief 39). For 13 < τ ≤ 200 the hardness outside E(τ) is **paper + computed**: the reduction is
Lean for every τ, but the finiteness bound `star_bounds13` is only for τ ≤ 13 (generalising it is
Brief 45). At the exceptional primes nothing is claimed either way. The same list serves τ and τ⁻¹.
All of this is about the covering method, not about the conjecture.

## 1. The enumeration is complete (paper)

Let m = min(a, c). Since a, c ≥ m, each term of the right side of (★) is at most (its coefficient) ·
ac/m, so

  (N) 4μk·b·m ≤ 2μ + (τ + 1)b.

With k, m, b ≥ 1 this gives μ ≤ (τ + 1)/2, and every (μ, k, m) has 4μkm ≤ τ + 1 + 2μ; if
4μkm > τ + 1 it also gives b ≤ 2μ/(4μkm − τ − 1). ABAll's `b_bound` (**Lean**, any τ) gives
b ≤ μ(1 + 2a) when a = m and b ≤ μ(1 + c + cτ) when c = m. For each (μ, k, m, b) in this finite box,
(★) is linear in the remaining variable (c if a = m, a if c = m), so `zlists.c` solves for it and
checks the equation exactly (128-bit). The Z-list of every τ is therefore finite and the program
lists all of it [computed]. Run time: 0.3 s for all τ ≤ 200.

**Checks.**
* `zlists.c` reproduces Brief 39's Lean table for τ = 1..13 **exactly** (Z-lists and exceptional
  lists, every row).
* `zlists_check.c` uses a different parametrisation and none of the bounds: μ ≤ τ + 1, k ≤ τ + 1,
  a, c ≤ 3000, solve for b. For every τ ≤ 200 it finds exactly the same Z-lists
  [computed-bounded; agrees with the complete enumeration].
* Every Z in the lists comes with a solution (μ, k, a, b, c) in `zlists.txt`, so the lists are
  exact, not just upper bounds.

## 2. Results (computed, τ ≤ 200)

### Growth

| τ | mean #Z | max #Z | mean # new exceptional ℓ | median largest ℓ ∈ E | largest ℓ ∈ E |
|---|---|---|---|---|---|
| 1–25 | 9.4 | 37 | 3.2 | 23 | 167 |
| 26–50 | 22.2 | 72 | 5.6 | 101 | 439 |
| 51–100 | 36.1 | 116 | 8.0 | 239 | 2399 |
| 101–150 | 50.5 | 152 | 9.7 | 501 | 5623 |
| 151–200 | 63.9 | 172 | 10.8 | 781 | 8647 |

("new" means not 2 and not dividing τ.)

* **List length.** It grows roughly linearly: a least-squares line for τ ≥ 20 is #Z ≈ 0.29τ + 13,
  with large scatter (the squares have short or empty lists; the longest list is 172, at τ = 200).
  At most 22 exceptional primes for any τ ≤ 200 (τ = 119).
* **Largest Z.** max Z ≤ 0.77τ² for every 50 ≤ τ ≤ 200. (§1 only gives O(τ⁴): in case c = m, a ≤ m(μ + τb) with b ≤ μ(1 + m + mτ).)
* **Largest exceptional ℓ: about τ²/4, from one family.** For τ = 4s − 1,

    (μ, k, a, b, c) = (1, 1, s, 2s + 1, s + 1),  Z = 4s² + 4s − 1 = (τ² + 6τ + 1)/4

  solves (★) for every s ≥ 1 [paper: both sides equal 4s(s + 1)(2s + 1); checked symbolically].
  So whenever (τ² + 6τ + 1)/4 is prime, it is an exceptional prime of τ. That happens for 25 of the 50
  values τ ≡ 3 (mod 4) up to 199, and each time it is the largest element of E(τ) [computed]. Examples:
  τ = 11 → 47, τ = 23 → 167, τ = 183 → 8647. Whether this prime occurs infinitely often is a
  Bunyakovsky-type question (open; heuristic: yes, about C·X/log X of the τ ≤ X).
  By residue of τ mod 4 (τ ≥ 50), the median of (largest ℓ)/τ² is 0.022, 0.012, 0.049 and 0.117 for
  τ ≡ 0, 1, 2, 3. So the largest exceptional prime is of order τ² at most and often much smaller.

### Which τ are hard at every ℓ ∤ 2τ? Exactly the squares (τ ≤ 200)

* **The τ ≤ 200 whose Z-list contains no power of an odd prime are exactly the 14 squares**
  1, 4, 9, …, 196 [computed]. The same 14 are the τ with E(τ) = {2} ∪ {primes dividing τ}, i.e. hard
  at every prime ℓ ∤ 2τ. Every non-square τ ≤ 200 has at least one new exceptional prime.
* For the squares the lists have a clear shape [computed]: **even squares have an empty Z-list**
  (4, 16, 36, 64, 100, 144, 196); **for odd squares every Z is ≡ 2 (mod 4)** (1, 9, 25, …, 169).
* **Quadratic character [computed].** In all 1,684 cases where a Z-list contains a power ℓ^t of an odd
  prime ℓ ∤ τ, τ is a quadratic **non-residue** mod ℓ. No exceptions. This explains the squares
  result: if this held for all τ, a square τ (a residue mod every ℓ ∤ τ) could have no such Z.
  It also fits what is already known. If τ is a residue mod ℓ, then ξ_ℓ(τ) is the square of a unit,
  and `Limit.lean` (**Lean**) already shows no finite list of polynomially solvable classes covers
  it. So the exceptional primes are exactly where the (★) argument and the square obstruction are
  both silent. A proof of "ℓ^t in the Z-list ⇒ (τ/ℓ) = −1" was not found. The identity
  (4kab − 1)(4kbc − 1) = 4kb²Z + 1 (from (★) with a + τc = μZ) gives only τY² + (τ+1)Y + 1 ≡ 0
  (mod ℓ^t) with Y = 4kbc − 1, which is not a quadratic-character condition by itself.
  The Jacobi symbol of τ over the odd part of a general (non-prime-power) Z is +1 in 1,399 of 7,833
  cases, so the statement is specific to prime powers.

### Is any τ covered at infinitely many ℓ?

**No τ ≤ 200 is exceptional at infinitely many ℓ** [paper + computed]. Every Z-list is finite (§1),
so E(τ) is finite. The largest element is 8647 (τ = 183), and every τ ≤ 200 has max E(τ) ≤ 2τ²
(equality only at τ = 1). Since a witness class through ξ_ℓ(τ) needs ℓ ∈ E(τ) (the reduction is Lean),
no τ ≤ 200 can be covered at infinitely many ℓ by this route. In fact the bounds of §1 give
finiteness for every τ ≥ 1, with Z = O(τ⁴) (paper). The Lean statement for τ > 13 needs the general
bound lemma (Brief 45). Whether ξ_ℓ(τ) is actually covered at an exceptional (τ, ℓ) is a separate
question (Briefs 43, 44 for τ ≤ 13).

## 3. Not done

* No Lean: the lists for τ > 13 are not checked by `decide`. With the bounds of §1 the checks would be
  larger than `starZCheck`'s box but small (the enumeration takes milliseconds per τ), so a
  `starZCheck` with τ-dependent bounds is feasible once Brief 45 proves (N) in general.
* The quadratic-character observation and the even-square / odd-square shapes are not proved.
* Whether the family Z = (τ² + 6τ + 1)/4 is ever covered at its prime is not checked.
