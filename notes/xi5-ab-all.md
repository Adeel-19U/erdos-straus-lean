# Type ab at every level, in Lean (brief 17)

Branch `delegate/xi5-ab-all`, from `delegate/xi5-lean` (cc2e557). New files:
`optimality/Xi5/ABAll.lean`, `optimality/Xi5/WitnessAll.lean`. Build with
`cd optimality && lake build Xi5.WitnessAll` (about 11 s on 2 cores once Mathlib is fetched;
it does not need the generated level files `Xi5/L*.lean`).

Labels: **[Lean]** proved in Lean, standard axioms only; **[paper]**, **[computed]** as in
`notes/xi5-all-levels.md` (branch research-notes).

## 1. What is proved [Lean]

```
theorem Xi5.xi_not_in_ab {τ : ℕ} (hτ : 1 ≤ τ ∧ τ ≤ 7) (F : Fam) (hF : F.Pos) (hab : F.IsAB)
    (n : ℕ) (hn : Agrees τ F.modulus n) : ¬ F.Mem n
theorem Xi5.xi_inv_not_in_ab   -- the same with AgreesInv τ (the point ξ(τ⁻¹))
theorem Xi5.xi5_not_in_ab, xi7_not_in_ab, xi5_inv_not_in_ab, xi7_inv_not_in_ab
theorem Xi5.no_witness_all {τ : ℕ} (hτ : 1 ≤ τ ∧ τ ≤ 7) {M n : ℕ} (hM : 0 < M)
    (hn : Agrees τ M n) (w : Wit) : witOK (n % M) M w = false
theorem Xi5.no_witness_inv_all -- the same for ξ(τ⁻¹)
```

* `Fam.IsAB` is type ab: II1, I4, and I2 with 17 ∤ f (the brief's list). `Fam`, `Fam.Mem`,
  `Fam.modulus`, `Agrees` are those of brief 8 (`Xi5/Families.lean`), unchanged.
* `AgreesInv τ m n`: τn ≡ 1 modulo the 17-part of m and n ≡ 1 modulo the rest, i.e. the class
  n mod m contains ξ(τ⁻¹) (new definition, in `ABAll.lean`).
* **No level bound**: the modulus of F is arbitrary, any v₁₇(m) ≥ 0. So ξ₅, ξ₇, ξ(5⁻¹), ξ(7⁻¹)
  lie in no type-ab family class at all. This is Theorem 3.4 of `notes/xi5-all-levels.md`, now
  [Lean]; it no longer depends on the [paper] bounds or the [computed] enumeration there.
* Bonus, at no cost: the same for every target 1 ≤ τ ≤ 7 (the finite check passes for all
  seven).
* `no_witness_all`: no Type I or Type II witness of the main project's `witOK` passes on the
  class of a number agreeing with ξ(τ) (or ξ(τ⁻¹)) modulo M, for **any** M. This lifts brief 8's
  `no_witness` (which needs v₁₇(M) ≤ 5) to all moduli. `famOK` kinds 5–10 are still not linked
  (as in brief 8).

`#print axioms` for all eight theorems: `[propext, Classical.choice, Quot.sound]`. No `sorry`,
no `native_decide`; the finite check is `decide +kernel`.

What is *not* proved: types B and ad at levels above 5 (Lean) / 13 and 9 (computed). The
combined Lean statement is therefore: ξ₅, ξ₇ are in no type-ab class (any level) and in no
family class at all with v₁₇ ≤ 5. As always, this is about the covering method, not the
conjecture.

## 2. The proof (`Xi5/ABAll.lean`)

1. **Shape** (`ab_mem_false`). A type-ab class at level j (P = 17^j, rest Q, 17 ∤ Q) with a
   point gives a, b, e ≥ 1, 4ab = PQ, Q ∣ e + 1, e ∣ a + b and P ∣ e + τ (target τ) or
   P ∣ τe + 1 (target τ⁻¹). II1 and I2 with 17 ∤ f (f ∣ Q, as in `fam_I2`) give the first form
   for ξ(τ) and the second for ξ(τ⁻¹); I4 the other way round (`tgt_add`, `tgt_mul`).
2. **Lemma 2.1** (`ab_shape_all`). a = 17^α a₁, b = 17^β b₁, WLOG α ≤ β; then Q = 4a₁b₁,
   e + 1 = 4a₁b₁k, and 17 ∤ e when j ≥ 1. α = β is impossible (e ≤ a₁ + b₁ < 4a₁b₁ − 1).
   Otherwise c₁e = a₁ + Zb₁ with Z = 17^(β−α), 17 ∣ Z, Z ∣ P.
3. **Elimination (★).** Target τ: Z ∣ a₁ + τc₁ = μZ and
   4μk·a₁b₁c₁ = μa₁ + μc₁ + a₁b₁ + τb₁c₁, with 17μ ∣ a₁ + τc₁. Target τ⁻¹: Z ∣ τa₁ + c₁, the
   same equation with a₁ and c₁ exchanged. One core lemma, `star_false`, covers both.
4. **Bounds** (`star_bounds`, `b_bound`), for 1 ≤ τ ≤ 7: 4μkb ≤ 2μ + 8b gives μ ≤ 4, k ≤ 2;
   a, c ≥ 3 is impossible. With x = min(a, c) ≤ 2, y the other and G = 4μkx − λ (λ the
   coefficient of by), the identity (Gy − λ'x)(Gb − μ) = μx(G + λ') with both factors positive
   gives b ≤ μ + μx + μxλ' ≤ 68. (The note's §3.3 has b ≤ 90 by a slightly different route.)
   y is then determined: y = x(μ + λ'b)/(Gb − μ) (`solve_lin`), so y need not be bounded.
5. **Finite check** (`starCheck`, `starCheck_le7`). For μ ≤ 4, k ≤ 2, b ≤ 68, x ≤ 2 and both
   cases (a = x or c = x), compute y and reject 17μ ∣ a + τc: 2 × 1,088 cases per τ, evaluated
   by `decide +kernel` for τ = 1, …, 7 (well under a second).

The Lean check only shows that no solution has 17 ∣ Z. As a cross-check [computed], the same
enumeration in Python lists all solutions of (★) with μ ∣ a + τc: 7 for τ = 5 with
Z ∈ {2, 3, 6, 7, 8, 12} and 11 for τ = 7 with Z ∈ {2, 5, 10, 11, 15, 18, 22, 23, 30, 44},
exactly the lists of `notes/xi5-all-levels.md` §3.4.

## 3. Other changes

* `Agrees.of_dvd` and `Agrees.coprime` moved from `Xi5/Witness.lean` to `Xi5/WitnessAll.lean`
  (Witness imports it); statements unchanged.
* `optimality/Xi5.lean` imports `Xi5.WitnessAll`.

## 4. How to check

```
git fetch origin delegate/xi5-ab-all && git checkout delegate/xi5-ab-all
cd optimality && lake exe cache get && lake build Xi5.WitnessAll   # prints the axioms
lake build Xi5                                                     # whole library
```

Measured here (2 cores, 8 GB): `lake build Xi5.WitnessAll` from a clean `ABAll`/`WitnessAll`
11.4 s wall, peak RSS 2.0 GB (the new files themselves: about 8 s and 1 s). Whole `Xi5` library
from scratch (with the Mathlib cache): 4,088 s (68 min) wall, peak RSS 3.0 GB, all 13
`#print axioms` lines standard.
