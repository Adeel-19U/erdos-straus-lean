import Optimality.WitnessLowerGR

/-!
# Bridge to a third-party Lean theorem on many small squares (Brief 95)

`github.com/amrehan/paley-nonresidue` (commit `8f9ddd8`, 24 Nov 2026) states, in
`Unconditional/Unconditional.lean`,

```lean
theorem Paley.many_squares_unconditional (X : ℝ) :
    ∃ p : ℕ, p.Prime ∧ X < p ∧ p % 8 = 1 ∧
      ∀ n : ℕ, 0 < n → (n : ℝ) ≤ Real.log p * Real.log (Real.log p) / 8 → IsSquare (n : ZMod p)
```

(Montgomery's 1971 argument, with GRH for primitive Dirichlet L-functions discharged by
L. Alpöge's Lean archive `leanprover-community/riemann-hypothesis`, commit `f28a764`, Lean 4.33.1,
Mathlib `0df444a`). That development needs about 110 GB of disk to build, so it is **not** imported
or built here, and its theorem is **not** proved here. Alpöge's proof of GRH for Dirichlet
L-functions is machine-checked but unrefereed.

This file only restates the same mathematical statement against our Mathlib, as explicit `Prop`s,
and proves what follows from it:

* `ManySquares c`: for every real `X` there is a prime `p > X`, `p ≡ 1 (mod 8)`, such that every
  `1 ≤ n ≤ c · log p · log log p` is a square mod `p`.
* `PaleyManySquaresThirdParty`: the third-party statement, character for character (with `/ 8`).
  `manySquares_of_paleyThirdParty`: it is `ManySquares (1/8)`.
* `hypN2Mont_of_manySquares`: `ManySquares c → HypN2Mont c` (same `c`: the least non-residue is
  not a square, so it exceeds `c log p log log p`).
* `hard_witness_lower_of_paleyThirdParty`: **if** the third-party theorem holds, infinitely many
  hard primes (`p % 840 ∈ EXC`) have every witness with `ab ≥ (1/8) log p log log p` and
  `M ≥ (1/8) log p log log p`.

Nothing here is an axiom; the third-party theorem is a hypothesis of every result.
-/

namespace ErdosStrausOptimality

/-- **(ManySquares c)**: for every real `X` there is a prime `p > X`, `p ≡ 1 (mod 8)`, such that
every `1 ≤ n ≤ c · log p · log log p` is a square mod `p`. An explicit hypothesis, not an axiom. -/
def ManySquares (c : ℝ) : Prop :=
  ∀ X : ℝ, ∃ p : ℕ, p.Prime ∧ X < p ∧ p % 8 = 1 ∧
    ∀ n : ℕ, 0 < n → (n : ℝ) ≤ c * Real.log p * Real.log (Real.log p) → IsSquare (n : ZMod p)

/-- **The statement of `Paley.many_squares_unconditional`** (github.com/amrehan/paley-nonresidue,
commit `8f9ddd8`), copied verbatim. It is proved there (Lean 4.33.1, Mathlib `0df444a`, on top of
Alpöge's unrefereed Lean proof of GRH for Dirichlet L-functions); it is **not** proved in this
repository and is used here only as a hypothesis. -/
def PaleyManySquaresThirdParty : Prop :=
  ∀ X : ℝ, ∃ p : ℕ, p.Prime ∧ X < p ∧ p % 8 = 1 ∧
    ∀ n : ℕ, 0 < n → (n : ℝ) ≤ Real.log p * Real.log (Real.log p) / 8 → IsSquare (n : ZMod p)

/-- The third-party statement is `ManySquares (1/8)`. -/
theorem manySquares_of_paleyThirdParty (h : PaleyManySquaresThirdParty) : ManySquares (1 / 8) := by
  intro X
  obtain ⟨p, hp, hXp, hp8, hsq⟩ := h X
  refine ⟨p, hp, hXp, hp8, fun n hn hle => hsq n hn ?_⟩
  linarith

/-- **`ManySquares c → HypN2Mont c`.** The least non-residue `n₂(p)` is positive and not a square,
so it exceeds `c · log p · log log p`; and `p ≡ 1 (mod 8)` gives `p ≡ 1 (mod 4)`. -/
theorem hypN2Mont_of_manySquares {c : ℝ} (h : ManySquares c) : HypN2Mont c := by
  intro X
  obtain ⟨p, hp, hXp, hp8, hsq⟩ := h X
  refine ⟨p, by exact_mod_cast hXp, hp, by omega, ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  show c * Real.log p * Real.log (Real.log p) ≤ (n2 p : ℝ)
  rw [n2_eq]
  by_contra hlt
  push Not at hlt
  exact (legendreSym.eq_neg_one_iff' p).mp (leastNonRes_spec hp2)
    (hsq _ (leastNonRes_prime hp2).pos hlt.le)

/-- `ManySquares c` with `c > 0` gives the witness lower bound of `hard_witness_lower_Mont`. -/
theorem hard_witness_lower_of_manySquares {c : ℝ} (hc : 0 < c) (h : ManySquares c) :
    Set.Infinite {p : ℕ | p.Prime ∧ p % 840 ∈ EXC ∧ ∀ (M : ℕ) (w : Wit), 0 < M →
      witOK (p % M) M w = true →
        c * Real.log p * Real.log (Real.log p) ≤ w.2.1 * w.2.2.1 ∧
        c * Real.log p * Real.log (Real.log p) ≤ M} :=
  hard_witness_lower_Mont hc (hypN2Mont_of_manySquares h)

/-- **Conditional on the third-party theorem** `Paley.many_squares_unconditional` (not proved
here): infinitely many hard primes `p` have every witness `(k, a, b, c)`, at every modulus
`M > 0`, with `(1/8) log p log log p ≤ a b` and `(1/8) log p log log p ≤ M`. -/
theorem hard_witness_lower_of_paleyThirdParty (h : PaleyManySquaresThirdParty) :
    Set.Infinite {p : ℕ | p.Prime ∧ p % 840 ∈ EXC ∧ ∀ (M : ℕ) (w : Wit), 0 < M →
      witOK (p % M) M w = true →
        1 / 8 * Real.log p * Real.log (Real.log p) ≤ w.2.1 * w.2.2.1 ∧
        1 / 8 * Real.log p * Real.log (Real.log p) ≤ M} :=
  hard_witness_lower_of_manySquares (by norm_num) (manySquares_of_paleyThirdParty h)

end ErdosStrausOptimality
