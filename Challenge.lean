module

public section

/-!
# Advertised statements (Palomar Challenge)

Partial results on the Erdős–Straus conjecture (Erdős problem 242): for every integer n > 2
there are natural numbers 1 ≤ x < y < z with 4/n = 1/x + 1/y + 1/z. The conjecture itself is
open and is not claimed here.

Statements use only Lean core: `Nat`, and `Rat` (Lean core's rationals, written `ℚ` in
Mathlib), in the same form as `Erdos242.erdos_242` in Google DeepMind's formal-conjectures.
The proofs are in `Solution.lean` and the `ErdosStraus` library.
-/

namespace ErdosStraus

/-- **Mordell's theorem.** The conjecture holds for every n > 2 whose remainder mod 840 is
not one of the six classes 1, 121, 169, 289, 361, 529. -/
theorem mordell (n : Nat) (hn : 2 < n) (h : n % 840 ∉ [1, 121, 169, 289, 361, 529]) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z := by
  sorry

/-- **Verified range.** The conjecture holds for every n with 2 < n < 100,380,000. -/
theorem verified_range (n : Nat) (hn : 2 < n) (h : n < 100380000) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z := by
  sorry

/-- **Reduction to primes.** If the conjecture holds for every prime p in the six classes
mod 840 left by Mordell's theorem, it holds for every n > 2. Primality is written out:
p ≥ 2 and every divisor of p is 1 or p. -/
theorem reduction_to_primes
    (h : ∀ p : Nat, 2 ≤ p → (∀ m : Nat, m ∣ p → m = 1 ∨ m = p) →
      p % 840 ∈ [1, 121, 169, 289, 361, 529] →
      ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : Rat) = 1 / x + 1 / y + 1 / z) :
    ∀ n : Nat, 2 < n →
      ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z := by
  sorry

end ErdosStraus
