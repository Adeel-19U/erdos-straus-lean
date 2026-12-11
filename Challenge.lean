module

public section

/-!
# Mordell's and Ionascu–Wilson's theorems on the Erdős–Straus equation (Palomar Challenge)

The Erdős–Straus conjecture (Erdős problem 242) says that for every integer n > 2 there are
natural numbers 1 ≤ x < y < z with 4/n = 1/x + 1/y + 1/z. It is open. Combining classical
polynomial identities, Mordell (*Diophantine Equations*, Academic Press, 1969, pp. 287–290)
showed that it holds for every n outside six residue classes mod 840, namely
1, 121, 169, 289, 361 and 529, all of which are squares mod 840.

Ionascu and Wilson (*On the Erdős–Straus conjecture*, arXiv:1001.1100, 2010, Theorems 2.1 and
2.2) sharpened it: outside 12 classes mod 1320, and outside 34 classes mod 9240, every n has a
solution. Their theorems are phrased for primes with a second part for all n; they are stated
here for all n > 2, with their exceptional classes written out.

This file states these three theorems, and nothing else is claimed. The statements use only
Lean core: `Nat` and `Rat`, Lean core's rationals (written `ℚ` in Mathlib), in the same form as
`Erdos242.erdos_242` in Google DeepMind's formal-conjectures. `4 / n` is division in `Rat`
with `n` cast from `Nat`, so it is the rational number 4/n. The proof is in `Solution.lean`
and the `ErdosStraus` library; the README gives an informal account of it.
-/

namespace ErdosStraus

/-- **Mordell's theorem.** For every natural number n > 2 whose remainder on division by 840
is not 1, 121, 169, 289, 361 or 529, there are natural numbers 1 ≤ x < y < z with
4/n = 1/x + 1/y + 1/z. -/
theorem mordell (n : Nat) (hn : 2 < n) (h : n % 840 ∉ [1, 121, 169, 289, 361, 529]) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z := by
  sorry

/-- **Ionascu–Wilson, Theorem 2.1.** For every natural number n > 2 whose remainder on
division by 1320 is not in the list below, there are natural numbers 1 ≤ x < y < z with
4/n = 1/x + 1/y + 1/z. -/
theorem ionascu_wilson_1320 (n : Nat) (hn : 2 < n)
    (h : n % 1320 ∉ [1, 49, 169, 289, 361, 529, 721, 841, 889, 961, 1081, 1201]) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z := by
  sorry

/-- **Ionascu–Wilson, Theorem 2.2.** For every natural number n > 2 whose remainder on
division by 9240 is not in the list below, there are natural numbers 1 ≤ x < y < z with
4/n = 1/x + 1/y + 1/z. -/
theorem ionascu_wilson_9240 (n : Nat) (hn : 2 < n)
    (h : n % 9240 ∉ [1, 169, 289, 361, 529, 841, 961, 1369, 1681, 1849, 2041, 2209, 2521, 2641, 2689,
      2809, 3361, 3481, 3529, 3721, 4321, 4489, 5041, 5161, 5329, 5569, 6169, 6241, 6889,
      7561, 7681, 7921, 8089, 8761]) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z := by
  sorry

end ErdosStraus
