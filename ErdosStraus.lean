module

public import ErdosStraus.Basic
public import ErdosStraus.Distinct
public import ErdosStraus.Congruence
public import ErdosStraus.Poly
public import ErdosStraus.Check
public import ErdosStraus.Mordell
public import ErdosStraus.Subclasses
public import ErdosStraus.Certificates
public import ErdosStraus.Reduction

@[expose] public section

/-!
# Erdős–Straus in Lean 4: summary of results

Internally `ES n` means 4/n = 1/x + 1/y + 1/z for some positive integers x, y, z, written
without division. `ES_iff_rat` proves that this is the statement with fractions, and
`ES_iff_distinct_rat` that for n ≥ 3 the denominators can be taken distinct.

The headline theorems below are stated exactly in the form of Google DeepMind's
formal-conjectures (`Erdos242.erdos_242`): n > 2, natural numbers 1 ≤ x < y < z, and
`(4 / n : ℚ) = 1 / x + 1 / y + 1 / z` (`Rat` is Lean core's rationals; Mathlib writes it `ℚ`).
None of them depends on trusting `ES`.
-/

/-- **Mordell's theorem**: the conjecture holds for every n > 2 outside six residue
classes mod 840. -/
theorem erdos_242_mordell (n : Nat) (hn : 2 < n) (h : n % 840 ∉ [1, 121, 169, 289, 361, 529]) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z :=
  (ES_iff_distinct_rat hn).mp (mordell n (by omega) h)

/-- **Verified range**: the conjecture holds for every 2 < n < 100,380,000. -/
theorem erdos_242_upto (n : Nat) (hn : 2 < n) (h : n < 100380000) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z :=
  (ES_iff_distinct_rat hn).mp (ES_upto n (by omega) h)

/-- **Reduction to primes**: the conjecture follows from the case of primes in the six
residue classes mod 840 left by Mordell's theorem. -/
theorem erdos_242_of_primes
    (h : ∀ p, IsPrime p → p % 840 ∈ [1, 121, 169, 289, 361, 529] →
      ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : Rat) = 1 / x + 1 / y + 1 / z) :
    ∀ n : Nat, 2 < n →
      ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z := by
  intro n hn
  apply (ES_iff_distinct_rat hn).mp
  refine reduction_to_primes (fun p hp he => ?_) n (by omega)
  have h3 : 3 ≤ p := by
    have : p % 840 ≠ 2 := by simp [EXC] at he; omega
    have := hp.1; omega
  exact (ES_iff_distinct_rat h3).mpr (h p hp he)

/-- The conjecture as defined here is exactly formal-conjectures' `erdos_242`. -/
theorem conjecture_iff_erdos_242 : ErdosStrausConjecture ↔
    ∀ n : Nat, 2 < n →
      ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z := by
  constructor
  · intro h n hn; exact (ES_iff_distinct_rat hn).mp (h n (by omega))
  · intro h n hn
    if h2 : n = 2 then subst h2; exact ES_even 1 (by decide)
    else exact (ES_iff_distinct_rat (by omega)).mpr (h n (by omega))

#print axioms erdos_242_mordell
#print axioms erdos_242_upto
#print axioms erdos_242_of_primes
#print axioms conjecture_iff_erdos_242
#print axioms ES_covered
#print axioms ES_typeI_cong
#print axioms ES_typeII_cong
