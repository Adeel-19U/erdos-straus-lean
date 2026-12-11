module

public import ErdosStraus

@[expose] public section

/-!
# Proofs of the advertised statements (Palomar Solution)

Each statement in `Challenge.lean` is restated here word for word and proved from the
`ErdosStraus` library. Comparator checks that the statements match and that only the
standard axioms are used.
-/

namespace ErdosStraus

theorem mordell (n : Nat) (hn : 2 < n) (h : n % 840 ∉ [1, 121, 169, 289, 361, 529]) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z :=
  _root_.erdos_242_mordell n hn h

theorem verified_range (n : Nat) (hn : 2 < n) (h : n < 100380000) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z :=
  _root_.erdos_242_upto n hn h

theorem reduction_to_primes
    (h : ∀ p : Nat, 2 ≤ p → (∀ m : Nat, m ∣ p → m = 1 ∨ m = p) →
      p % 840 ∈ [1, 121, 169, 289, 361, 529] →
      ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : Rat) = 1 / x + 1 / y + 1 / z) :
    ∀ n : Nat, 2 < n →
      ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z :=
  _root_.erdos_242_of_primes fun p hp he => h p hp.1 hp.2 he

end ErdosStraus
