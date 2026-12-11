module

public import ErdosStraus

@[expose] public section

/-!
# Proof of the advertised statement (Palomar Solution)

The statement in `Challenge.lean` is restated here word for word and proved from the
`ErdosStraus` library (`erdos_242_mordell` in `ErdosStraus.lean`). Comparator checks that the
statements match and that only the standard axioms are used.
-/

namespace ErdosStraus

theorem mordell (n : Nat) (hn : 2 < n) (h : n % 840 ∉ [1, 121, 169, 289, 361, 529]) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z :=
  _root_.erdos_242_mordell n hn h

end ErdosStraus
