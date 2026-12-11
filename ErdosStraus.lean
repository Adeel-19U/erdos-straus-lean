import ErdosStraus.Basic
import ErdosStraus.Congruence
import ErdosStraus.Poly
import ErdosStraus.Check
import ErdosStraus.Mordell
import ErdosStraus.Subclasses
import ErdosStraus.Certificates
import ErdosStraus.Reduction

/-!
# Erdős–Straus in Lean 4: summary of results

`ES n` means 4/n = 1/x + 1/y + 1/z for some positive integers x, y, z
(`ES_iff_rat` proves the whole-number definition is exactly this, in Lean's rationals).

* `mordell`             : every n ≥ 2 outside six residue classes mod 840 satisfies `ES n`.
* `ES_covered`          : adds subclasses of those six classes mod 840·q, q prime in 11..43.
* `ES_upto`             : every 2 ≤ n < 100,380,000 satisfies `ES n`.
* `reduction_to_primes` : the conjecture follows from `ES p` for primes p in the six classes.
* `ES_typeI_cong`, `ES_typeII_cong` : the two congruence tests.
* `conjecture_iff_rat`  : the conjecture as defined here is the usual one, with fractions.

The main results restated with fractions, so they can be read without trusting `ES`:
-/

theorem mordell_rat (n : Nat) (h : 2 ≤ n) (hn : n % 840 ∉ EXC) :
    ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : Rat) / n = 1 / x + 1 / y + 1 / z :=
  (ES_iff_rat (by omega)).mp (mordell n h hn)

theorem upto_rat (n : Nat) (h : 2 ≤ n) (hn : n < 100380000) :
    ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : Rat) / n = 1 / x + 1 / y + 1 / z :=
  (ES_iff_rat (by omega)).mp (ES_upto n h hn)

theorem reduction_to_primes_rat
    (h : ∀ p, IsPrime p → p % 840 ∈ EXC →
      ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : Rat) / p = 1 / x + 1 / y + 1 / z) :
    ErdosStrausConjectureRat :=
  conjecture_iff_rat.mp (reduction_to_primes fun p hp he =>
    (ES_iff_rat (by have := hp.1; omega)).mpr (h p hp he))

#print axioms conjecture_iff_rat
#print axioms mordell_rat
#print axioms ES_covered
#print axioms upto_rat
#print axioms reduction_to_primes_rat
#print axioms ES_typeI_cong
#print axioms ES_typeII_cong
