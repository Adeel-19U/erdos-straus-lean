import Xi5.Main
import Optimality.FamLink

/-!
# No tree reason covers a class agreeing with ξ₅ or ξ₇ (v₁₇(M) ≤ 5) (Brief 29)

`Optimality/FamLink.lean` turns every reason that the tree checker `entryOK` accepts (nonzero
kind, residue prime to the modulus) into an Elsholtz–Tao family class `Fam` whose modulus divides
the level's modulus. With `xi5_not_in_family` / `xi7_not_in_family` (`Xi5/Main.lean`):

* `entryOK_not_xi5`, `entryOK_not_xi7`: for every modulus M > 0 with v₁₇(M) ≤ `maxLevel` (= 5),
  no reason of nonzero kind (Type I / II witnesses, divisors, all six `famLinOK` families) passes
  `entryOK M exc` on the class of a number that agrees with ξ₅ (resp. ξ₇) modulo M.

Exclusions (kind 0) are not reasons and are not covered. For type ab
(kinds 1, 2, 8, and 6 with 17 ∤ f) the level bound is not needed: `entryOK_not_xi_ab`.
This is a statement about the covering method, not about the Erdős–Straus conjecture.
-/

namespace Xi5

open ErdosStrausOptimality.FamLink

/-- If the checks pass up to `maxLevel` for ξ(u), no tree reason of nonzero kind covers a class
agreeing with ξ(u) at a modulus with v₁₇ ≤ `maxLevel`. -/
theorem entryOK_not_xi_of_good {u M n : ℕ} {exc : NatTree} {w : Wit} (hu : ¬ 17 ∣ u)
    (hgood : ∀ j, j ≤ maxLevel → Good j u) (hM : 0 < M) (hj : M.factorization 17 ≤ maxLevel)
    (hn : Agrees u M n) (hk : w.1 ≠ 0) : entryOK M exc (n % M) w = false :=
  entryOK_not_of_family hu hM hn hk fun _F hF hD hA =>
    not_mem_of_good (hgood _ (le_trans
      ((Nat.factorization_le_iff_dvd (Fam.modulus_pos hF).ne' hM.ne').mpr hD 17) hj)) hF rfl hA

/-- **No tree reason covers a class agreeing with ξ₅ at a modulus with v₁₇ ≤ 5.** -/
theorem entryOK_not_xi5 {M n : ℕ} {exc : NatTree} {w : Wit} (hM : 0 < M)
    (hj : M.factorization 17 ≤ maxLevel) (hn : Agrees 5 M n) (hk : w.1 ≠ 0) :
    entryOK M exc (n % M) w = false :=
  entryOK_not_xi_of_good (by norm_num) good5_all hM hj hn hk

/-- **No tree reason covers a class agreeing with ξ₇ at a modulus with v₁₇ ≤ 5.** -/
theorem entryOK_not_xi7 {M n : ℕ} {exc : NatTree} {w : Wit} (hM : 0 < M)
    (hj : M.factorization 17 ≤ maxLevel) (hn : Agrees 7 M n) (hk : w.1 ≠ 0) :
    entryOK M exc (n % M) w = false :=
  entryOK_not_xi_of_good (by norm_num) good7_all hM hj hn hk

end Xi5

#print axioms Xi5.entryOK_not_xi_of_good
#print axioms Xi5.entryOK_not_xi5
#print axioms Xi5.entryOK_not_xi7
