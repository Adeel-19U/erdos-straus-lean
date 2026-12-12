import ErdosTrackA

/-!
# The squares of units in our exception lists cannot be covered by polynomial identities

The main project proves Erdős–Straus for every n outside certain residue classes modulo
M = 840, 1320, 9240, 2,762,760 and Salez's moduli 120,120 to 892,371,480. Most excluded classes are squares modulo M. This file shows,
using the obstruction formalized in `ErdosTrackA` (xapqrt/erdos-tracka, following
Elsholtz–Tao), that no polynomial identity covers any such class: for r prime to M and a square
mod M, `r mod M` is not solvable by polynomials. So the square part of each exception list is
best possible for this method. The non-square exceptions are not addressed here.
-/

open ErdosTrackA


namespace ErdosStrausOptimality

/-- A class r mod M that is prime to M and a square mod M is not solvable by polynomials. -/
theorem no_poly_of_square {M r : ℕ} (hM : 0 < M) (hcop : Nat.Coprime r M) (a : ℕ)
    (ha : a * a % M = r % M) : ¬ SolvableByPolynomials M (r : ℤ) := by
  apply not_solvableByPolynomials_of_isSquare hM (by simpa using hcop)
  refine ⟨(a : ZMod M), ?_⟩
  have : ((a * a : ℕ) : ZMod M) = ((r : ℕ) : ZMod M) := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr ha
  push_cast at this
  simpa using this.symm

/-- The form of the square hypothesis `hsq` in the main theorems: if n ≡ a² (mod M) for a unit a,
then the class of n mod M is not solvable by polynomials. So every class that `hsq` excludes is
out of reach of this method, at every modulus. -/
theorem no_poly_of_unit_square {M n : ℕ} (hM : 0 < M) (a : ℕ) (hu : Nat.gcd a M = 1)
    (ha : a * a % M = n % M) : ¬ SolvableByPolynomials M ((n % M : ℕ) : ℤ) := by
  have hc : Nat.Coprime (a * a) M := Nat.coprime_mul_iff_left.mpr ⟨hu, hu⟩
  have hr : Nat.Coprime (n % M) M := by
    rw [← ha]; unfold Nat.Coprime; rw [← Nat.gcd_rec, Nat.gcd_comm]; exact hc
  exact no_poly_of_square hM hr a (by rw [Nat.mod_mod]; exact ha)

/-- The squares excluded by `ErdosStraus.mod_2762760` are out of reach of polynomial identities. -/
theorem no_poly_hsq_2762760 {n : ℕ} (a : ℕ) (hu : Nat.gcd a 2762760 = 1)
    (ha : a * a % 2762760 = n % 2762760) : ¬ SolvableByPolynomials 2762760 ((n % 2762760 : ℕ) : ℤ) :=
  no_poly_of_unit_square (by norm_num) a hu ha

/-- The squares excluded by `ErdosStraus.salez_120120` are out of reach of polynomial identities. -/
theorem no_poly_hsq_120120 {n : ℕ} (a : ℕ) (hu : Nat.gcd a 120120 = 1)
    (ha : a * a % 120120 = n % 120120) : ¬ SolvableByPolynomials 120120 ((n % 120120 : ℕ) : ℤ) :=
  no_poly_of_unit_square (by norm_num) a hu ha

/-- The squares excluded by `ErdosStraus.salez_2042040` are out of reach of polynomial identities. -/
theorem no_poly_hsq_2042040 {n : ℕ} (a : ℕ) (hu : Nat.gcd a 2042040 = 1)
    (ha : a * a % 2042040 = n % 2042040) : ¬ SolvableByPolynomials 2042040 ((n % 2042040 : ℕ) : ℤ) :=
  no_poly_of_unit_square (by norm_num) a hu ha

/-- The squares excluded by `ErdosStraus.salez_38798760` are out of reach of polynomial identities. -/
theorem no_poly_hsq_38798760 {n : ℕ} (a : ℕ) (hu : Nat.gcd a 38798760 = 1)
    (ha : a * a % 38798760 = n % 38798760) :
    ¬ SolvableByPolynomials 38798760 ((n % 38798760 : ℕ) : ℤ) :=
  no_poly_of_unit_square (by norm_num) a hu ha

/-- The squares excluded by `ErdosStraus.salez_892371480` are out of reach of polynomial identities. -/
theorem no_poly_hsq_892371480 {n : ℕ} (a : ℕ) (hu : Nat.gcd a 892371480 = 1)
    (ha : a * a % 892371480 = n % 892371480) :
    ¬ SolvableByPolynomials 892371480 ((n % 892371480 : ℕ) : ℤ) :=
  no_poly_of_unit_square (by norm_num) a hu ha

/-- A list of classes r mod M, each with a square root a, all prime to M: none is solvable by
polynomials. The hypothesis is checked by `decide`. -/
theorem no_poly_of_list {M : ℕ} (hM : 0 < M) (L : List (ℕ × ℕ))
    (h : ∀ p ∈ L, Nat.Coprime p.1 M ∧ p.2 * p.2 % M = p.1 % M) :
    ∀ p ∈ L, ¬ SolvableByPolynomials M (p.1 : ℤ) := fun p hp =>
  no_poly_of_square hM (h p hp).1 p.2 (h p hp).2

/-- 6 classes: Mordell's six exceptional classes mod 840, with square roots. -/
def squares_mordell840 : List (ℕ × ℕ) := [
    (1, 1), (121, 11), (169, 13), (289, 17), (361, 19), (529, 23)]

theorem squares_mordell840_ok :
    ∀ p ∈ squares_mordell840, Nat.Coprime p.1 840 ∧ p.2 * p.2 % 840 = p.1 % 840 := by decide +kernel

theorem squares_mordell840_length : squares_mordell840.length = 6 := by decide +kernel

/-- None of Mordell's six exceptional classes mod 840 is solvable by polynomials. -/
theorem no_poly_mordell840 : ∀ p ∈ squares_mordell840, ¬ SolvableByPolynomials 840 (p.1 : ℤ) :=
  no_poly_of_list (by norm_num) _ squares_mordell840_ok

/-- 10 classes: the squares of units among Ionascu–Wilson's 12 exceptions mod 1320 (all but 721 and 1201), with square roots. -/
def squares_iw1320 : List (ℕ × ℕ) := [
    (1, 1), (49, 7), (169, 13), (289, 17), (361, 19), (529, 23), (841, 29), (889, 47),
    (961, 31), (1081, 49)]

theorem squares_iw1320_ok :
    ∀ p ∈ squares_iw1320, Nat.Coprime p.1 1320 ∧ p.2 * p.2 % 1320 = p.1 % 1320 := by decide +kernel

theorem squares_iw1320_length : squares_iw1320.length = 10 := by decide +kernel

/-- None of the squares of units among Ionascu–Wilson's 12 exceptions mod 1320 (all but 721 and 1201) is solvable by polynomials. -/
theorem no_poly_iw1320 : ∀ p ∈ squares_iw1320, ¬ SolvableByPolynomials 1320 (p.1 : ℤ) :=
  no_poly_of_list (by norm_num) _ squares_iw1320_ok

/-- 30 classes: the squares of units among Ionascu–Wilson's 34 exceptions mod 9240 (all but 2041, 2521, 3361, 5161), with square roots. -/
def squares_iw9240 : List (ℕ × ℕ) := [
    (1, 1), (169, 13), (289, 17), (361, 19), (529, 23), (841, 29), (961, 31), (1369, 37),
    (1681, 41), (1849, 43), (2209, 47), (2641, 109), (2689, 293), (2809, 53), (3481, 59), (3529, 113),
    (3721, 61), (4321, 151), (4489, 67), (5041, 71), (5329, 73), (5569, 247), (6169, 157), (6241, 79),
    (6889, 83), (7561, 211), (7681, 269), (7921, 89), (8089, 163), (8761, 191)]

theorem squares_iw9240_ok :
    ∀ p ∈ squares_iw9240, Nat.Coprime p.1 9240 ∧ p.2 * p.2 % 9240 = p.1 % 9240 := by decide +kernel

theorem squares_iw9240_length : squares_iw9240.length = 30 := by decide +kernel

/-- None of the squares of units among Ionascu–Wilson's 34 exceptions mod 9240 (all but 2041, 2521, 3361, 5161) is solvable by polynomials. -/
theorem no_poly_iw9240 : ∀ p ∈ squares_iw9240, ¬ SolvableByPolynomials 9240 (p.1 : ℤ) :=
  no_poly_of_list (by norm_num) _ squares_iw9240_ok

end ErdosStrausOptimality
