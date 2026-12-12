module

public import ErdosStraus.Basic
public import ErdosStraus.Distinct
public import ErdosStraus.Congruence
public import ErdosStraus.Poly
public import ErdosStraus.Mordell
public import ErdosStraus.Covering
public import ErdosStraus.Subclasses
public import ErdosStraus.Reduction
public import ErdosStraus.IonascuWilson
public import ErdosStraus.Big
public import ErdosStraus.Salez4
public import ErdosStraus.Salez5
public import ErdosStraus.Salez6
public import ErdosStraus.Salez7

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

/-- **Ionascu–Wilson, Theorem 2.1**: the conjecture holds for every n > 2 outside 12 classes
mod 1320. -/
theorem erdos_242_iw1320 (n : Nat) (hn : 2 < n)
    (h : n % 1320 ∉ [1, 49, 169, 289, 361, 529, 721, 841, 889, 961, 1081, 1201]) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z :=
  (ES_iff_distinct_rat hn).mp (ES_iw1320 n (by omega) h)

/-- **Ionascu–Wilson, Theorem 2.2**: the conjecture holds for every n > 2 outside 34 classes
mod 9240. -/
theorem erdos_242_iw9240 (n : Nat) (hn : 2 < n)
    (h : n % 9240 ∉ [1, 169, 289, 361, 529, 841, 961, 1369, 1681, 1849, 2041, 2209, 2521, 2641, 2689,
      2809, 3361, 3481, 3529, 3721, 4321, 4489, 5041, 5161, 5329, 5569, 6169, 6241, 6889,
      7561, 7681, 7921, 8089, 8761]) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z :=
  (ES_iff_distinct_rat hn).mp (ES_iw9240 n (by omega) h)

/-- **Modulo 2,762,760 = 840·11·13·23** (Ionascu and Wilson's search modulus): the conjecture
holds for every n > 2 that is not the square of a unit mod 2,762,760 and is not in 94 listed classes.
Inside Mordell's six classes mod 840 this excludes 2,074 classes mod 2,762,760 (1,980 squares
prime to 11·13·23, plus the listed ones); Ionascu and Wilson's non-optimal search left 2,299. -/
theorem erdos_242_mod2762760 (n : Nat) (hn : 2 < n) (hsq : ∀ a : Nat, Nat.gcd a 2762760 = 1 → a * a % 2762760 ≠ n % 2762760)
    (h : n % 2762760 ∉ bigListed) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z :=
  (ES_iff_distinct_rat hn).mp (ES_big n (by omega) hsq h)

/-- **Salez's sieve modulo 120,120**: Salez (arXiv:1406.6307) reports 192 residue classes
mod G₄ = 120,120 = 840·11·13 left by his modular equations. Here: the conjecture holds for every n > 2 that is
not the square of a unit mod 120,120 and is not in the listed classes. Inside Mordell's six
classes that excludes 189 classes (180 squares and 9 listed); Salez's sieve leaves 192. -/
theorem erdos_242_salez120120 (n : Nat) (hn : 2 < n) (hsq : ∀ a : Nat, Nat.gcd a 120120 = 1 → a * a % 120120 ≠ n % 120120)
    (h : n % 120120 ∉ salez4Listed) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z :=
  (ES_iff_distinct_rat hn).mp (ES_salez4 n (by omega) hsq h)

/-- **Salez's sieve modulo 2,042,040**: Salez (arXiv:1406.6307) reports 1,507 residue classes
mod G₅ = 2,042,040 = 840·11·13·17 left by his modular equations. Here: the conjecture holds for every n > 2 that is
not the square of a unit mod 2,042,040 and is not in the listed classes. Inside Mordell's six
classes that excludes 1,489 classes (1,440 squares and 49 listed); Salez's sieve leaves 1,507. -/
theorem erdos_242_salez2042040 (n : Nat) (hn : 2 < n) (hsq : ∀ a : Nat, Nat.gcd a 2042040 = 1 → a * a % 2042040 ≠ n % 2042040)
    (h : n % 2042040 ∉ salez5Listed) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z :=
  (ES_iff_distinct_rat hn).mp (ES_salez5 n (by omega) hsq h)

/-- **Salez's sieve modulo 38,798,760**: Salez (arXiv:1406.6307) reports 13,380 residue classes
mod G₆ = 38,798,760 = 840·11·13·17·19 left by his modular equations. Here: the conjecture holds
for every n > 2 that is not the square of a unit mod 38,798,760 and is not in the listed classes.
Inside Mordell's six classes that excludes 13,278 classes (12,960 squares and 318 listed); Salez's
sieve leaves 13,380. -/
theorem erdos_242_salez38798760 (n : Nat) (hn : 2 < n) (hsq : ∀ a : Nat, Nat.gcd a 38798760 = 1 → a * a % 38798760 ≠ n % 38798760)
    (h : n % 38798760 ∉ salez6Listed) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z :=
  (ES_iff_distinct_rat hn).mp (ES_salez6 n (by omega) hsq h)

/-- **Salez's sieve modulo 892,371,480**: Salez (arXiv:1406.6307) reports 147,348 residue classes
mod G₇ = 892,371,480 = 840·11·13·17·19·23 left by his modular equations. Here: the conjecture
holds for every n > 2 that is not the square of a unit mod 892,371,480 and is not in the listed
classes. Inside Mordell's six classes that excludes 145,280 classes (142,560 squares and 2,720
listed); Salez's sieve leaves 147,348. -/
theorem erdos_242_salez892371480 (n : Nat) (hn : 2 < n) (hsq : ∀ a : Nat, Nat.gcd a 892371480 = 1 → a * a % 892371480 ≠ n % 892371480)
    (h : n % 892371480 ∉ salez7Listed) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z :=
  (ES_iff_distinct_rat hn).mp (ES_salez7 n (by omega) hsq h)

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
#print axioms erdos_242_iw1320
#print axioms erdos_242_iw9240
#print axioms erdos_242_mod2762760
#print axioms erdos_242_salez120120
#print axioms erdos_242_salez2042040
#print axioms erdos_242_salez38798760
#print axioms erdos_242_salez892371480
#print axioms erdos_242_of_primes
#print axioms conjecture_iff_erdos_242
#print axioms ES_covered
#print axioms ES_typeI_cong
#print axioms ES_typeII_cong
