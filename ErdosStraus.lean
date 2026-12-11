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
public import ErdosStraus.IonascuWilson
public import ErdosStraus.BigFinal
public import ErdosStraus.Salez4Final
public import ErdosStraus.Salez5Final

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
prime to 11·13·23, plus the listed ones), against the 2,299 reported by Ionascu and Wilson. -/
theorem erdos_242_mod2762760 (n : Nat) (hn : 2 < n) (hsq : ∀ a : Nat, Nat.gcd a 2762760 = 1 → a * a % 2762760 ≠ n % 2762760)
    (h : n % 2762760 ∉
      [3361, 57961, 85201, 88321, 232681, 233809, 270481, 294529, 326881, 328561,
      353641, 361321, 372961, 380881, 393121, 411889, 431209, 481441, 483841, 491929,
      542161, 593041, 594049, 658849, 732601, 733321, 778681, 805921, 806569, 809041,
      825889, 844201, 853441, 876121, 933529, 953401, 994249, 1007161, 1044481, 1046161,
      1074361, 1083889, 1098241, 1127281, 1146601, 1313761, 1331521, 1333921, 1378441, 1454041,
      1461961, 1526641, 1546801, 1564921, 1582681, 1687009, 1694281, 1739641, 1747729, 1770001,
      1782169, 1783609, 1880761, 1887001, 1890121, 1918849, 1952161, 2034481, 2062561, 2072281,
      2101009, 2151241, 2192401, 2207209, 2239561, 2282281, 2300281, 2313529, 2370601, 2394841,
      2395681, 2402401, 2421169, 2422921, 2487601, 2514961, 2537089, 2571529, 2585881, 2607721,
      2632249, 2634241, 2646001, 2655241]) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z :=
  (ES_iff_distinct_rat hn).mp (ES_bigFinal n (by omega) hsq h)

/-- **Salez's sieve modulo 120,120**: Salez (arXiv:1406.6307) reports 192 residue classes
mod G₄ = 120,120 = 840·11·13 left by his modular equations. Here: the conjecture holds for every n > 2 that is
not the square of a unit mod 120,120 and is not in the listed classes. Inside Mordell's six
classes that excludes 189 classes (180 squares and 9 listed), against Salez's 192. -/
theorem erdos_242_salez120120 (n : Nat) (hn : 2 < n) (hsq : ∀ a : Nat, Nat.gcd a 120120 = 1 → a * a % 120120 ≠ n % 120120)
    (h : n % 120120 ∉
      [3361, 12601, 20521, 30241, 57961, 85201, 88321, 112561, 113401]) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z :=
  (ES_iff_distinct_rat hn).mp (ES_salez4Final n (by omega) hsq h)

/-- **Salez's sieve modulo 2,042,040**: Salez (arXiv:1406.6307) reports 1,507 residue classes
mod G₅ = 2,042,040 = 840·11·13·17 left by his modular equations. Here: the conjecture holds for every n > 2 that is
not the square of a unit mod 2,042,040 and is not in the listed classes. Inside Mordell's six
classes that excludes 1,489 classes (1,440 squares and 49 listed), against Salez's 1,507. -/
theorem erdos_242_salez2042040 (n : Nat) (hn : 2 < n) (hsq : ∀ a : Nat, Nat.gcd a 2042040 = 1 → a * a % 2042040 ≠ n % 2042040)
    (h : n % 2042040 ∉
      [12601, 20521, 48049, 112561, 131041, 132721, 168169, 231001, 243601, 328561,
      353809, 380881, 416641, 419329, 445561, 483841, 539449, 568801, 593041, 602281,
      603961, 639409, 685801, 714001, 733321, 805921, 825049, 833281, 871081, 1010689,
      1053361, 1101601, 1213801, 1313761, 1406521, 1433881, 1461769, 1499401, 1681681, 1685041,
      1702201, 1801801, 1814401, 1833049, 1887001, 1901761, 1914361, 1942441, 1987441]) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z :=
  (ES_iff_distinct_rat hn).mp (ES_salez5Final n (by omega) hsq h)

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
#print axioms erdos_242_iw1320
#print axioms erdos_242_iw9240
#print axioms erdos_242_mod2762760
#print axioms erdos_242_salez120120
#print axioms erdos_242_salez2042040
#print axioms erdos_242_upto
#print axioms erdos_242_of_primes
#print axioms conjecture_iff_erdos_242
#print axioms ES_covered
#print axioms ES_typeI_cong
#print axioms ES_typeII_cong
