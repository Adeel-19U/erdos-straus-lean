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
public import ErdosStraus.Big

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
holds for every n > 2 that is not a square mod 2,762,760 and is not in 249 listed classes.
Inside Mordell's six classes mod 840 this excludes 2,229 classes mod 2,762,760 (1,980 squares
prime to 11·13·23, plus the listed ones), against the 2,299 reported by Ionascu and Wilson. -/
theorem erdos_242_mod2762760 (n : Nat) (hn : 2 < n) (hsq : ∀ a : Nat, a * a % 2762760 ≠ n % 2762760)
    (h : n % 2762760 ∉
      [2521, 3361, 53089, 57961, 59929, 77281, 85201, 88321, 90721, 103321,
      120649, 122641, 129721, 169009, 175081, 180049, 199369, 210961, 232681, 233521,
      233809, 240769, 243601, 248161, 270481, 294529, 308281, 317521, 319321, 323569,
      326881, 328561, 353641, 361321, 372961, 380881, 393121, 411889, 428401, 431209,
      451081, 454609, 481441, 483001, 483841, 484969, 491929, 499321, 510721, 542161,
      545689, 574729, 593041, 594049, 605641, 612481, 658561, 658849, 668641, 688921,
      714001, 723241, 732601, 733321, 778681, 786361, 793321, 798001, 805921, 806569,
      809041, 811441, 813409, 825889, 833281, 844201, 853441, 871081, 876121, 879649,
      908881, 910009, 933529, 953401, 964441, 983761, 991201, 994249, 1007161, 1029001,
      1030129, 1037521, 1044481, 1046161, 1074361, 1083601, 1083889, 1093681, 1098241, 1127281,
      1139041, 1146601, 1158361, 1160161, 1169401, 1173649, 1179721, 1203721, 1210801, 1238449,
      1269241, 1278481, 1281289, 1304689, 1313761, 1314601, 1328209, 1330921, 1331521, 1333921,
      1335049, 1349401, 1351561, 1359121, 1378441, 1412041, 1424809, 1430881, 1432201, 1454041,
      1455169, 1461961, 1486081, 1499401, 1518721, 1520521, 1526641, 1532161, 1546801, 1554841,
      1564081, 1564921, 1582681, 1598689, 1636441, 1640641, 1663489, 1667689, 1675969, 1682041,
      1683361, 1687009, 1694281, 1706329, 1711921, 1729729, 1739641, 1747729, 1758961, 1770001,
      1782169, 1783609, 1811209, 1811401, 1822321, 1849849, 1879081, 1880761, 1887001, 1887601,
      1890121, 1892521, 1915201, 1918849, 1924441, 1952161, 1969081, 1979881, 1989961, 2001001,
      2010241, 2033329, 2034481, 2035321, 2062369, 2062561, 2072281, 2081689, 2088529, 2101009,
      2119321, 2138761, 2151241, 2164681, 2171761, 2178289, 2184361, 2192401, 2207209, 2208649,
      2220241, 2230201, 2239561, 2247361, 2252881, 2282281, 2284801, 2285641, 2300281, 2313529,
      2334721, 2336161, 2340241, 2363761, 2370601, 2394841, 2395681, 2402401, 2404921, 2412001,
      2415001, 2421169, 2422921, 2458369, 2460361, 2471401, 2487601, 2490721, 2493121, 2514961,
      2532121, 2533441, 2537089, 2571529, 2585881, 2601601, 2603329, 2607721, 2614921, 2632249,
      2634241, 2646001, 2653561, 2655241, 2710681, 2721721, 2733361, 2752369, 2759761]) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z :=
  (ES_iff_distinct_rat hn).mp (ES_big n (by omega) hsq h)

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
#print axioms erdos_242_upto
#print axioms erdos_242_of_primes
#print axioms conjecture_iff_erdos_242
#print axioms ES_covered
#print axioms ES_typeI_cong
#print axioms ES_typeII_cong
