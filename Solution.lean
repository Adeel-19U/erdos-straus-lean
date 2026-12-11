module

public import ErdosStraus

@[expose] public section

/-!
# Proofs of the advertised statements (Palomar Solution)

The statements in `Challenge.lean` are restated here word for word and proved from the
`ErdosStraus` library (`erdos_242_mordell`, `erdos_242_iw1320`, `erdos_242_iw9240`,
`erdos_242_mod2762760`).
Comparator checks that the statements match and that only the standard axioms are used.
-/

namespace ErdosStraus

theorem mordell (n : Nat) (hn : 2 < n) (h : n % 840 ∉ [1, 121, 169, 289, 361, 529]) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z :=
  _root_.erdos_242_mordell n hn h

theorem ionascu_wilson_1320 (n : Nat) (hn : 2 < n)
    (h : n % 1320 ∉ [1, 49, 169, 289, 361, 529, 721, 841, 889, 961, 1081, 1201]) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z :=
  _root_.erdos_242_iw1320 n hn h

theorem ionascu_wilson_9240 (n : Nat) (hn : 2 < n)
    (h : n % 9240 ∉ [1, 169, 289, 361, 529, 841, 961, 1369, 1681, 1849, 2041, 2209, 2521, 2641, 2689,
      2809, 3361, 3481, 3529, 3721, 4321, 4489, 5041, 5161, 5329, 5569, 6169, 6241, 6889,
      7561, 7681, 7921, 8089, 8761]) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z :=
  _root_.erdos_242_iw9240 n hn h

theorem mod_2762760 (n : Nat) (hn : 2 < n) (hsq : ∀ a : Nat, Nat.gcd a 2762760 = 1 → a * a % 2762760 ≠ n % 2762760)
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
  _root_.erdos_242_mod2762760 n hn hsq h

end ErdosStraus
