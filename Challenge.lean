module

public section

/-!
# Mordell's and Ionascu–Wilson's theorems on the Erdős–Straus equation (Palomar Challenge)

The Erdős–Straus conjecture (Erdős problem 242) says that for every integer n > 2 there are
natural numbers 1 ≤ x < y < z with 4/n = 1/x + 1/y + 1/z. It is open. Combining classical
polynomial identities, Mordell (*Diophantine Equations*, Academic Press, 1969, pp. 287–290)
showed that it holds for every n outside six residue classes mod 840, namely
1, 121, 169, 289, 361 and 529, all of which are squares mod 840.

Ionascu and Wilson (*On the Erdős–Straus conjecture*, arXiv:1001.1100, 2010, Theorems 2.1 and
2.2) sharpened it: outside 12 classes mod 1320, and outside 34 classes mod 9240, every n has a
solution. Their theorems are phrased for primes with a second part for all n; they are stated
here for all n > 2, with their exceptional classes written out.

Ionascu and Wilson (Section 3) also report a computer search modulo 2,762,760 = 840·11·13·23
that leaves 2,299 exceptional classes, noting their program may not be optimal. The fourth
theorem proves a sharper version: every n > 2 that is not a square mod 2,762,760 and not in
249 listed classes has a solution. Inside Mordell's six classes this excludes 2,229 classes
mod 2,762,760: 1,980 squares prime to 11·13·23, which no identity of the kinds used can
cover, and the 249 listed ones.

This file states these four theorems, and nothing else is claimed. The statements use only
Lean core: `Nat` and `Rat`, Lean core's rationals (written `ℚ` in Mathlib), in the same form as
`Erdos242.erdos_242` in Google DeepMind's formal-conjectures. `4 / n` is division in `Rat`
with `n` cast from `Nat`, so it is the rational number 4/n. The proof is in `Solution.lean`
and the `ErdosStraus` library; the README gives an informal account of it.
-/

namespace ErdosStraus

/-- **Mordell's theorem.** For every natural number n > 2 whose remainder on division by 840
is not 1, 121, 169, 289, 361 or 529, there are natural numbers 1 ≤ x < y < z with
4/n = 1/x + 1/y + 1/z. -/
theorem mordell (n : Nat) (hn : 2 < n) (h : n % 840 ∉ [1, 121, 169, 289, 361, 529]) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z := by
  sorry

/-- **Ionascu–Wilson, Theorem 2.1.** For every natural number n > 2 whose remainder on
division by 1320 is not in the list below, there are natural numbers 1 ≤ x < y < z with
4/n = 1/x + 1/y + 1/z. -/
theorem ionascu_wilson_1320 (n : Nat) (hn : 2 < n)
    (h : n % 1320 ∉ [1, 49, 169, 289, 361, 529, 721, 841, 889, 961, 1081, 1201]) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z := by
  sorry

/-- **Ionascu–Wilson, Theorem 2.2.** For every natural number n > 2 whose remainder on
division by 9240 is not in the list below, there are natural numbers 1 ≤ x < y < z with
4/n = 1/x + 1/y + 1/z. -/
theorem ionascu_wilson_9240 (n : Nat) (hn : 2 < n)
    (h : n % 9240 ∉ [1, 169, 289, 361, 529, 841, 961, 1369, 1681, 1849, 2041, 2209, 2521, 2641, 2689,
      2809, 3361, 3481, 3529, 3721, 4321, 4489, 5041, 5161, 5329, 5569, 6169, 6241, 6889,
      7561, 7681, 7921, 8089, 8761]) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z := by
  sorry

/-- **Modulo 2,762,760.** For every natural number n > 2 that is not a square modulo 2,762,760
and whose remainder on division by 2,762,760 is not in the list below, there are natural
numbers 1 ≤ x < y < z with 4/n = 1/x + 1/y + 1/z. -/
theorem mod_2762760 (n : Nat) (hn : 2 < n) (hsq : ∀ a : Nat, a * a % 2762760 ≠ n % 2762760)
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
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z := by
  sorry

end ErdosStraus
