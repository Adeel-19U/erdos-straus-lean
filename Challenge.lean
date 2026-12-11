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
theorem proves a sharper version: every n > 2 that is not the square of a unit mod 2,762,760 and not in
94 listed classes has a solution. Inside Mordell's six classes this excludes 2,074 classes
mod 2,762,760: 1,980 squares prime to 11·13·23, which no identity of the kinds used can
cover, and the 94 listed ones.

Salez (*The Erdős–Straus conjecture: new modular equations and checking up to N = 10^17*,
arXiv:1406.6307, 2014) tabulates the classes his modular equations leave: 192 mod 120,120 and
1,507 mod 2,042,040 and 13,380 mod 38,798,760, among others. The last three theorems prove
sharper versions: outside the squares of units (180, 1,440 and 12,960 classes) and 9, 49 and
318 listed classes respectively, so 189, 1,489 and 13,278 classes are excluded inside
Mordell's six.

This file states these seven theorems, and nothing else is claimed. The statements use only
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

/-- **Modulo 2,762,760.** For every natural number n > 2 that is not the square of a unit modulo 2,762,760
and whose remainder on division by 2,762,760 is not in the list below, there are natural
numbers 1 ≤ x < y < z with 4/n = 1/x + 1/y + 1/z. -/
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
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z := by
  sorry


/-- **Salez's sieve modulo 120,120.** Salez (arXiv:1406.6307, 2014) reports that his modular
equations leave 192 residue classes mod 120,120. For every natural number n > 2 that is not the
square of a unit modulo 120,120 and whose remainder on division by 120,120 is not in the list
below, there are natural numbers 1 ≤ x < y < z with 4/n = 1/x + 1/y + 1/z. -/
theorem salez_120120 (n : Nat) (hn : 2 < n) (hsq : ∀ a : Nat, Nat.gcd a 120120 = 1 → a * a % 120120 ≠ n % 120120)
    (h : n % 120120 ∉
      [3361, 12601, 20521, 30241, 57961, 85201, 88321, 112561, 113401]) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z := by
  sorry

/-- **Salez's sieve modulo 2,042,040.** Salez (arXiv:1406.6307, 2014) reports that his modular
equations leave 1,507 residue classes mod 2,042,040. For every natural number n > 2 that is not the
square of a unit modulo 2,042,040 and whose remainder on division by 2,042,040 is not in the list
below, there are natural numbers 1 ≤ x < y < z with 4/n = 1/x + 1/y + 1/z. -/
theorem salez_2042040 (n : Nat) (hn : 2 < n) (hsq : ∀ a : Nat, Nat.gcd a 2042040 = 1 → a * a % 2042040 ≠ n % 2042040)
    (h : n % 2042040 ∉
      [12601, 20521, 48049, 112561, 131041, 132721, 168169, 231001, 243601, 328561,
      353809, 380881, 416641, 419329, 445561, 483841, 539449, 568801, 593041, 602281,
      603961, 639409, 685801, 714001, 733321, 805921, 825049, 833281, 871081, 1010689,
      1053361, 1101601, 1213801, 1313761, 1406521, 1433881, 1461769, 1499401, 1681681, 1685041,
      1702201, 1801801, 1814401, 1833049, 1887001, 1901761, 1914361, 1942441, 1987441]) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z := by
  sorry


/-- **Salez's sieve modulo 38,798,760.** Salez (arXiv:1406.6307, 2014) reports that his modular
equations leave 13,380 residue classes mod 38,798,760. For every natural number n > 2 that is not
the square of a unit modulo 38,798,760 and whose remainder on division by 38,798,760 is not in the
list below, there are natural numbers 1 ≤ x < y < z with 4/n = 1/x + 1/y + 1/z. -/
theorem salez_38798760 (n : Nat) (hn : 2 < n) (hsq : ∀ a : Nat, Nat.gcd a 38798760 = 1 → a * a % 38798760 ≠ n % 38798760)
    (h : n % 38798760 ∉
      [12601, 48049, 131041, 132721, 377521, 416641, 539449, 593041, 646801, 805921,
      1015921, 1461769, 1646401, 1829881, 1833049, 1987441, 2154601, 2173081, 2285641, 2458681,
      2487601, 2514121, 2681449, 2735041, 2956801, 3003001, 3095401, 3255841, 3448561, 3549001,
      3723721, 3928681, 3943801, 4000441, 4215121, 4252249, 4269721, 4412641, 4455361, 4567921,
      4796401, 4798081, 4909129, 4982041, 5239081, 5397841, 5719561, 5765761, 5811961, 5885881,
      5898481, 5985841, 6174169, 6357121, 6440281, 6454681, 6479929, 6542761, 6694921, 6719161,
      6765529, 6772921, 6966961, 7439881, 7586881, 7807801, 7828321, 8013121, 8113561, 8180761,
      8277721, 8299201, 8707609, 8736961, 8807569, 8974081, 9001441, 9091681, 9203401, 9323161,
      9360961, 9546601, 9581881, 9849841, 10069921, 10155601, 10330321, 10395841, 10441201, 10560001,
      10564009, 10629529, 10857001, 11035249, 11262241, 11373961, 11424001, 11531521, 11616721, 12012001,
      12043249, 12315601, 12384961, 12566401, 12606049, 12668881, 12697801, 12891649, 13262929, 13544521,
      13566001, 13584481, 13887721, 14239681, 14525281, 14648089, 14675161, 14894881, 14941081, 14980081,
      15008281, 15027601, 15070441, 15124561, 15165361, 15487081, 15938521, 15975961, 15979321, 16096081,
      16108681, 16181281, 16196041, 16207801, 16384369, 16393441, 16467361, 16567321, 16622761, 16650481,
      16690129, 16755649, 16781881, 16938601, 17050321, 17142241, 17223361, 17347009, 17436721, 17657641,
      18018001, 18109081, 18323761, 18378361, 18390961, 18711001, 18905041, 19017769, 19064161, 19524961,
      19592161, 19635001, 19719001, 19784881, 19904641, 20163361, 20365801, 20553121, 20588569, 20651401,
      20734561, 20748961, 21022681, 21029761, 21134401, 21141481, 21261241, 21291481, 21522001, 21695521,
      22222201, 22268401, 22407841, 22816249, 23031241, 23200321, 23312041, 23333521, 23469601, 23473129,
      23924209, 24024001, 24253681, 24264241, 24283561, 24449881, 24469201, 24504481, 24672649, 24950041,
      25106761, 25108441, 25143889, 25218481, 25310401, 25336921, 25375561, 25482601, 25522561, 25706041,
      25779601, 25825801, 25911001, 25938361, 26391481, 26714689, 26777521, 26832961, 26965849, 27232321,
      27238201, 27260521, 27371569, 27425161, 27599881, 27804841, 28348321, 28360921, 28588561, 28721281,
      28756729, 28942369, 29115241, 29302561, 29595721, 29599249, 29802361, 29863681, 30047161, 30050329,
      30087961, 30316441, 30390361, 30409681, 30475561, 30502921, 30576001, 30643201, 30651121, 30798769,
      31047241, 31130401, 31170049, 31232881, 31316041, 31455649, 31463041, 31545361, 31657081, 31683961,
      31842721, 32130001, 32145961, 32432401, 32544961, 32672641, 32785201, 32803681, 32967841, 33001201,
      33118201, 33199321, 33478561, 33497689, 33633601, 33827641, 34079161, 34106521, 34272001, 34354321,
      34474441, 34505689, 34574401, 34827241, 34845721, 35085961, 35131321, 35138401, 35250121, 35254129,
      35400481, 35520601, 35952361, 35962081, 36064081, 36221641, 36407281, 36516481, 36529081, 36702121,
      36924889, 37191001, 37256521, 37296169, 37349761, 37359001, 37420681, 37490041, 37581769, 37717681,
      37763881, 38234641, 38256121, 38392201, 38558521, 38643721, 38658481, 38671081]) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z := by
  sorry

end ErdosStraus
