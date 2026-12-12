import Xi5.Reduce
import Xi5.Levels

/-!
# ξ₅ and ξ₇ lie in no family class with v₁₇(m) ≤ `maxLevel`

ξ(u) is the profinite point that is u at 17 and 1 at every other prime (`Agrees`). The family
classes are those of Elsholtz–Tao, Prop. 1.9 (`Fam`, all seven families).

* `xi5_not_in_family`, `xi7_not_in_family`: no family class whose modulus m has
  v₁₇(m) ≤ `maxLevel` contains ξ₅ (resp. ξ₇): every n that agrees with ξ₅ modulo m is outside
  the class.
* `not_union_2521`, `not_union_10921`: the class 2521 mod 14280 (n ≡ 1 mod 840, n ≡ 5 mod 17),
  resp. 10921 mod 14280 (n ≡ 7 mod 17), is not covered by any finite list of family classes
  whose moduli have v₁₇ ≤ `maxLevel`.

This is a statement about the covering method of Elsholtz–Tao, not about the Erdős–Straus
conjecture: it says nothing about whether the integers in these classes have solutions.
-/

namespace Xi5

/-- ξ₅ lies in no family class whose modulus has v₁₇ ≤ `maxLevel`. -/
theorem xi5_not_in_family (F : Fam) (hF : F.Pos) (hj : F.modulus.factorization 17 ≤ maxLevel)
    (n : ℕ) (hn : Agrees 5 F.modulus n) : ¬ F.Mem n :=
  not_mem_of_good (good5_all _ hj) hF rfl hn

/-- ξ₇ lies in no family class whose modulus has v₁₇ ≤ `maxLevel`. -/
theorem xi7_not_in_family (F : Fam) (hF : F.Pos) (hj : F.modulus.factorization 17 ≤ maxLevel)
    (n : ℕ) (hn : Agrees 7 F.modulus n) : ¬ F.Mem n :=
  not_mem_of_good (good7_all _ hj) hF rfl hn

/-- If ξ(u) is in no family class with v₁₇ ≤ J (J ≥ 1), then the class r mod 14280 with
r ≡ 1 (mod 840) and r ≡ u (mod 17) is not covered by finitely many such family classes. -/
theorem not_union_of_good {u r J : ℕ} (hJ : 1 ≤ J) (hgood : ∀ j, j ≤ J → Good j u)
    (hr840 : r ≡ 1 [MOD 840]) (hr17 : r ≡ u [MOD 17])
    (L : List Fam) (hpos : ∀ F ∈ L, F.Pos) (hj : ∀ F ∈ L, F.modulus.factorization 17 ≤ J) :
    ¬ ∀ n, n ≡ r [MOD 14280] → ∃ F ∈ L, F.Mem n := by
  intro hcov
  set M := 840 * (L.map Fam.modulus).prod with hMdef
  have hM0 : M ≠ 0 := by
    rw [hMdef]
    refine Nat.mul_ne_zero (by norm_num) ?_
    rw [Ne, List.prod_eq_zero_iff]
    intro h
    obtain ⟨F, hF, h0⟩ := List.mem_map.mp h
    exact (Fam.modulus_pos (hpos F hF)).ne' h0
  set R := M / 17 ^ M.factorization 17
  have hR : ¬ 17 ∣ R := Nat.not_dvd_ordCompl prime17 hM0
  obtain ⟨n, hnP, hnR⟩ := Nat.chineseRemainder (coprime_pow17 (j := J) hR) u 1
  -- n is in the class r mod 14280
  have h840 : 840 ∣ R := by
    have := Nat.ordCompl_dvd_ordCompl_of_dvd (show 840 ∣ M from Dvd.intro _ rfl) 17
    rwa [Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 17 ∣ 840), pow_zero,
      Nat.div_one] at this
  have hn17 : n ≡ r [MOD 17] :=
    (hnP.of_dvd (dvd_pow_self 17 (by omega))).trans hr17.symm
  have hn840 : n ≡ r [MOD 840] := (hnR.of_dvd h840).trans hr840.symm
  have hn : n ≡ r [MOD 14280] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 17 840)).mp ⟨hn17, hn840⟩
  obtain ⟨F, hF, hmem⟩ := hcov n hn
  -- n agrees with ξ(u) modulo F.modulus
  have hmM : F.modulus ∣ M :=
    Dvd.dvd.mul_left (List.dvd_prod (List.mem_map_of_mem hF)) 840
  have hag : Agrees u F.modulus n :=
    ⟨hnP.of_dvd (Nat.pow_dvd_pow 17 (hj F hF)),
      hnR.of_dvd (Nat.ordCompl_dvd_ordCompl_of_dvd hmM 17)⟩
  exact not_mem_of_good (hgood _ (hj F hF)) (hpos F hF) rfl hag hmem

/-- 2521 mod 14280 (n ≡ 1 mod 840, n ≡ 5 mod 17) is not a finite union of family classes whose
moduli have v₁₇ ≤ `maxLevel`: no finite list of them covers it. -/
theorem not_union_2521 (L : List Fam) (hpos : ∀ F ∈ L, F.Pos)
    (hj : ∀ F ∈ L, F.modulus.factorization 17 ≤ maxLevel) :
    ¬ ∀ n, n ≡ 2521 [MOD 14280] → ∃ F ∈ L, F.Mem n :=
  not_union_of_good (by norm_num) good5_all (by decide) (by decide) L hpos hj

/-- The same for 10921 mod 14280 (n ≡ 1 mod 840, n ≡ 7 mod 17), the class of ξ₇. -/
theorem not_union_10921 (L : List Fam) (hpos : ∀ F ∈ L, F.Pos)
    (hj : ∀ F ∈ L, F.modulus.factorization 17 ≤ maxLevel) :
    ¬ ∀ n, n ≡ 10921 [MOD 14280] → ∃ F ∈ L, F.Mem n :=
  not_union_of_good (by norm_num) good7_all (by decide) (by decide) L hpos hj

end Xi5

#print axioms Xi5.xi5_not_in_family
#print axioms Xi5.xi7_not_in_family
#print axioms Xi5.not_union_2521
#print axioms Xi5.not_union_10921
