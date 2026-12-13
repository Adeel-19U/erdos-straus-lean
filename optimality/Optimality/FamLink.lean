import Optimality.ParityTree
import Xi5.WitnessAll
import Xi5.LimitCertDefs

/-!
# The tree's family encoding is `Xi5.Fam` (Brief 29)

The tree checker `entryOK` (`ErdosStraus/Tree.lean`) accepts Type I / Type II witnesses
(kinds 1, 2, checked by `witOK`) and Elsholtz–Tao families encoded as polynomials (kinds 5–10,
`famOfTag` in `ErdosStraus/Families.lean`, checked by `famOK`). The ξ₅ results of `Xi5` are about
the congruence form `Xi5.Fam` of the same families. This file links the two.

* `Wit.toFam`: the `Fam` of a reason: kind 1 ↦ I4 (a, b, (a + b)/c), 2 ↦ II1, 5 ↦ I1, 6 ↦ I2,
  7 ↦ I3, 8 ↦ I4, 9 ↦ II2, 10 ↦ II3.
* `famConds_toFam`: the family hypotheses `FamConds` of `Optimality/ParityTree.lean` (what a
  reason gives on a residue prime to the modulus) put the residue in `w.toFam`, with all three
  parameters positive and `w.toFam.modulus ∣ w.ownModulus`.
* **`famOfTag_fam`** (kinds 5–10) and **`witOK_fam`** (kinds 1, 2): a successful `famOfTag M r w`
  (resp. `witOK r M w`) with `gcd(r, M) = 1` gives `F : Fam` with `F.Pos`, `F.Mem r` and
  `F.modulus ∣ M`. `entryOK_fam'` does the same for every reason of nonzero kind.
* **`entryOK_not_of_family`**: if ξ(u) (17 ∤ u) lies in no positive family class whose modulus
  divides M, then no reason of nonzero kind passes `entryOK` on the class of a number agreeing
  with ξ(u) modulo M.
* **`entryOK_not_xi_ab`**, `entryOK_not_xi_inv_ab`: for 1 ≤ τ ≤ 7 (so ξ₅, ξ₇) and *any* modulus,
  no reason of type ab (kinds 1, 2, 8, and kind 6 with 17 ∤ f) covers a class agreeing with
  ξ(τ) or ξ(τ⁻¹) (from `Xi5.xi_not_in_ab`).

The level-bounded corollary for all kinds (v₁₇(M) ≤ 5, from `Xi5.xi5_not_in_family`) is in
`Xi5/TreeLink.lean`, since it needs the kernel certificates of the `Xi5` library.

As everywhere in `Xi5`, these are statements about the covering method, not about the
Erdős–Straus conjecture itself.
-/

namespace ErdosStrausOptimality.FamLink

open ErdosStrausOptimality.Parity Xi5

/-- The Elsholtz–Tao family class (`Xi5.Fam`) of a tree reason. -/
def _root_.Wit.toFam (w : Wit) : Xi5.Fam :=
  let (k, a, b, c) := w
  if k = 1 then Xi5.Fam.I4 a b ((a + b) / c)
  else if k = 5 then Xi5.Fam.I1 a b c
  else if k = 6 then Xi5.Fam.I2 a b c
  else if k = 7 then Xi5.Fam.I3 a b c
  else if k = 8 then Xi5.Fam.I4 a b c
  else if k = 9 then Xi5.Fam.II2 a b c
  else if k = 10 then Xi5.Fam.II3 a b c
  else Xi5.Fam.II1 a b c

/-- **The family hypotheses of a reason are membership in its `Fam`.** If `w` satisfies its
family's hypotheses for `R` (`FamConds`), its own modulus divides `M`, and `gcd(R, M) = 1`, then
`w.toFam` has positive parameters, contains `R`, and its modulus divides `w.ownModulus`. -/
theorem famConds_toFam {w : Wit} {R M : ℕ} (hRM : Nat.Coprime R M) (hown : w.ownModulus ∣ M)
    (h : FamConds w R) :
    w.toFam.Pos ∧ w.toFam.Mem R ∧ w.toFam.modulus ∣ w.ownModulus := by
  obtain ⟨k, a, b, c⟩ := w
  rcases FamConds.kind h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- Type I witness: I4 (a, b, (a + b)/c)
    have hM : 4 * a * b * c ∣ M := hown
    obtain ⟨ha, hb, hc, hd⟩ := h
    have hcR : Nat.Coprime c R := (hRM.coprime_dvd_right ((Dvd.intro_left _ rfl).trans hM)).symm
    obtain ⟨hcab, hcop, hd'⟩ := typeI_I4 hc hcR hd
    have he : 0 < (a + b) / c := Nat.div_pos (Nat.le_of_dvd (by omega) hcab) hc
    refine ⟨⟨ha, hb, he⟩, ⟨by rw [Nat.mul_comm ((a + b) / c) R]; exact hd', Nat.div_dvd_of_dvd hcab, hcop⟩, ?_⟩
    show 4 * a * b ∣ 4 * a * b * c
    exact Dvd.intro c rfl
  · -- Type II witness: II1 (a, b, e)
    have hM : 4 * a * b ∣ M := hown
    obtain ⟨ha, hb, he, hab, hRe⟩ := h
    exact ⟨⟨ha, hb, he⟩, ⟨hRe, hab, coprime_of_dvd_add hRM hM hRe⟩, dvd_rfl⟩
  · -- kind 5: I1 (a, d, f)
    obtain ⟨hd, hf, hRf⟩ := h
    have ha : 0 < a := Nat.pos_of_ne_zero (by
      rintro rfl
      simp only [mul_zero, zero_mul, zero_add, Nat.dvd_one, zero_dvd_iff] at hf hRf
      omega)
    have hf0 : 0 < c := Nat.pos_of_ne_zero (by
      rintro rfl
      simp only [zero_dvd_iff] at hf
      omega)
    exact ⟨⟨ha, hd, hf0⟩, ⟨hRf, by convert hf using 2; ring⟩, dvd_rfl⟩
  · -- kind 6: I2 (a, c, f)
    obtain ⟨ha, hc, hcop, h1, h2⟩ := h
    have hf0 : 0 < c := Nat.pos_of_ne_zero (by
      rintro rfl
      rw [Nat.coprime_zero_left] at hcop
      have : 4 ≤ 4 * a * b := by
        calc 4 = 4 * 1 * 1 := by ring
          _ ≤ 4 * a * b := Nat.mul_le_mul (Nat.mul_le_mul le_rfl ha) hc
      omega)
    exact ⟨⟨ha, hc, hf0⟩, ⟨h1, h2, hcop⟩, dvd_rfl⟩
  · -- kind 7: I3 (c, d, f)
    obtain ⟨hd, hcop, h1, h2⟩ := h
    have hc : 0 < a := Nat.pos_of_ne_zero (by
      rintro rfl
      simp only [mul_zero, zero_mul, Nat.coprime_zero_right, zero_dvd_iff] at hcop h1
      omega)
    have hf0 : 0 < c := Nat.pos_of_ne_zero (by
      rintro rfl
      rw [Nat.coprime_zero_left] at hcop
      have : 4 ≤ 4 * a * b := by
        calc 4 = 4 * 1 * 1 := by ring
          _ ≤ 4 * a * b := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hc) hd
      omega)
    exact ⟨⟨hc, hd, hf0⟩, ⟨h1, by convert h2 using 2 <;> ring, hcop⟩, dvd_rfl⟩
  · -- kind 8: I4 (a, b, e)
    obtain ⟨ha, hb, he, hcop, h1⟩ := h
    have he0 : 0 < c := Nat.pos_of_ne_zero (by
      rintro rfl
      rw [Nat.coprime_zero_left] at hcop
      have : 4 ≤ 4 * a * b := by
        calc 4 = 4 * 1 * 1 := by ring
          _ ≤ 4 * a * b := Nat.mul_le_mul (Nat.mul_le_mul le_rfl ha) hb
      omega)
    exact ⟨⟨ha, hb, he0⟩, ⟨by rw [Nat.mul_comm c R]; exact h1, he, hcop⟩, dvd_rfl⟩
  · -- kind 9: II2 (a, d, f)
    obtain ⟨hd, h1, h2⟩ := h
    have ha : 0 < a := Nat.pos_of_ne_zero (by
      rintro rfl
      simp only [mul_zero, zero_mul, zero_dvd_iff] at h1
      omega)
    have hf0 : 0 < c := Nat.pos_of_ne_zero (by
      rintro rfl
      simp only [zero_dvd_iff] at h2
      have : 0 < 4 * a * a * b := by positivity
      omega)
    exact ⟨⟨ha, hd, hf0⟩, ⟨h1, by convert h2 using 2; ring⟩, dvd_rfl⟩
  · -- kind 10: II3 (a, d, e)
    obtain ⟨hd, hcop, h1⟩ := h
    have ha : 0 < a := Nat.pos_of_ne_zero (by
      rintro rfl
      simp only [mul_zero, zero_mul, Nat.coprime_zero_left, zero_add, zero_dvd_iff] at hcop h1
      omega)
    have he0 : 0 < c := Nat.pos_of_ne_zero (by
      rintro rfl
      rw [Nat.coprime_zero_right] at hcop
      have : 4 ≤ 4 * a * b := by
        calc 4 = 4 * 1 * 1 := by ring
          _ ≤ 4 * a * b := Nat.mul_le_mul (Nat.mul_le_mul le_rfl ha) hd
      omega)
    exact ⟨⟨ha, hd, he0⟩, ⟨by rw [show R + 4 * a ^ 2 * b + c = R + (4 * a * a * b + c) by ring]; exact h1, hcop⟩, dvd_rfl⟩

/-- **Every reason of nonzero kind is a `Fam` class.** If `entryOK M exc r w` accepts `w`
(nonzero kind) and `gcd(r, M) = 1`, then `w.toFam` has positive parameters, contains `r`, and
its modulus divides `M`. -/
theorem entryOK_toFam {M r : ℕ} {exc : List ℕ} {w : Wit} (hrM : Nat.Coprime r M) (hk : w.1 ≠ 0)
    (h : entryOK M exc r w = true) :
    w.toFam.Pos ∧ w.toFam.Mem r ∧ w.toFam.modulus ∣ M := by
  obtain ⟨hfam, hown⟩ := entryOK_fam hrM hk h
  obtain ⟨hpos, hmem, hmod⟩ := famConds_toFam hrM hown hfam
  exact ⟨hpos, hmem, hmod.trans hown⟩

/-- The same as an existence statement. -/
theorem entryOK_fam' {M r : ℕ} {exc : List ℕ} {w : Wit} (hrM : Nat.Coprime r M) (hk : w.1 ≠ 0)
    (h : entryOK M exc r w = true) : ∃ F : Xi5.Fam, F.Pos ∧ F.Mem r ∧ F.modulus ∣ M :=
  ⟨w.toFam, entryOK_toFam hrM hk h⟩

/-- **The polynomial families are `Fam` classes (kinds 5–10).** A successful `famOfTag M r w`
with `gcd(r, M) = 1` gives a family class with positive parameters that contains `r` and whose
modulus divides `M` (namely `w.toFam`). `famOK` is not needed. -/
theorem famOfTag_fam {M r : ℕ} {w : Wit} {xyz : Poly × Poly × Poly}
    (h : famOfTag M r w = some xyz) (hrM : Nat.Coprime r M) :
    ∃ F : Xi5.Fam, F.Pos ∧ F.Mem r ∧ F.modulus ∣ M := by
  obtain ⟨k, a, b, c⟩ := w
  have hk : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by
    by_contra hne
    simp only [famOfTag] at h
    simp [show k ≠ 5 by omega, show k ≠ 6 by omega, show k ≠ 7 by omega,
      show k ≠ 8 by omega, show k ≠ 9 by omega, show k ≠ 10 by omega] at h
  have key : FamConds (k, a, b, c) r ∧ Wit.ownModulus (k, a, b, c) ∣ M := by
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact famOfTag_I1 hrM h
    · exact famOfTag_I2 hrM h
    · exact famOfTag_I3 hrM h
    · exact famOfTag_I4 h
    · exact famOfTag_II2 h
    · exact famOfTag_II3 hrM h
  obtain ⟨hpos, hmem, hmod⟩ := famConds_toFam hrM key.2 key.1
  exact ⟨_, hpos, hmem, hmod.trans key.2⟩

/-- **The congruence witnesses are `Fam` classes (kinds 1, 2).** A witness passing `witOK r M w`
with `gcd(r, M) = 1` gives a family class (I4 for Type I, II1 for Type II) with positive
parameters that contains `r` and whose modulus divides `M`. -/
theorem witOK_fam {M r : ℕ} {w : Wit} (h : witOK r M w = true) (hrM : Nat.Coprime r M) :
    ∃ F : Xi5.Fam, F.Pos ∧ F.Mem r ∧ F.modulus ∣ M := by
  obtain ⟨k, a, b, c⟩ := w
  have hk : k ≠ 0 := by
    rintro rfl
    simp [witOK] at h
  have hk5 : ¬ 5 ≤ k := by
    intro h5
    simp only [witOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [show k ≠ 2 by omega, show k ≠ 1 by omega] at h
  have hk3 : k ≠ 3 := by
    rintro rfl
    simp [witOK] at h
  have he : entryOK M [] r (k, a, b, c) = true := by
    unfold entryOK
    simp only [hk, hk3, hk5, ite_false]
    exact h
  exact entryOK_fam' hrM hk he

/-! ### Corollaries for the points ξ(u) -/

/-- A number agreeing with ξ(u) modulo M has its residue prime to M. -/
theorem _root_.Xi5.Agrees.coprime_mod {u M n : ℕ} (hu : ¬ 17 ∣ u) (hn : Agrees u M n) :
    Nat.Coprime (n % M) M := by
  have := hn.coprime hu
  unfold Nat.Coprime at this ⊢
  rw [← Nat.gcd_rec, Nat.gcd_comm]; exact this

/-- **No tree reason reaches a point outside every family class.** If 17 ∤ u and ξ(u) lies in no
positive family class whose modulus divides `M`, then no reason of nonzero kind passes
`entryOK` on the class of a number that agrees with ξ(u) modulo `M`. -/
theorem entryOK_not_of_family {u M n : ℕ} {exc : List ℕ} {w : Wit} (hu : ¬ 17 ∣ u) (hM : 0 < M)
    (hn : Agrees u M n) (hk : w.1 ≠ 0)
    (hfam : ∀ F : Xi5.Fam, F.Pos → F.modulus ∣ M → Agrees u F.modulus n → ¬ F.Mem n) :
    entryOK M exc (n % M) w = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  obtain ⟨hpos, hmem, hmod⟩ := entryOK_toFam (hn.coprime_mod hu) hk h
  have hmn : n ≡ n % M [MOD w.toFam.modulus] := ((Nat.mod_modEq n M).symm).of_dvd hmod
  exact hfam _ hpos hmod (hn.of_dvd hM.ne' hmod) ((Xi5.Fam.mem_iff_of_modEq hmn).mpr hmem)

/-- The reasons of type ab: Type I and Type II witnesses (kinds 1, 2), I4 (kind 8) and I2 with
17 ∤ f (kind 6). -/
def _root_.Wit.IsAB (w : Wit) : Prop :=
  w.1 = 1 ∨ w.1 = 2 ∨ w.1 = 8 ∨ (w.1 = 6 ∧ ¬ 17 ∣ w.2.2.2)

theorem toFam_isAB {w : Wit} (h : w.IsAB) : w.toFam.IsAB := by
  obtain ⟨k, a, b, c⟩ := w
  rcases h with h | h | h | ⟨h, hc⟩ <;> simp only at h <;> subst h
  · exact trivial
  · exact trivial
  · exact trivial
  · exact hc

/-- **No tree reason of type ab covers a class agreeing with ξ(τ), 1 ≤ τ ≤ 7 (so ξ₅, ξ₇), at any
modulus.** Type ab: kinds 1, 2, 8, and kind 6 (I2) with 17 ∤ f. -/
theorem entryOK_not_xi_ab {τ M n : ℕ} {exc : List ℕ} {w : Wit} (hτ : 1 ≤ τ ∧ τ ≤ 7) (hM : 0 < M)
    (hn : Agrees τ M n) (hab : w.IsAB) : entryOK M exc (n % M) w = false := by
  have hu : ¬ 17 ∣ τ := fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  by_contra h
  rw [Bool.not_eq_false] at h
  have hk : w.1 ≠ 0 := by rcases hab with h | h | h | ⟨h, -⟩ <;> omega
  obtain ⟨hpos, hmem, hmod⟩ := entryOK_toFam (hn.coprime_mod hu) hk h
  have hmn : n ≡ n % M [MOD w.toFam.modulus] := ((Nat.mod_modEq n M).symm).of_dvd hmod
  exact xi_not_in_ab hτ _ hpos (toFam_isAB hab) n (hn.of_dvd hM.ne' hmod)
    ((Xi5.Fam.mem_iff_of_modEq hmn).mpr hmem)

/-- The same for ξ(τ⁻¹). -/
theorem entryOK_not_xi_inv_ab {τ M n : ℕ} {exc : List ℕ} {w : Wit} (hτ : 1 ≤ τ ∧ τ ≤ 7)
    (hM : 0 < M) (hn : AgreesInv τ M n) (hab : w.IsAB) : entryOK M exc (n % M) w = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  have hk : w.1 ≠ 0 := by rcases hab with h | h | h | ⟨h, -⟩ <;> omega
  have hcop : Nat.Coprime (n % M) M := by
    have := hn.coprime
    unfold Nat.Coprime at this ⊢
    rw [← Nat.gcd_rec, Nat.gcd_comm]; exact this
  obtain ⟨hpos, hmem, hmod⟩ := entryOK_toFam hcop hk h
  have hmn : n ≡ n % M [MOD w.toFam.modulus] := ((Nat.mod_modEq n M).symm).of_dvd hmod
  exact xi_inv_not_in_ab hτ _ hpos (toFam_isAB hab) n (hn.of_dvd hM.ne' hmod)
    ((Xi5.Fam.mem_iff_of_modEq hmn).mpr hmem)

end ErdosStrausOptimality.FamLink

#print axioms ErdosStrausOptimality.FamLink.famConds_toFam
#print axioms ErdosStrausOptimality.FamLink.entryOK_toFam
#print axioms ErdosStrausOptimality.FamLink.famOfTag_fam
#print axioms ErdosStrausOptimality.FamLink.witOK_fam
#print axioms ErdosStrausOptimality.FamLink.entryOK_not_of_family
#print axioms ErdosStrausOptimality.FamLink.entryOK_not_xi_ab
#print axioms ErdosStrausOptimality.FamLink.entryOK_not_xi_inv_ab
