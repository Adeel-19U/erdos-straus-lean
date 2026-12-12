import Xi5.ABAll
import ErdosStraus.Congruence

/-!
# The main project's congruence witnesses never reach ξ(τ) or ξ(τ⁻¹), at any modulus

`witOK r M w` (`ErdosStraus/Congruence.lean`) is the check the tree certificates use for a
Type I or Type II witness w on the class r mod M. `Xi5/Witness.lean` shows that no such witness
passes on the class of a number agreeing with ξ₅ or ξ₇ modulo M when v₁₇(M) ≤ `maxLevel`. Here
the level bound is gone: a Type II witness gives a II1 class and a Type I witness an I4 class,
both of type ab, and `Xi5/ABAll.lean` excludes type ab at every level.

* `no_witness_all`: for 1 ≤ τ ≤ 7 and every modulus M > 0, no witness passes `witOK` on the
  class of a number that agrees with ξ(τ) (or, `no_witness_inv_all`, with ξ(τ⁻¹)) modulo M.

`Agrees.of_dvd` and `Agrees.coprime` moved here from `Xi5/Witness.lean`, which imports this file.
-/

namespace Xi5

theorem Agrees.of_dvd {u D M n : ℕ} (hM : M ≠ 0) (h : Agrees u M n) (hD : D ∣ M) :
    Agrees u D n :=
  ⟨h.1.of_dvd (Nat.ordProj_dvd_ordProj_of_dvd hM hD 17),
    h.2.of_dvd (Nat.ordCompl_dvd_ordCompl_of_dvd hD 17)⟩

theorem AgreesInv.of_dvd {u D M n : ℕ} (hM : M ≠ 0) (h : AgreesInv u M n) (hD : D ∣ M) :
    AgreesInv u D n :=
  ⟨h.1.of_dvd (Nat.ordProj_dvd_ordProj_of_dvd hM hD 17),
    h.2.of_dvd (Nat.ordCompl_dvd_ordCompl_of_dvd hD 17)⟩

/-- n ≡ 1 modulo the 17-free part and n prime to 17 (when the 17-part is nontrivial) give
n prime to M. -/
theorem coprime_of_parts {M n : ℕ} (h1 : Nat.Coprime n (17 ^ M.factorization 17))
    (h2 : n ≡ 1 [MOD M / 17 ^ M.factorization 17]) : Nat.Coprime n M := by
  have h2' : Nat.Coprime n (M / 17 ^ M.factorization 17) := by
    unfold Nat.Coprime; rw [h2.gcd_eq]; simp
  have := Nat.Coprime.mul_right h1 h2'
  rwa [Nat.ordProj_mul_ordCompl_eq_self] at this

/-- A number that agrees with ξ(u) modulo M, 17 ∤ u, is prime to M. -/
theorem Agrees.coprime {u M n : ℕ} (hu : ¬ 17 ∣ u) (h : Agrees u M n) : Nat.Coprime n M := by
  refine coprime_of_parts ?_ h.2
  unfold Nat.Coprime; rw [h.1.gcd_eq]
  exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd prime17).mpr hu).symm

/-- A number that agrees with ξ(u⁻¹) modulo M is prime to M. -/
theorem AgreesInv.coprime {u M n : ℕ} (h : AgreesInv u M n) : Nat.Coprime n M := by
  refine coprime_of_parts ?_ h.2
  have h1 : Nat.Coprime (u * n) (17 ^ M.factorization 17) := by
    unfold Nat.Coprime; rw [h.1.gcd_eq]; simp
  exact Nat.Coprime.coprime_mul_left h1

/-- The common core: if every type-ab class through a divisor D of M misses n, and n is prime
to M, then no witness passes `witOK` on the class of n mod M. -/
theorem no_witness_of {M n : ℕ} (hcop : Nat.Coprime n M)
    (hab : ∀ F : Fam, F.Pos → F.IsAB → F.modulus ∣ M → ¬ F.Mem n) (w : Wit) :
    witOK (n % M) M w = false := by
  -- a divisor of a factor of M that divides n is 1
  have hunit : ∀ {g D}, D ∣ M → g ∣ D → g ∣ n → g = 1 := fun hD hgD hgn =>
    Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_right (dvd_trans hgD hD) hcop).symm hgn
  by_contra hw
  rw [Bool.not_eq_false] at hw
  obtain ⟨k, a, b, c⟩ := w
  simp only [witOK, Wit.modulus, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
  obtain ⟨⟨⟨⟨ha, hb⟩, hc⟩, hMd⟩, hw⟩ := hw
  split at hw <;> split at hMd
  · -- Type II: the II1 class (a, b, c)
    obtain ⟨hdiv, hm⟩ := by simpa using hw
    have hD : 4 * a * b ∣ M := Nat.dvd_of_mod_eq_zero hMd
    have h1 : 4 * a * b ∣ n + c := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, ← Nat.mod_mod_of_dvd n hD, ← Nat.add_mod]; exact hm
    have hco : Nat.Coprime c (4 * a * b) := by
      show Nat.gcd c (4 * a * b) = 1
      refine hunit hD (Nat.gcd_dvd_right _ _) ?_
      exact (Nat.dvd_add_left (Nat.gcd_dvd_left _ _)).mp (dvd_trans (Nat.gcd_dvd_right _ _) h1)
    exact hab (Fam.II1 a b c) ⟨ha, hb, hc⟩ trivial hD ⟨h1, Nat.dvd_of_mod_eq_zero hdiv, hco⟩
  · contradiction
  · contradiction
  · -- Type I: the I4 class (a, b, (a + b)/c)
    obtain ⟨-, hm⟩ := by simpa using hw
    have hD : 4 * a * b * c ∣ M := Nat.dvd_of_mod_eq_zero hMd
    have h1 : 4 * a * b * c ∣ n * (a + b) + c := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, Nat.mul_mod, ← Nat.mod_mod_of_dvd n hD, ← Nat.mul_mod, ← Nat.add_mod]
      exact hm
    have hcab : c ∣ a + b := by
      have : c ∣ n * (a + b) :=
        (Nat.dvd_add_left (dvd_refl c)).mp (dvd_trans ⟨4 * a * b, by ring⟩ h1)
      exact (Nat.Coprime.symm (Nat.Coprime.coprime_dvd_right
        (dvd_trans ⟨4 * a * b, by ring⟩ hD) hcop)).dvd_of_dvd_mul_left this
    obtain ⟨e, he⟩ := hcab
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have hD' : 4 * a * b ∣ M := dvd_trans ⟨c, rfl⟩ hD
    have h2 : 4 * a * b ∣ e * n + 1 := by
      have : 4 * a * b * c ∣ c * (e * n + 1) := by
        rw [show c * (e * n + 1) = n * (a + b) + c by rw [he]; ring]; exact h1
      rw [show 4 * a * b * c = c * (4 * a * b) by ring] at this
      exact Nat.dvd_of_mul_dvd_mul_left hc this
    have hco : Nat.Coprime e (4 * a * b) := by
      show Nat.gcd e (4 * a * b) = 1
      exact Nat.dvd_one.mp ((Nat.dvd_add_right (Dvd.dvd.mul_right (Nat.gcd_dvd_left _ _) n)).mp
        (dvd_trans (Nat.gcd_dvd_right _ _) h2))
    exact hab (Fam.I4 a b e) ⟨ha, hb, he0⟩ trivial hD' ⟨h2, ⟨c, by rw [he]; ring⟩, hco⟩

/-- **No Type I or Type II witness of the main project passes `witOK` on the class of a number
that agrees with ξ(τ) modulo M, for 1 ≤ τ ≤ 7 (so ξ₅, ξ₇) and any modulus M > 0.** -/
theorem no_witness_all {τ : ℕ} (hτ : 1 ≤ τ ∧ τ ≤ 7) {M n : ℕ} (hM : 0 < M)
    (hn : Agrees τ M n) (w : Wit) : witOK (n % M) M w = false :=
  no_witness_of (hn.coprime fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega))
    (fun F hF hab hD => xi_not_in_ab hτ F hF hab n (hn.of_dvd hM.ne' hD)) w

/-- The same for ξ(τ⁻¹). -/
theorem no_witness_inv_all {τ : ℕ} (hτ : 1 ≤ τ ∧ τ ≤ 7) {M n : ℕ} (hM : 0 < M)
    (hn : AgreesInv τ M n) (w : Wit) : witOK (n % M) M w = false :=
  no_witness_of hn.coprime
    (fun F hF hab hD => xi_inv_not_in_ab hτ F hF hab n (hn.of_dvd hM.ne' hD)) w

end Xi5

#print axioms Xi5.no_witness_all
#print axioms Xi5.no_witness_inv_all
