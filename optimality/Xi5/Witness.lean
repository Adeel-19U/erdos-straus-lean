import Xi5.Main
import ErdosStraus.Congruence

/-!
# The main project's congruence witnesses never reach ξ₅ or ξ₇ (v₁₇(M) ≤ `maxLevel`)

`witOK r M w` (`ErdosStraus/Congruence.lean`) is the check the tree certificates use for a
Type I or Type II witness w on the class r mod M. For a point ξ(u), every n that agrees with it
modulo M is prime to M, and then:

* a Type II witness (2, a, b, e) puts n in the II1 class (a, b, e);
* a Type I witness (1, a, b, c) puts n in the I4 class (a, b, (a + b)/c): c ∣ n(a + b) and
  (c, n) = 1 force c ∣ a + b.

So `no_witness`: no witness passes `witOK` on the class of such an n, whenever
v₁₇(M) ≤ `maxLevel`. (The Elsholtz–Tao families of `famOK`, kinds 5–10, are covered by
`xi5_not_in_family` as families; the link from their polynomial encoding `famOfTag` to `Fam` is
not formalized here.)
-/

namespace Xi5

theorem Agrees.of_dvd {u D M n : ℕ} (hM : M ≠ 0) (h : Agrees u M n) (hD : D ∣ M) :
    Agrees u D n :=
  ⟨h.1.of_dvd (Nat.ordProj_dvd_ordProj_of_dvd hM hD 17),
    h.2.of_dvd (Nat.ordCompl_dvd_ordCompl_of_dvd hD 17)⟩

/-- A number that agrees with ξ(u) modulo M, 17 ∤ u, is prime to M. -/
theorem Agrees.coprime {u M n : ℕ} (hu : ¬ 17 ∣ u) (h : Agrees u M n) : Nat.Coprime n M := by
  have h1 : Nat.Coprime n (17 ^ M.factorization 17) := by
    unfold Nat.Coprime; rw [h.1.gcd_eq]
    exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd prime17).mpr hu).symm
  have h2 : Nat.Coprime n (M / 17 ^ M.factorization 17) := by
    unfold Nat.Coprime; rw [h.2.gcd_eq]; simp
  have := Nat.Coprime.mul_right h1 h2
  rwa [Nat.ordProj_mul_ordCompl_eq_self] at this

/-- No Type I or Type II witness of the main project passes `witOK` on the class of a number
that agrees with ξ(u) modulo M, when the checks pass up to `maxLevel` ≥ v₁₇(M). -/
theorem no_witness {u : ℕ} (hu : ¬ 17 ∣ u) (hgood : ∀ j, j ≤ maxLevel → Good j u) {M n : ℕ}
    (hM : 0 < M) (hj : M.factorization 17 ≤ maxLevel) (hn : Agrees u M n) (w : Wit) :
    witOK (n % M) M w = false := by
  have hcop := hn.coprime hu
  have hv : ∀ {D}, D ∣ M → D.factorization 17 ≤ maxLevel := fun hD =>
    le_trans ((Nat.factorization_le_iff_dvd (by rintro rfl; simp at hD; omega) hM.ne').mpr hD 17) hj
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
    exact not_mem_of_good (hgood _ (hv hD)) (F := Fam.II1 a b c) ⟨ha, hb, hc⟩ rfl
      (hn.of_dvd hM.ne' hD) ⟨h1, Nat.dvd_of_mod_eq_zero hdiv, hco⟩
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
      have : c ∣ n * (a + b) := (Nat.dvd_add_left (dvd_refl c)).mp (dvd_trans ⟨4 * a * b, by ring⟩ h1)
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
    exact not_mem_of_good (hgood _ (hv hD')) (F := Fam.I4 a b e) ⟨ha, hb, he0⟩ rfl
      (hn.of_dvd hM.ne' hD') ⟨h2, ⟨c, by rw [he]; ring⟩, hco⟩

end Xi5

#print axioms Xi5.no_witness
