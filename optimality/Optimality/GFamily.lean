import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import ErdosStraus.Congruence

/-!
# The family G_ℓ: Theorem 1 of `notes/hard-primes.md` (Brief 26)

Let ℓ be a prime, k ∈ {1, 2, 3, 6}, a·b = k·ℓ, e ∣ a + b and e ≡ −1 (mod 4k).

* `G_family_II`: every n ≡ 1 (mod 24) with n ≡ −e (mod ℓ) passes `witOK` with the Type II
  witness `(2, a, b, e)` at modulus `4ab`, hence `ES n`.
* `G_family_I`: every n ≡ 1 (mod 24) with n·e ≡ −1 (mod ℓ) passes `witOK` with the Type I
  witness `(1, a, b, (a+b)/e)` at modulus `4ab·(a+b)/e`, hence `ES n`.

Both hold for every prime ℓ ≥ 5, uniformly (no case split on ℓ). The proof is the two-line
divisibility argument of the note: 4k ∣ 24 gives 4k ∣ n + e (resp. n·e + 1), ℓ divides it by
hypothesis, and gcd(ℓ, 4k) = 1. The general forms `G_family_II_of_coprime`,
`G_family_I_of_coprime` only ask `Nat.Coprime ℓ (4k)`. The note's hypothesis gcd(e, 4ab) = 1 is
not needed.

Corollaries (`ES_neg_one`, `ES_neg_two`, `ES_neg_three`, `ES_neg_seven`): for c = 1, 2, 3, 7 and
every prime ℓ at which −c is a non-residue, every n ≡ 1 (mod 24) with n ≡ −c (mod ℓ) satisfies
`ES n`, with the explicit witness of the note's table. Each is stated twice: with the congruence
condition on ℓ (`…_of_mod`), and with `¬ IsSquare (-c : ZMod ℓ)`.
-/

namespace ErdosStrausOptimality.GFamily

/-- The admissible k of Theorem 1. -/
def AdmK (k : ℕ) : Prop := k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 6

theorem four_mul_dvd_24 {k : ℕ} (hk : AdmK k) : 4 * k ∣ 24 := by
  rcases hk with rfl | rfl | rfl | rfl <;> decide

/-- A prime ℓ ≥ 5 is coprime to 4k. -/
theorem coprime_four_mul {ℓ k : ℕ} (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) (hk : AdmK k) :
    Nat.Coprime ℓ (4 * k) := by
  rw [hℓ.coprime_iff_not_dvd]
  intro h
  have h24 : ℓ ∣ 24 := h.trans (four_mul_dvd_24 hk)
  have : ℓ ≤ 24 := Nat.le_of_dvd (by norm_num) h24
  interval_cases ℓ <;> first | omega | exact absurd (hℓ.eq_one_or_self_of_dvd 2 (by norm_num)) (by omega)

theorem four_mul_dvd_add {k n e : ℕ} (hk : AdmK k) (he : e % (4 * k) = 4 * k - 1)
    (hn : n % 24 = 1) : 4 * k ∣ n + e := by
  apply Nat.dvd_of_mod_eq_zero
  rcases hk with rfl | rfl | rfl | rfl <;> omega

theorem four_mul_dvd_mul_add_one {k n e : ℕ} (hk : AdmK k) (he : e % (4 * k) = 4 * k - 1)
    (hn : n % 24 = 1) : 4 * k ∣ n * e + 1 := by
  have h1 : 4 * k ∣ e + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rcases hk with rfl | rfl | rfl | rfl <;> omega
  obtain ⟨q, rfl⟩ : ∃ q, n = 24 * q + 1 := ⟨n / 24, by omega⟩
  rw [show (24 * q + 1) * e + 1 = 24 * (q * e) + (e + 1) by ring]
  exact dvd_add (dvd_mul_of_dvd_left (four_mul_dvd_24 hk) _) h1

/-! ### Theorem 1, Type II -/

/-- Theorem 1 (Type II), general form: ℓ coprime to 4k. -/
theorem G_family_II_witOK_of_coprime {ℓ k a b e n : ℕ} (hk : AdmK k) (hcop : Nat.Coprime ℓ (4 * k))
    (hab : a * b = k * ℓ) (ha : 0 < a) (hb : 0 < b) (hdiv : e ∣ a + b)
    (he : e % (4 * k) = 4 * k - 1) (hn : n % 24 = 1) (hnℓ : (n + e) % ℓ = 0) :
    witOK (n % (4 * a * b)) (4 * a * b) (2, a, b, e) = true := by
  have hM : 4 * a * b = 4 * k * ℓ := by rw [Nat.mul_assoc, hab, ← Nat.mul_assoc]
  have hdvd : 4 * k * ℓ ∣ n + e :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop.symm (four_mul_dvd_add hk he hn)
      (Nat.dvd_of_mod_eq_zero hnℓ)
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h; rcases hk with rfl | rfl | rfl | rfl <;> simp at he
    · exact h
  simp only [witOK, Wit.modulus, ite_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨⟨⟨ha, hb⟩, he0⟩, Nat.mod_self _⟩, Nat.mod_eq_zero_of_dvd hdiv, ?_⟩
  rw [Nat.mod_add_mod, hM]
  exact Nat.mod_eq_zero_of_dvd hdvd

/-- **Theorem 1 (Type II)** [Lean]. ℓ prime ≥ 5, k ∈ {1, 2, 3, 6}, a·b = k·ℓ, e ∣ a + b,
e ≡ −1 (mod 4k). Every n ≡ 1 (mod 24) with n ≡ −e (mod ℓ) passes `witOK` with `(2, a, b, e)`
at modulus `4ab`, and so `ES n`. -/
theorem G_family_II {ℓ k a b e n : ℕ} (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) (hk : AdmK k)
    (hab : a * b = k * ℓ) (hdiv : e ∣ a + b) (he : e % (4 * k) = 4 * k - 1)
    (hn : n % 24 = 1) (hnℓ : (n + e) % ℓ = 0) :
    witOK (n % (4 * a * b)) (4 * a * b) (2, a, b, e) = true ∧ ES n := by
  have hkpos : 0 < k := by rcases hk with rfl | rfl | rfl | rfl <;> norm_num
  have hpos : 0 < a * b := by rw [hab]; exact Nat.mul_pos hkpos hℓ.pos
  have hw := G_family_II_witOK_of_coprime hk (coprime_four_mul hℓ h5 hk) hab
    (Nat.pos_of_mul_pos_right hpos) (Nat.pos_of_mul_pos_left hpos) hdiv he hn hnℓ
  exact ⟨hw, witOK_sound (by omega) hw⟩

/-! ### Theorem 1, Type I -/

/-- Theorem 1 (Type I), general form: ℓ coprime to 4k. -/
theorem G_family_I_witOK_of_coprime {ℓ k a b e n : ℕ} (hk : AdmK k) (hcop : Nat.Coprime ℓ (4 * k))
    (hab : a * b = k * ℓ) (ha : 0 < a) (hb : 0 < b) (hdiv : e ∣ a + b)
    (he : e % (4 * k) = 4 * k - 1) (hn : n % 24 = 1) (hnℓ : (n * e + 1) % ℓ = 0) :
    witOK (n % (4 * a * b * ((a + b) / e))) (4 * a * b * ((a + b) / e))
      (1, a, b, (a + b) / e) = true := by
  set c := (a + b) / e with hc
  have hM : 4 * a * b = 4 * k * ℓ := by rw [Nat.mul_assoc, hab, ← Nat.mul_assoc]
  have hdvd : 4 * k * ℓ ∣ n * e + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop.symm (four_mul_dvd_mul_add_one hk he hn)
      (Nat.dvd_of_mod_eq_zero hnℓ)
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h; rcases hk with rfl | rfl | rfl | rfl <;> simp at he
    · exact h
  have hce : c * e = a + b := Nat.div_mul_cancel hdiv
  have hc0 : 0 < c := Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) he0
  -- n(a+b) + c = c(ne + 1), and 4ab ∣ ne + 1
  have hkey : 4 * a * b * c ∣ n * (a + b) + c := by
    have : n * (a + b) + c = (n * e + 1) * c := by rw [← hce]; ring
    rw [this]
    exact Nat.mul_dvd_mul (hM ▸ hdvd) (dvd_refl c)
  simp only [witOK, Wit.modulus, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨⟨⟨ha, hb⟩, hc0⟩, ?_⟩, ?_⟩
  · simp
  · simp only [show ¬ (1 = 2) from by decide, ite_false]
    have hmod : n % (4 * a * b * c) * (a + b) + c ≡ n * (a + b) + c [MOD 4 * a * b * c] :=
      ((Nat.mod_modEq n _).mul_right _).add_right _
    unfold Nat.ModEq at hmod
    rw [hmod]; simp [Nat.mod_eq_zero_of_dvd hkey]

/-- **Theorem 1 (Type I)** [Lean]. ℓ prime ≥ 5, k ∈ {1, 2, 3, 6}, a·b = k·ℓ, e ∣ a + b,
e ≡ −1 (mod 4k). Every n ≡ 1 (mod 24) with n·e ≡ −1 (mod ℓ) passes `witOK` with
`(1, a, b, (a+b)/e)` at modulus `4ab·(a+b)/e`, and so `ES n`. -/
theorem G_family_I {ℓ k a b e n : ℕ} (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) (hk : AdmK k)
    (hab : a * b = k * ℓ) (hdiv : e ∣ a + b) (he : e % (4 * k) = 4 * k - 1)
    (hn : n % 24 = 1) (hnℓ : (n * e + 1) % ℓ = 0) :
    witOK (n % (4 * a * b * ((a + b) / e))) (4 * a * b * ((a + b) / e))
      (1, a, b, (a + b) / e) = true ∧ ES n := by
  have hkpos : 0 < k := by rcases hk with rfl | rfl | rfl | rfl <;> norm_num
  have hpos : 0 < a * b := by rw [hab]; exact Nat.mul_pos hkpos hℓ.pos
  have hw := G_family_I_witOK_of_coprime hk (coprime_four_mul hℓ h5 hk) hab
    (Nat.pos_of_mul_pos_right hpos) (Nat.pos_of_mul_pos_left hpos) hdiv he hn hnℓ
  exact ⟨hw, witOK_sound (by omega) hw⟩

/-! ### Corollaries: −1, −2, −3, −7 (congruence form) -/

/-- −1, for ℓ ≡ 3 (mod 4): witness `(2, 1, 2ℓ, 2ℓ+1)` (k = 2) at modulus `8ℓ`. -/
theorem ES_neg_one_of_mod {ℓ n : ℕ} (hℓ : ℓ.Prime) (hℓ4 : ℓ % 4 = 3)
    (hn : n % 24 = 1) (hnℓ : (n + 1) % ℓ = 0) :
    witOK (n % (4 * 1 * (2 * ℓ))) (4 * 1 * (2 * ℓ)) (2, 1, 2 * ℓ, 2 * ℓ + 1) = true ∧ ES n := by
  have h2 := hℓ.two_le
  by_cases h5 : 5 ≤ ℓ
  · refine G_family_II hℓ h5 (Or.inr (Or.inl rfl)) (by ring) (by simp [Nat.add_comm])
      (by omega) hn ?_
    rw [show n + (2 * ℓ + 1) = (n + 1) + ℓ * 2 by ring, Nat.add_mul_mod_self_left, hnℓ]
  · exfalso; interval_cases ℓ <;> omega

/-- −2, for ℓ ≡ 5 (mod 8): Type I witness `(1, 1, ℓ, 2)` (k = 1, e = (ℓ+1)/2) at modulus `8ℓ`. -/
theorem ES_neg_two_of_mod5 {ℓ n : ℕ} (hℓ : ℓ.Prime) (hℓ8 : ℓ % 8 = 5)
    (hn : n % 24 = 1) (hnℓ : (n + 2) % ℓ = 0) :
    witOK (n % (4 * 1 * ℓ * 2)) (4 * 1 * ℓ * 2) (1, 1, ℓ, 2) = true ∧ ES n := by
  have h5 : 5 ≤ ℓ := by omega
  have he : (1 + ℓ) / ((ℓ + 1) / 2) = 2 := by
    rw [show 1 + ℓ = (ℓ + 1) / 2 * 2 by omega, Nat.mul_div_cancel_left _ (by omega)]
  have := G_family_I (e := (ℓ + 1) / 2) (a := 1) (b := ℓ) (n := n) hℓ h5 (Or.inl rfl) (by ring)
    ⟨2, by omega⟩ (by omega) hn ?_
  · rwa [he] at this
  · -- n·(ℓ+1)/2 + 1 ≡ 0 mod ℓ: 2·(n(ℓ+1)/2 + 1) = n(ℓ+1) + 2 ≡ n + 2
    have hodd : (ℓ + 1) / 2 * 2 = ℓ + 1 := by omega
    have h2 : ℓ ∣ 2 * (n * ((ℓ + 1) / 2) + 1) := by
      have : 2 * (n * ((ℓ + 1) / 2) + 1) = (n + 2) + ℓ * n := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 n, Nat.mul_assoc, Nat.mul_comm 2,
          hodd]; ring
      rw [this]; exact dvd_add (Nat.dvd_of_mod_eq_zero hnℓ) (dvd_mul_right _ _)
    have hcop : Nat.Coprime ℓ 2 := (Nat.coprime_primes hℓ Nat.prime_two).2 (by omega)
    exact Nat.mod_eq_zero_of_dvd (hcop.dvd_of_dvd_mul_left h2)

/-- −2, for ℓ ≡ 7 (mod 8): Type I witness `(1, 1, 3ℓ, 2)` (k = 3, e = (3ℓ+1)/2) at modulus
`24ℓ`. -/
theorem ES_neg_two_of_mod7 {ℓ n : ℕ} (hℓ : ℓ.Prime) (hℓ8 : ℓ % 8 = 7)
    (hn : n % 24 = 1) (hnℓ : (n + 2) % ℓ = 0) :
    witOK (n % (4 * 1 * (3 * ℓ) * 2)) (4 * 1 * (3 * ℓ) * 2) (1, 1, 3 * ℓ, 2) = true ∧ ES n := by
  have h2 := hℓ.two_le
  by_cases h5 : 5 ≤ ℓ
  · have he : (1 + 3 * ℓ) / ((3 * ℓ + 1) / 2) = 2 := by
      rw [Nat.add_comm]; exact Nat.div_div_self (by omega) (by omega) |>.trans (by omega)
    have := G_family_I (e := (3 * ℓ + 1) / 2) (a := 1) (b := 3 * ℓ) (n := n) hℓ h5
      (Or.inr (Or.inr (Or.inl rfl))) (by ring) ⟨2, by omega⟩ (by omega) hn ?_
    · rwa [he] at this
    · have hodd : (3 * ℓ + 1) / 2 * 2 = 3 * ℓ + 1 := by omega
      have h2 : ℓ ∣ 2 * (n * ((3 * ℓ + 1) / 2) + 1) := by
        have : 2 * (n * ((3 * ℓ + 1) / 2) + 1) = (n + 2) + ℓ * (3 * n) := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 n, Nat.mul_assoc, Nat.mul_comm 2,
            hodd]; ring
        rw [this]; exact dvd_add (Nat.dvd_of_mod_eq_zero hnℓ) (dvd_mul_right _ _)
      have hcop : Nat.Coprime ℓ 2 := (Nat.coprime_primes hℓ Nat.prime_two).2 (by omega)
      exact Nat.mod_eq_zero_of_dvd (hcop.dvd_of_dvd_mul_left h2)
  · exfalso; interval_cases ℓ <;> omega

/-- −3, for an odd prime ℓ ≡ 2 (mod 3): witness `(2, 1, ℓ, 3)` (k = 1) at modulus `4ℓ`. -/
theorem ES_neg_three_of_mod {ℓ n : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓ3 : ℓ % 3 = 2)
    (hn : n % 24 = 1) (hnℓ : (n + 3) % ℓ = 0) :
    witOK (n % (4 * 1 * ℓ)) (4 * 1 * ℓ) (2, 1, ℓ, 3) = true ∧ ES n := by
  have h2 := hℓ.two_le
  by_cases h5 : 5 ≤ ℓ
  · exact G_family_II hℓ h5 (Or.inl rfl) (by ring) (Nat.dvd_of_mod_eq_zero (by omega))
      (by norm_num) hn hnℓ
  · exfalso; interval_cases ℓ <;> omega

/-- −7, for ℓ ≡ 6 (mod 7): witness `(2, 1, ℓ, 7)` (k = 1) at modulus `4ℓ`. -/
theorem ES_neg_seven_of_mod6 {ℓ n : ℕ} (hℓ : ℓ.Prime) (hℓ7 : ℓ % 7 = 6)
    (hn : n % 24 = 1) (hnℓ : (n + 7) % ℓ = 0) :
    witOK (n % (4 * 1 * ℓ)) (4 * 1 * ℓ) (2, 1, ℓ, 7) = true ∧ ES n :=
  G_family_II hℓ (by omega) (Or.inl rfl) (by ring) (Nat.dvd_of_mod_eq_zero (by omega))
    (by norm_num) hn hnℓ

/-- −7, for ℓ ≡ 3 (mod 7): witness `(2, 1, 2ℓ, 7)` (k = 2) at modulus `8ℓ`. -/
theorem ES_neg_seven_of_mod3 {ℓ n : ℕ} (hℓ : ℓ.Prime) (hℓ7 : ℓ % 7 = 3)
    (hn : n % 24 = 1) (hnℓ : (n + 7) % ℓ = 0) :
    witOK (n % (4 * 1 * (2 * ℓ))) (4 * 1 * (2 * ℓ)) (2, 1, 2 * ℓ, 7) = true ∧ ES n := by
  have h2 := hℓ.two_le
  by_cases h5 : 5 ≤ ℓ
  · exact G_family_II hℓ h5 (Or.inr (Or.inl rfl)) (by ring)
      (Nat.dvd_of_mod_eq_zero (by omega)) (by norm_num) hn hnℓ
  · exfalso; interval_cases ℓ <;> omega

/-- −7, for ℓ ≡ 5 (mod 7): witness `(2, 2, ℓ, 7)` (k = 2) at modulus `8ℓ`. -/
theorem ES_neg_seven_of_mod5 {ℓ n : ℕ} (hℓ : ℓ.Prime) (hℓ7 : ℓ % 7 = 5)
    (hn : n % 24 = 1) (hnℓ : (n + 7) % ℓ = 0) :
    witOK (n % (4 * 2 * ℓ)) (4 * 2 * ℓ) (2, 2, ℓ, 7) = true ∧ ES n :=
  G_family_II hℓ (by omega) (Or.inr (Or.inl rfl)) (by ring)
    (Nat.dvd_of_mod_eq_zero (by omega)) (by norm_num) hn hnℓ

/-! ### Corollaries in non-residue form -/

section NonRes

open ZMod

/-- For odd primes ℓ ≠ q with q ≡ 3 (mod 4): −q is a square mod ℓ iff ℓ is a square mod q. -/
theorem isSquare_neg_prime_iff {ℓ q : ℕ} [Fact ℓ.Prime] [Fact q.Prime] (hℓ2 : ℓ ≠ 2)
    (hq4 : q % 4 = 3) (hne : ℓ ≠ q) :
    IsSquare (-(q : ZMod ℓ)) ↔ IsSquare (ℓ : ZMod q) := by
  have hq2 : q ≠ 2 := by omega
  have hq0 : (q : ZMod ℓ) ≠ 0 := prime_ne_zero ℓ q hne
  have h0 : (((-(q : ℤ)) : ℤ) : ZMod ℓ) ≠ 0 := by
    rw [Int.cast_neg, Int.cast_natCast]; exact neg_ne_zero.mpr hq0
  have hl0 : (ℓ : ZMod q) ≠ 0 := prime_ne_zero q ℓ hne.symm
  have e1 : (-(q : ZMod ℓ)) = (((-(q : ℤ)) : ℤ) : ZMod ℓ) := by
    rw [Int.cast_neg, Int.cast_natCast]
  rw [e1, ← legendreSym.eq_one_iff ℓ h0, ← legendreSym.eq_one_iff' q hl0,
    show (-(q : ℤ)) = -1 * (q : ℤ) by ring, legendreSym.mul, legendreSym.at_neg_one hℓ2]
  have hodd := (Fact.out : ℓ.Prime).eq_one_or_self_of_dvd 2
  rcases (show ℓ % 4 = 1 ∨ ℓ % 4 = 3 by
      have : ℓ % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out)).mpr hℓ2
      omega) with h | h
  · rw [χ₄_nat_one_mod_four h, one_mul, legendreSym.quadratic_reciprocity_one_mod_four h hq2]
  · rw [χ₄_nat_three_mod_four h, legendreSym.quadratic_reciprocity_three_mod_four h hq4,
      neg_one_mul]

theorem isSquare_natCast_zmod3 (ℓ : ℕ) : IsSquare (ℓ : ZMod 3) ↔ ℓ % 3 ≠ 2 := by
  rw [← ZMod.natCast_mod ℓ 3]
  have : ℓ % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases (ℓ % 3) <;> decide

theorem isSquare_natCast_zmod7 (ℓ : ℕ) :
    IsSquare (ℓ : ZMod 7) ↔ ¬ (ℓ % 7 = 3 ∨ ℓ % 7 = 5 ∨ ℓ % 7 = 6) := by
  rw [← ZMod.natCast_mod ℓ 7]
  have : ℓ % 7 < 7 := Nat.mod_lt _ (by norm_num)
  interval_cases (ℓ % 7) <;> decide

/-- **−1** [Lean]: for every prime ℓ at which −1 is a non-residue, every n ≡ 1 (mod 24) with
n ≡ −1 (mod ℓ) satisfies `ES n` (witness `(2, 1, 2ℓ, 2ℓ+1)`). -/
theorem ES_neg_one {ℓ n : ℕ} (hℓ : ℓ.Prime) (hnr : ¬ IsSquare (-1 : ZMod ℓ))
    (hn : n % 24 = 1) (hnℓ : (n + 1) % ℓ = 0) : ES n := by
  have := Fact.mk hℓ
  have h4 : ℓ % 4 = 3 := by
    by_contra h; exact hnr (ZMod.exists_sq_eq_neg_one_iff.mpr h)
  exact (ES_neg_one_of_mod hℓ h4 hn hnℓ).2

/-- **−2** [Lean]: for every prime ℓ at which −2 is a non-residue, every n ≡ 1 (mod 24) with
n ≡ −2 (mod ℓ) satisfies `ES n` (witness `(1, 1, ℓ, 2)` or `(1, 1, 3ℓ, 2)`). -/
theorem ES_neg_two {ℓ n : ℕ} (hℓ : ℓ.Prime) (hnr : ¬ IsSquare (-2 : ZMod ℓ))
    (hn : n % 24 = 1) (hnℓ : (n + 2) % ℓ = 0) : ES n := by
  have hℓ2 : ℓ ≠ 2 := by rintro rfl; exact hnr ⟨0, rfl⟩
  have := Fact.mk hℓ
  have hodd : ℓ % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hℓ).mpr hℓ2
  have h8 : ¬ (ℓ % 8 = 1 ∨ ℓ % 8 = 3) := fun h => hnr ((ZMod.exists_sq_eq_neg_two_iff hℓ2).mpr h)
  rcases (show ℓ % 8 = 5 ∨ ℓ % 8 = 7 by omega) with h | h
  · exact (ES_neg_two_of_mod5 hℓ h hn hnℓ).2
  · exact (ES_neg_two_of_mod7 hℓ h hn hnℓ).2

/-- **−3** [Lean]: for every prime ℓ at which −3 is a non-residue, every n ≡ 1 (mod 24) with
n ≡ −3 (mod ℓ) satisfies `ES n` (witness `(2, 1, ℓ, 3)`). -/
theorem ES_neg_three {ℓ n : ℕ} (hℓ : ℓ.Prime) (hnr : ¬ IsSquare (-3 : ZMod ℓ))
    (hn : n % 24 = 1) (hnℓ : (n + 3) % ℓ = 0) : ES n := by
  have hℓ2 : ℓ ≠ 2 := by rintro rfl; exact hnr ⟨1, rfl⟩
  have hℓ3 : ℓ ≠ 3 := by rintro rfl; exact hnr ⟨0, rfl⟩
  have := Fact.mk hℓ
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have key := isSquare_neg_prime_iff (q := 3) hℓ2 (by norm_num) hℓ3
  rw [isSquare_natCast_zmod3] at key
  have h3 : ℓ % 3 = 2 := by
    by_contra h; exact hnr (by simpa using key.mpr h)
  exact (ES_neg_three_of_mod hℓ hℓ2 h3 hn hnℓ).2

/-- **−7** [Lean]: for every prime ℓ at which −7 is a non-residue, every n ≡ 1 (mod 24) with
n ≡ −7 (mod ℓ) satisfies `ES n` (witness `(2, 1, ℓ, 7)`, `(2, 1, 2ℓ, 7)` or `(2, 2, ℓ, 7)`). -/
theorem ES_neg_seven {ℓ n : ℕ} (hℓ : ℓ.Prime) (hnr : ¬ IsSquare (-7 : ZMod ℓ))
    (hn : n % 24 = 1) (hnℓ : (n + 7) % ℓ = 0) : ES n := by
  have hℓ2 : ℓ ≠ 2 := by rintro rfl; exact hnr ⟨1, rfl⟩
  have hℓ7 : ℓ ≠ 7 := by rintro rfl; exact hnr ⟨0, rfl⟩
  have := Fact.mk hℓ
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have key := isSquare_neg_prime_iff (q := 7) hℓ2 (by norm_num) hℓ7
  rw [isSquare_natCast_zmod7] at key
  have h7 : ℓ % 7 = 3 ∨ ℓ % 7 = 5 ∨ ℓ % 7 = 6 := by
    by_contra h; exact hnr (by simpa using key.mpr h)
  rcases h7 with h | h | h
  · exact (ES_neg_seven_of_mod3 hℓ h hn hnℓ).2
  · exact (ES_neg_seven_of_mod5 hℓ h hn hnℓ).2
  · exact (ES_neg_seven_of_mod6 hℓ h hn hnℓ).2

end NonRes

end ErdosStrausOptimality.GFamily
