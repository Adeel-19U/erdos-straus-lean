import Xi5.ABAll
import ErdosStraus.Congruence

/-!
# 2 is hard at every prime ℓ ≥ 7 (brief 32)

For a prime ℓ, ξ_ℓ(τ) is the profinite point that is τ at ℓ and 1 at every other prime.
`Xi5/ABAll.lean` (brief 17) shows that ξ(τ) = ξ₁₇(τ), 1 ≤ τ ≤ 7, lies in no type-ab family class
(II1, I4, I2 with 17 ∤ f), at any modulus. Its reduction is written for ℓ = 17. Here the
reduction is redone for a general prime ℓ, and the finite check is done once for τ = 2, so that it
covers every ℓ ≥ 7 at once.

**Steps** (as in `ABAll.lean`, with 17 replaced by ℓ):

1. A type-ab class at ℓ (II1; I4; I2 with ℓ ∤ f) containing a point that agrees with ξ_ℓ(τ) or
   ξ_ℓ(τ⁻¹) gives a, b, e ≥ 1 with 4ab = ℓ^j·Q, ℓ ∤ Q, Q ∣ e + 1, e ∣ a + b and ℓ^j ∣ e + τ or
   ℓ^j ∣ τe + 1. (`abL_mem_false`)
2. Lemma 2.1: write a = ℓ^α a₁, b = ℓ^β b₁. α = β is impossible; otherwise, with Z = ℓ^|β−α|,
   e ∣ a₁ + Z b₁, ℓ ∣ Z.
3. Elimination of Z: a solution of (★) 4μk·abc = μa + μc + ab + τbc with a + τc = μZ, where Z
   is a power ℓ^t, t ≥ 1.
   (`abL_shape`, for any τ with ℓ ∤ τ and any ℓ ∤ 4, given that (★) has no such solution.)
4. For τ = 2 the bounds of §3.3 (`star_bounds`, `b_bound` of `ABAll.lean`, valid for τ ≤ 7)
   leave a finite set; `star2Check`, evaluated by `decide +kernel`, shows that every solution of
   (★) with τ = 2 and μ ∣ a + 2c has (a + 2c)/μ < 7. [The only solutions are (μ, k, a, b, c) =
   (1, 1, 1, 1, 2) and (1, 1, 1, 2, 1), with Z = 5 and 3.] Since Z ≥ ℓ ≥ 7, there is none.
   (`star2_false`)

**Results.**
* `two_not_in_abL`, `two_inv_not_in_abL`: for every prime ℓ ≥ 7 and every type-ab family class
  at ℓ (any modulus), no n agreeing with ξ_ℓ(2) (resp. ξ_ℓ(2⁻¹)) modulo the class's modulus is in
  the class;
* `two_not_in_witness`, `two_inv_not_in_witness`: for every prime ℓ ≥ 7 and every modulus
  M > 0, no witness passes `witOK` on the class of a number agreeing with ξ_ℓ(2) (resp.
  ξ_ℓ(2⁻¹)) modulo M (Type II witnesses are II1 classes, Type I witnesses are I4 classes).

As for the rest of `Xi5`, this is about the covering method (which classes can contain these
points), not about the conjecture itself.
-/

namespace Xi5

/-! ## The points ξ_ℓ(τ), ξ_ℓ(τ⁻¹) and the type-ab families at ℓ -/

/-- n agrees with ξ_ℓ(τ) modulo m: n ≡ τ modulo the ℓ-part of m, n ≡ 1 modulo the rest. -/
def AgreesL (ℓ τ m n : ℕ) : Prop :=
  n ≡ τ [MOD ℓ ^ m.factorization ℓ] ∧ n ≡ 1 [MOD m / ℓ ^ m.factorization ℓ]

/-- n agrees with ξ_ℓ(τ⁻¹) modulo m: τn ≡ 1 modulo the ℓ-part of m, n ≡ 1 modulo the rest. -/
def AgreesInvL (ℓ τ m n : ℕ) : Prop :=
  τ * n ≡ 1 [MOD ℓ ^ m.factorization ℓ] ∧ n ≡ 1 [MOD m / ℓ ^ m.factorization ℓ]

/-- The family classes of type ab at ℓ: II1, I4, and I2 with ℓ ∤ f. -/
def Fam.IsABL (ℓ : ℕ) : Fam → Prop
  | II1 _ _ _ => True
  | I4 _ _ _ => True
  | I2 _ _ f => ¬ ℓ ∣ f
  | _ => False

/-! ## Arithmetic helpers at a general prime -/

/-- ℓ^i·m = ℓ^k·n with ℓ ∤ m, n forces i = k and m = n. -/
theorem powL_cancel {ℓ i k m n : ℕ} (hℓ : 2 ≤ ℓ) (hm : ¬ ℓ ∣ m) (hn : ¬ ℓ ∣ n)
    (h : ℓ ^ i * m = ℓ ^ k * n) : i = k ∧ m = n := by
  have hpos : ∀ t, 0 < ℓ ^ t := fun t => pow_pos (by omega) t
  have key : ∀ {i k m n : ℕ}, ¬ ℓ ∣ m → i < k → ℓ ^ i * m = ℓ ^ k * n → False := by
    intro i k m n hm hik h
    have : ℓ ^ k = ℓ ^ i * ℓ ^ (k - i) := by rw [← pow_add]; congr 1; omega
    rw [this, mul_assoc] at h
    have h2 := Nat.eq_of_mul_eq_mul_left (hpos i) h
    rw [h2] at hm
    exact hm (Dvd.dvd.mul_right (dvd_pow_self ℓ (by omega)) n)
  rcases lt_trichotomy i k with hik | hik | hik
  · exact (key hm hik h).elim
  · subst hik; exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (hpos i) h⟩
  · exact (key hn hik h.symm).elim

/-- (ℓ^j·R).factorization ℓ = j for ℓ ∤ R (one copy; used by `ExcSmall` and `SmallPrimes`). -/
theorem factorization_powL_mul {ℓ j R : ℕ} (hℓ : ℓ.Prime) (hR : ¬ ℓ ∣ R) :
    (ℓ ^ j * R).factorization ℓ = j := by
  have hR0 : R ≠ 0 := by rintro rfl; exact hR (dvd_zero ℓ)
  rw [Nat.factorization_mul (pow_ne_zero _ hℓ.ne_zero) hR0, Finsupp.add_apply,
    hℓ.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hR]
  simp

theorem coprime_powL {ℓ j Q : ℕ} (hℓ : ℓ.Prime) (h : ¬ ℓ ∣ Q) : Nat.Coprime (ℓ ^ j) Q :=
  Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr h)

/-! ## Steps 2 and 3 at a general prime -/

/-- The ab shape at ℓ, for the targets τ (`ℓ^j ∣ e + τ`) and τ⁻¹ (`ℓ^j ∣ τe + 1`), given that (★)
has no solution with a + τc = μZ, Z a power of ℓ divisible by ℓ: no a, b, e ≥ 1 with 4ab = ℓ^j·Q, ℓ ∤ Q, Q ∣ e + 1 and
e ∣ a + b. -/
theorem abL_shape {ℓ τ j Q a b e : ℕ} (hℓ : ℓ.Prime) (hℓ4 : ¬ ℓ ∣ 4)
    (hℓτ : ¬ ℓ ∣ τ)
    (hstar : ∀ a b c k μ Z : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ k → 1 ≤ μ →
      4 * μ * k * a * b * c = μ * a + μ * c + a * b + τ * b * c → a + τ * c = Z * μ →
      ℓ ∣ Z → (∃ t, Z = ℓ ^ t) → False)
    (ha : 0 < a) (hb : 0 < b)
    (he : 0 < e) (h1 : 4 * a * b = ℓ ^ j * Q) (hQ : ¬ ℓ ∣ Q) (h2 : Q ∣ e + 1)
    (hT : ℓ ^ j ∣ e + τ ∨ ℓ ^ j ∣ τ * e + 1) (h4 : e ∣ a + b) : False := by
  have hℓ2 : 2 ≤ ℓ := hℓ.two_le
  have main : ∀ α β a₁ b₁, α ≤ β → ¬ ℓ ∣ a₁ → ¬ ℓ ∣ b₁ → 0 < a₁ → 0 < b₁ →
      4 * (ℓ ^ α * a₁) * (ℓ ^ β * b₁) = ℓ ^ j * Q → e ∣ ℓ ^ α * a₁ + ℓ ^ β * b₁ → False := by
    intro α β a₁ b₁ hαβ ha₁ hb₁ ha1 hb1 h1 h4
    have hℓ' : ¬ ℓ ∣ 4 * a₁ * b₁ := by
      intro h
      rcases (Nat.Prime.dvd_mul hℓ).mp h with h | h
      · rcases (Nat.Prime.dvd_mul hℓ).mp h with h | h
        · exact hℓ4 h
        · exact ha₁ h
      · exact hb₁ h
    have hsplit : ℓ ^ (α + β) * (4 * a₁ * b₁) = ℓ ^ j * Q := by rw [← h1, pow_add]; ring
    obtain ⟨hαβj, hQ'⟩ := powL_cancel hℓ2 hℓ' hQ hsplit
    subst hQ'
    obtain ⟨k, hk⟩ := h2
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h] at hk; omega
      · exact h
    -- e is prime to ℓ when j ≥ 1
    have heℓ : 1 ≤ j → ¬ ℓ ∣ e := by
      intro hj hℓe
      have hℓP : ℓ ∣ ℓ ^ j := dvd_pow_self ℓ (by omega)
      rcases hT with hT | hT
      · exact hℓτ ((Nat.dvd_add_right hℓe).mp (dvd_trans hℓP hT))
      · have := (Nat.dvd_add_right (Dvd.dvd.mul_left hℓe τ)).mp (dvd_trans hℓP hT)
        exact hℓ.one_lt.ne' (Nat.dvd_one.mp this)
    -- e ∣ a₁ + ℓ^(β−α) b₁
    have hsum : ℓ ^ α * a₁ + ℓ ^ β * b₁ = ℓ ^ α * (a₁ + ℓ ^ (β - α) * b₁) := by
      rw [Nat.mul_add, ← Nat.mul_assoc, ← pow_add, Nat.add_sub_cancel' hαβ]
    have hcop : Nat.Coprime e (ℓ ^ α) := by
      rcases Nat.eq_zero_or_pos α with h0 | h0
      · rw [h0, pow_zero]; exact Nat.coprime_one_right e
      · exact Nat.Coprime.symm (coprime_powL hℓ (heℓ (by omega)))
    rw [hsum] at h4
    have h4' : e ∣ a₁ + ℓ ^ (β - α) * b₁ := hcop.dvd_of_dvd_mul_left h4
    obtain ⟨c₁, hc₁⟩ := h4'
    have hc1 : 1 ≤ c₁ := by
      rcases Nat.eq_zero_or_pos c₁ with h | h
      · rw [h] at hc₁; have : 0 < ℓ ^ (β - α) * b₁ := by positivity
        omega
      · exact h
    rcases Nat.lt_or_ge α β with hlt | hge
    swap
    · -- α = β: e ≤ a₁ + b₁ < 4a₁b₁ − 1 ≤ e
      have hαeq : β - α = 0 := by omega
      rw [hαeq, pow_zero, Nat.one_mul] at hc₁
      have : e ≤ a₁ + b₁ := by rw [hc₁]; nlinarith
      have : a₁ * b₁ * 1 ≤ a₁ * b₁ * k := Nat.mul_le_mul_left _ hk1
      have : a₁ * 1 ≤ a₁ * b₁ := Nat.mul_le_mul_left _ hb1
      have : b₁ * 1 ≤ b₁ * a₁ := Nat.mul_le_mul_left _ ha1
      nlinarith
    -- α < β: Z = ℓ^(β−α), ℓ ∣ Z, Z ∣ ℓ^j
    set Z := ℓ ^ (β - α) with hZ
    have hℓZ : ℓ ∣ Z := dvd_pow_self ℓ (by omega)
    have hZP : Z ∣ ℓ ^ j := Nat.pow_dvd_pow ℓ (by omega)
    -- (e + 1)c₁ = 4a₁b₁k c₁ = c₁ + a₁ + Zb₁
    have hE1 : 4 * a₁ * b₁ * k * c₁ = c₁ + a₁ + Z * b₁ := by
      rw [← hk, Nat.add_mul, ← hc₁]; ring
    rcases hT with hT | hT
    · -- target τ: Z ∣ a₁ + τc₁
      have hZd : Z ∣ a₁ + τ * c₁ := by
        have h5 : Z ∣ c₁ * (e + τ) := Dvd.dvd.mul_left (dvd_trans hZP hT) c₁
        rw [show c₁ * (e + τ) = (a₁ + τ * c₁) + Z * b₁ by
          rw [Nat.mul_add, Nat.mul_comm c₁ e, ← hc₁]; ring] at h5
        exact (Nat.dvd_add_left (Dvd.intro b₁ rfl)).mp h5
      obtain ⟨μ, hμ⟩ := hZd
      have hμ1 : 1 ≤ μ := by
        rcases Nat.eq_zero_or_pos μ with h | h
        · rw [h] at hμ; omega
        · exact h
      refine hstar a₁ b₁ c₁ k μ Z (by omega) (by omega) hc1 hk1 hμ1 ?_ hμ hℓZ ⟨_, rfl⟩
      have : μ * (4 * a₁ * b₁ * k * c₁) = μ * (c₁ + a₁ + Z * b₁) := by rw [hE1]
      calc 4 * μ * k * a₁ * b₁ * c₁ = μ * (4 * a₁ * b₁ * k * c₁) := by ring
        _ = μ * c₁ + μ * a₁ + b₁ * (Z * μ) := by rw [this]; ring
        _ = _ := by rw [← hμ]; ring
    · -- target τ⁻¹: Z ∣ τa₁ + c₁; exchange a₁ and c₁
      have hZd : Z ∣ c₁ + τ * a₁ := by
        have h5 : Z ∣ c₁ * (τ * e + 1) := Dvd.dvd.mul_left (dvd_trans hZP hT) c₁
        rw [show c₁ * (τ * e + 1) = (c₁ + τ * a₁) + Z * (τ * b₁) by
          rw [Nat.mul_add, show c₁ * (τ * e) = τ * (c₁ * e) by ring, Nat.mul_comm c₁ e, ← hc₁];
          ring] at h5
        exact (Nat.dvd_add_left (Dvd.intro _ rfl)).mp h5
      obtain ⟨μ, hμ⟩ := hZd
      have hμ1 : 1 ≤ μ := by
        rcases Nat.eq_zero_or_pos μ with h | h
        · rw [h] at hμ; omega
        · exact h
      refine hstar c₁ b₁ a₁ k μ Z hc1 (by omega) (by omega) hk1 hμ1 ?_ hμ hℓZ ⟨_, rfl⟩
      have : μ * (4 * a₁ * b₁ * k * c₁) = μ * (c₁ + a₁ + Z * b₁) := by rw [hE1]
      calc 4 * μ * k * c₁ * b₁ * a₁ = μ * (4 * a₁ * b₁ * k * c₁) := by ring
        _ = μ * c₁ + μ * a₁ + b₁ * (Z * μ) := by rw [this]; ring
        _ = _ := by rw [← hμ]; ring
  obtain ⟨α, a₁, ha₁, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha.ne' ℓ hℓ.one_lt.ne'
  obtain ⟨β, b₁, hb₁, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb.ne' ℓ hℓ.one_lt.ne'
  have ha1 : 0 < a₁ := Nat.pos_of_ne_zero (by rintro rfl; simp at ha)
  have hb1 : 0 < b₁ := Nat.pos_of_ne_zero (by rintro rfl; simp at hb)
  rcases Nat.le_total α β with h | h
  · exact main α β a₁ b₁ h ha₁ hb₁ ha1 hb1 h1 h4
  · exact main β α b₁ a₁ h hb₁ ha₁ hb1 ha1 (by rw [← h1]; ring) (by rwa [Nat.add_comm])

/-! ## Step 4 for τ = 2: the finite check -/

/-- Case a ≤ 2 of (★) with τ = 2: c is determined; reject μ ∣ a + 2c with (a + 2c)/μ ≥ 7. -/
def star2A (μ k a b : ℕ) : Bool :=
  !(decide (μ + 2 * b < 4 * μ * k * a * b) &&
    Nat.beq ((μ * a + a * b) % (4 * μ * k * a * b - (μ + 2 * b))) 0 &&
    Nat.beq ((a + 2 * ((μ * a + a * b) / (4 * μ * k * a * b - (μ + 2 * b)))) % μ) 0 &&
    decide (7 * μ ≤ a + 2 * ((μ * a + a * b) / (4 * μ * k * a * b - (μ + 2 * b)))))

/-- Case c ≤ 2 of (★) with τ = 2: a is determined; reject μ ∣ a + 2c with (a + 2c)/μ ≥ 7. -/
def star2C (μ k c b : ℕ) : Bool :=
  !(decide (μ + b < 4 * μ * k * c * b) &&
    Nat.beq ((μ * c + 2 * b * c) % (4 * μ * k * c * b - (μ + b))) 0 &&
    Nat.beq (((μ * c + 2 * b * c) / (4 * μ * k * c * b - (μ + b)) + 2 * c) % μ) 0 &&
    decide (7 * μ ≤ (μ * c + 2 * b * c) / (4 * μ * k * c * b - (μ + b)) + 2 * c))

/-- The whole check: 1 ≤ μ ≤ 4, 1 ≤ k ≤ 2, 1 ≤ b ≤ 68, 1 ≤ x ≤ 2, both cases. -/
def star2Check : Bool :=
  allBelow 4 fun μ => allBelow 2 fun k => allBelow 68 fun b => allBelow 2 fun x =>
    star2A (μ + 1) (k + 1) (x + 1) (b + 1) && star2C (μ + 1) (k + 1) (x + 1) (b + 1)

theorem star2Check_true : star2Check = true := by decide +kernel

/-- **(★) with τ = 2 has no solution with a + 2c = μZ, Z ≥ 7.** -/
theorem star2_false {a b c k μ Z : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hμ : 1 ≤ μ)
    (hE : 4 * μ * k * a * b * c = μ * a + μ * c + a * b + 2 * b * c)
    (hZ : a + 2 * c = Z * μ) (hZ7 : 7 ≤ Z) : False := by
  obtain ⟨hμ4, hk2, hsmall⟩ := star_bounds (τ := 2) (by norm_num) ha hb hc hk hμ hE
  have hE' : (4 * (μ : ℤ) * k) * a * b * c = μ * a + μ * c + 1 * a * b + 2 * b * c := by
    exact_mod_cast (by rw [hE]; ring : 4 * μ * k * a * b * c = μ * a + μ * c + 1 * a * b + 2 * b * c)
  have spec : ∀ x, 1 ≤ x → x ≤ 2 → b ≤ 68 →
      star2A μ k x b = true ∧ star2C μ k x b = true := by
    intro x hx1 hx2 hb68
    have h1 := allBelow_spec star2Check_true (μ - 1) (by omega)
    have h2 := allBelow_spec h1 (k - 1) (by omega)
    have h3 := allBelow_spec h2 (b - 1) (by omega)
    have h4 := allBelow_spec h3 (x - 1) (by omega)
    rw [Nat.sub_add_cancel hμ, Nat.sub_add_cancel hk, Nat.sub_add_cancel hx1,
      Nat.sub_add_cancel hb, Bool.and_eq_true] at h4
    exact h4
  have hmod : (a + 2 * c) % μ = 0 := by rw [hZ]; simp
  have h7 : 7 * μ ≤ a + 2 * c := by rw [hZ]; exact Nat.mul_le_mul_right μ hZ7
  rcases hsmall with ha2 | hc2
  · have hb' : (b : ℤ) ≤ μ + μ * a + μ * a * 1 := by
      refine b_bound (N := 4 * μ * k) (y := c) (l := 2) (by exact_mod_cast ha)
        (by exact_mod_cast hc) (by exact_mod_cast hb) (by exact_mod_cast hμ)
        (by norm_num) ?_
      linear_combination hE'
    have hb68 : b ≤ 68 := by
      have : (μ : ℤ) * a ≤ 4 * 2 := by
        apply mul_le_mul <;> norm_cast; omega
      zify; linarith
    have hA := (spec a ha ha2 hb68).1
    obtain ⟨s1, s2, s3⟩ := solve_lin (N := 4 * μ * k * a * b) (s := μ + 2 * b)
      (n := μ * a + a * b) (y := c) (by positivity) (by linarith [hE])
    unfold star2A at hA
    rw [s3, show (μ * a + a * b) % (4 * μ * k * a * b - (μ + 2 * b)) = 0 from s2] at hA
    simp only [decide_eq_true s1, decide_eq_true h7, Bool.and_true,
      Nat.beq_refl, hmod] at hA
    exact absurd hA (by decide)
  · have hb' : (b : ℤ) ≤ μ + μ * c + μ * c * 2 := by
      refine b_bound (N := 4 * μ * k) (y := a) (l := 1) (by exact_mod_cast hc)
        (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hμ)
        (by positivity) ?_
      linear_combination hE'
    have hb68 : b ≤ 68 := by
      have h1 : (μ : ℤ) * c ≤ 4 * 2 := by
        apply mul_le_mul <;> norm_cast; omega
      zify; linarith
    have hC := (spec c hc hc2 hb68).2
    obtain ⟨s1, s2, s3⟩ := solve_lin (N := 4 * μ * k * c * b) (s := μ + b)
      (n := μ * c + 2 * b * c) (y := a) (by positivity) (by linarith [hE])
    unfold star2C at hC
    rw [s3, show (μ * c + 2 * b * c) % (4 * μ * k * c * b - (μ + b)) = 0 from s2] at hC
    simp only [decide_eq_true s1, decide_eq_true h7, Bool.and_true,
      Nat.beq_refl, hmod] at hC
    exact absurd hC (by decide)

/-- The ab shape at a prime ℓ ≥ 7 for τ = 2 (targets 2 and 2⁻¹). -/
theorem abL_shape_two {ℓ j Q a b e : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ) (ha : 0 < a) (hb : 0 < b)
    (he : 0 < e) (h1 : 4 * a * b = ℓ ^ j * Q) (hQ : ¬ ℓ ∣ Q) (h2 : Q ∣ e + 1)
    (hT : ℓ ^ j ∣ e + 2 ∨ ℓ ^ j ∣ 2 * e + 1) (h4 : e ∣ a + b) : False := by
  refine abL_shape hℓ (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)
    (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega) ?_ ha hb he h1 hQ h2 hT h4
  intro a b c k μ Z ha hb hc hk hμ hE hZ hℓZ _
  have hZ0 : 0 < Z := Nat.pos_of_ne_zero (by rintro rfl; omega)
  exact star2_false ha hb hc hk hμ hE hZ (le_trans h7 (Nat.le_of_dvd hZ0 hℓZ))

/-! ## Step 1: from a type-ab family class at ℓ to the shape -/

/-- The target at ℓ for τ = 2, in the two forms: n ≡ 2, or 2n ≡ 1 (mod ℓ^j). -/
def Tgt2 (inv : Bool) (P n : ℕ) : Prop :=
  if inv then 2 * n ≡ 1 [MOD P] else n ≡ 2 [MOD P]

theorem tgt2_add {inv : Bool} {P n e : ℕ} (ht : Tgt2 inv P n) (h : P ∣ n + e) :
    P ∣ e + 2 ∨ P ∣ 2 * e + 1 := tgt_add (inv := inv) (τ := 2) (by cases inv <;> exact ht) h

theorem tgt2_mul {inv : Bool} {P n e : ℕ} (ht : Tgt2 inv P n) (h : P ∣ e * n + 1) :
    P ∣ e + 2 ∨ P ∣ 2 * e + 1 := tgt_mul (inv := inv) (τ := 2) (by cases inv <;> exact ht) h

/-- A type-ab family class at ℓ, modulus ℓ^j·Q (ℓ ∤ Q), misses every n with n ≡ 1 (mod Q) and
the target 2 or 2⁻¹ at ℓ. -/
theorem abL_mem_false {inv : Bool} {ℓ j Q n : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ) (hQ : ¬ ℓ ∣ Q)
    (hnP : Tgt2 inv (ℓ ^ j) n) (hnQ : n ≡ 1 [MOD Q]) {F : Fam} (hF : F.Pos) (hab : F.IsABL ℓ)
    (hm : ℓ ^ j * Q = F.modulus) (hmem : F.Mem n) : False := by
  cases F with
  | II1 a b e =>
    obtain ⟨ha, hb, he⟩ := hF
    obtain ⟨h1, h2, -⟩ := hmem
    have hm' : ℓ ^ j * Q = 4 * a * b := hm
    have hQe : Q ∣ e + 1 := by
      have := tr (hnQ.add_right e) (dvd_refl Q) (dvd_trans ⟨ℓ ^ j, by rw [← hm']; ring⟩ h1)
      rwa [Nat.add_comm] at this
    exact abL_shape_two hℓ h7 ha hb he hm'.symm hQ hQe
      (tgt2_add hnP (dvd_trans ⟨Q, hm'.symm⟩ h1)) h2
  | I4 a b e =>
    obtain ⟨ha, hb, he⟩ := hF
    obtain ⟨h1, h2, -⟩ := hmem
    have hm' : ℓ ^ j * Q = 4 * a * b := hm
    have hQe : Q ∣ e + 1 := by
      have := tr ((hnQ.mul_left e).add_right 1) (dvd_refl Q)
        (dvd_trans ⟨ℓ ^ j, by rw [← hm']; ring⟩ h1)
      rwa [Nat.mul_one] at this
    exact abL_shape_two hℓ h7 ha hb he hm'.symm hQ hQe
      (tgt2_mul hnP (dvd_trans ⟨Q, hm'.symm⟩ h1)) h2
  | I2 a b f =>
    obtain ⟨ha, hb, hf⟩ := hF
    obtain ⟨h1, h2, -⟩ := hmem
    have hℓf : ¬ ℓ ∣ f := hab
    have hm' : ℓ ^ j * Q = 4 * a * b * f := hm
    have hfQ : f ∣ Q := (Nat.Coprime.symm (coprime_powL hℓ hℓf)).dvd_of_dvd_mul_left
      ⟨4 * a * b, by rw [hm']; ring⟩
    obtain ⟨Q₁, hQ₁⟩ := hfQ
    have hm1 : 4 * a * b = ℓ ^ j * Q₁ := by
      have : f * (4 * a * b) = f * (ℓ ^ j * Q₁) := by rw [hQ₁] at hm'; linarith
      exact Nat.eq_of_mul_eq_mul_left hf this
    have hQ1 : Q₁ ∣ f + 1 := by
      have := tr (D := Q₁) (hnQ.add_right f) ⟨f, by rw [hQ₁]; ring⟩
        (dvd_trans ⟨ℓ ^ j, by rw [hm1]; ring⟩ h1)
      rwa [Nat.add_comm] at this
    have hfab : f ∣ a + b := by
      have := tr (D := f) ((hnQ.mul_left a).add_right b) ⟨Q₁, hQ₁⟩ h2
      rwa [Nat.mul_one] at this
    have hQ1' : ¬ ℓ ∣ Q₁ := fun h => hQ (hQ₁ ▸ Dvd.dvd.mul_left h f)
    exact abL_shape_two hℓ h7 ha hb hf hm1 hQ1' hQ1 (tgt2_add hnP (dvd_trans ⟨Q₁, hm1⟩ h1)) hfab
  | I1 _ _ _ => exact (hab : False).elim
  | I3 _ _ _ => exact (hab : False).elim
  | II2 _ _ _ => exact (hab : False).elim
  | II3 _ _ _ => exact (hab : False).elim

/-- The general form: the target `Tgt2 inv` modulo the ℓ-part of the modulus. -/
theorem abL_not_mem {inv : Bool} {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ) {F : Fam} (hF : F.Pos)
    (hab : F.IsABL ℓ) {n : ℕ}
    (hnP : Tgt2 inv (ℓ ^ F.modulus.factorization ℓ) n)
    (hnQ : n ≡ 1 [MOD F.modulus / ℓ ^ F.modulus.factorization ℓ]) : ¬ F.Mem n := by
  have hm := Fam.modulus_pos hF
  have hPQ : ℓ ^ F.modulus.factorization ℓ * (F.modulus / ℓ ^ F.modulus.factorization ℓ) =
      F.modulus := Nat.ordProj_mul_ordCompl_eq_self _ ℓ
  have hQ : ¬ ℓ ∣ F.modulus / ℓ ^ F.modulus.factorization ℓ :=
    Nat.not_dvd_ordCompl hℓ hm.ne'
  exact abL_mem_false hℓ h7 hQ hnP hnQ hF hab hPQ

/-! ## The family-class theorems -/

/-- **ξ_ℓ(2) lies in no type-ab family class (II1; I4; I2 with ℓ ∤ f), for every prime ℓ ≥ 7
and any modulus.** -/
theorem two_not_in_abL {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ) (F : Fam) (hF : F.Pos)
    (hab : F.IsABL ℓ) (n : ℕ) (hn : AgreesL ℓ 2 F.modulus n) : ¬ F.Mem n :=
  abL_not_mem (inv := false) hℓ h7 hF hab hn.1 hn.2

/-- **ξ_ℓ(2⁻¹) lies in no type-ab family class, for every prime ℓ ≥ 7 and any modulus.** -/
theorem two_inv_not_in_abL {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ) (F : Fam) (hF : F.Pos)
    (hab : F.IsABL ℓ) (n : ℕ) (hn : AgreesInvL ℓ 2 F.modulus n) : ¬ F.Mem n :=
  abL_not_mem (inv := true) hℓ h7 hF hab hn.1 hn.2

/-! ## The witness theorems -/

theorem AgreesL.of_dvd {ℓ u D M n : ℕ} (hM : M ≠ 0) (h : AgreesL ℓ u M n) (hD : D ∣ M) :
    AgreesL ℓ u D n :=
  ⟨h.1.of_dvd (Nat.ordProj_dvd_ordProj_of_dvd hM hD ℓ),
    h.2.of_dvd (Nat.ordCompl_dvd_ordCompl_of_dvd hD ℓ)⟩

theorem AgreesInvL.of_dvd {ℓ u D M n : ℕ} (hM : M ≠ 0) (h : AgreesInvL ℓ u M n) (hD : D ∣ M) :
    AgreesInvL ℓ u D n :=
  ⟨h.1.of_dvd (Nat.ordProj_dvd_ordProj_of_dvd hM hD ℓ),
    h.2.of_dvd (Nat.ordCompl_dvd_ordCompl_of_dvd hD ℓ)⟩

theorem coprime_of_partsL {ℓ M n : ℕ} (h1 : Nat.Coprime n (ℓ ^ M.factorization ℓ))
    (h2 : n ≡ 1 [MOD M / ℓ ^ M.factorization ℓ]) : Nat.Coprime n M := by
  have h2' : Nat.Coprime n (M / ℓ ^ M.factorization ℓ) := by
    unfold Nat.Coprime; rw [h2.gcd_eq]; simp
  have := Nat.Coprime.mul_right h1 h2'
  rwa [Nat.ordProj_mul_ordCompl_eq_self] at this

theorem AgreesL.coprime {ℓ u M n : ℕ} (hℓ : ℓ.Prime) (hu : ¬ ℓ ∣ u) (h : AgreesL ℓ u M n) :
    Nat.Coprime n M := by
  refine coprime_of_partsL ?_ h.2
  unfold Nat.Coprime; rw [h.1.gcd_eq]
  exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hu).symm

theorem AgreesInvL.coprime {ℓ u M n : ℕ} (h : AgreesInvL ℓ u M n) : Nat.Coprime n M := by
  refine coprime_of_partsL ?_ h.2
  have h1 : Nat.Coprime (u * n) (ℓ ^ M.factorization ℓ) := by
    unfold Nat.Coprime; rw [h.1.gcd_eq]; simp
  exact Nat.Coprime.coprime_mul_left h1

/-- If every II1 and I4 class through a divisor of M misses n, and n is prime to M, then no
witness passes `witOK` on the class of n mod M. (As `no_witness_of`, with only the two families
that witnesses use.) -/
theorem no_witness_of_II1_I4 {M n : ℕ} (hcop : Nat.Coprime n M)
    (hII1 : ∀ a b e, 0 < a → 0 < b → 0 < e → 4 * a * b ∣ M → ¬ (Fam.II1 a b e).Mem n)
    (hI4 : ∀ a b e, 0 < a → 0 < b → 0 < e → 4 * a * b ∣ M → ¬ (Fam.I4 a b e).Mem n)
    (w : Wit) : witOK (n % M) M w = false := by
  have hunit : ∀ {g D}, D ∣ M → g ∣ D → g ∣ n → g = 1 := fun hD hgD hgn =>
    Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_right (dvd_trans hgD hD) hcop).symm hgn
  by_contra hw
  rw [Bool.not_eq_false] at hw
  obtain ⟨k, a, b, c⟩ := w
  simp only [witOK, Wit.modulus, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
  obtain ⟨⟨⟨⟨ha, hb⟩, hc⟩, hMd⟩, hw⟩ := hw
  split at hw <;> split at hMd
  · obtain ⟨hdiv, hm⟩ := by simpa using hw
    have hD : 4 * a * b ∣ M := Nat.dvd_of_mod_eq_zero hMd
    have h1 : 4 * a * b ∣ n + c := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, ← Nat.mod_mod_of_dvd n hD, ← Nat.add_mod]; exact hm
    have hco : Nat.Coprime c (4 * a * b) := by
      show Nat.gcd c (4 * a * b) = 1
      refine hunit hD (Nat.gcd_dvd_right _ _) ?_
      exact (Nat.dvd_add_left (Nat.gcd_dvd_left _ _)).mp (dvd_trans (Nat.gcd_dvd_right _ _) h1)
    exact hII1 a b c ha hb hc hD ⟨h1, Nat.dvd_of_mod_eq_zero hdiv, hco⟩
  · contradiction
  · contradiction
  · obtain ⟨-, hm⟩ := by simpa using hw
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
    exact hI4 a b e ha hb he0 hD' ⟨h2, ⟨c, by rw [he]; ring⟩, hco⟩

/-- **2 is hard at every prime ℓ ≥ 7: no Type I or Type II witness of the main project passes
`witOK` on the class of a number that agrees with ξ_ℓ(2) (2 at ℓ, 1 at every other prime)
modulo M, for any modulus M > 0.** -/
theorem two_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ) {M n : ℕ} (hM : 0 < M)
    (hn : AgreesL ℓ 2 M n) (w : Wit) : witOK (n % M) M w = false :=
  no_witness_of_II1_I4
    (hn.coprime hℓ fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)
    (fun a b e ha hb he hD => two_not_in_abL hℓ h7 (Fam.II1 a b e) ⟨ha, hb, he⟩ trivial n
      (hn.of_dvd hM.ne' hD))
    (fun a b e ha hb he hD => two_not_in_abL hℓ h7 (Fam.I4 a b e) ⟨ha, hb, he⟩ trivial n
      (hn.of_dvd hM.ne' hD)) w

/-- **The same for ξ_ℓ(2⁻¹)** (2n ≡ 1 at ℓ, 1 at every other prime). -/
theorem two_inv_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ) {M n : ℕ} (hM : 0 < M)
    (hn : AgreesInvL ℓ 2 M n) (w : Wit) : witOK (n % M) M w = false :=
  no_witness_of_II1_I4 hn.coprime
    (fun a b e ha hb he hD => two_inv_not_in_abL hℓ h7 (Fam.II1 a b e) ⟨ha, hb, he⟩ trivial n
      (hn.of_dvd hM.ne' hD))
    (fun a b e ha hb he hD => two_inv_not_in_abL hℓ h7 (Fam.I4 a b e) ⟨ha, hb, he⟩ trivial n
      (hn.of_dvd hM.ne' hD)) w

end Xi5

#print axioms Xi5.two_not_in_witness
#print axioms Xi5.two_inv_not_in_witness
#print axioms Xi5.two_not_in_abL
#print axioms Xi5.two_inv_not_in_abL
