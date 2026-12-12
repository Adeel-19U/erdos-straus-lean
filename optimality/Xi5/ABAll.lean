import Xi5.Reduce
import Mathlib.Tactic.LinearCombination

/-!
# Type ab at every level (brief 17)

`notes/xi5-all-levels.md` §3 (branch research-notes) proves on paper that ξ₅, ξ₇, ξ(5⁻¹) and
ξ(7⁻¹) lie in no family class of **type ab** (II1; I2 with 17 ∤ f; I4) at any power of 17.
This file proves it in Lean, for every level j = v₁₇(m) at once.

**The steps** (numbering of the note):

1. *Shape.* A type-ab class containing ξ(u) at level j gives a, b, e ≥ 1 with
   4ab = 17^j·Q, 17 ∤ Q, Q ∣ e + 1, e ∣ a + b and a target condition at 17:
   17^j ∣ e + τ (target τ) or 17^j ∣ τe + 1 (target τ⁻¹). (`ab_mem_shape`, as in `fam_II1`,
   `fam_I4`, `fam_I2` of `Xi5/Reduce.lean`.)
2. *Lemma 2.1 (drop the common power of 17).* With a = 17^α a₁, b = 17^β b₁, α ≤ β: α = β is
   impossible, and otherwise e ∣ a₁ + Z b₁ with Z = 17^(β−α), 17 ∣ Z, Z ∣ 17^j.
3. *Elimination of Z (★).* With e + 1 = 4a₁b₁k, c₁e = a₁ + Zb₁ and a₁ + τc₁ = μZ
   (resp. τa₁ + c₁ = μZ):  4μk·abc = μa + μc + ab + τbc  with 17μ ∣ a + τc
   (for the second target, after exchanging a₁ and c₁). (`ab_shape_all`)
4. *Bounds (§3.3).* Any solution of (★) with 1 ≤ τ ≤ 7 has μ ≤ 4, k ≤ 2, min(a, c) ≤ 2 and
   b ≤ 68; the larger of a, c is then determined by the others. (`star_bounds`, `b_bound`)
5. *Finite check.* `starCheck τ` runs over that finite set (1,088 parameter tuples, two cases
   each) and is evaluated by `decide +kernel` for every 1 ≤ τ ≤ 7. (`star_false`)

**Results.**
* `xi_not_in_ab`: for 1 ≤ τ ≤ 7, every type-ab family class (any modulus) misses ξ(τ);
* `xi_inv_not_in_ab`: the same for ξ(τ⁻¹) (`AgreesInv`);
* `xi5_not_in_ab`, `xi7_not_in_ab`, `xi5_inv_not_in_ab`, `xi7_inv_not_in_ab`: the four cases.

As everywhere in `Xi5`, this is about the covering method of Elsholtz–Tao (which family classes
can contain these profinite points), not about the Erdős–Straus conjecture itself.
-/

namespace Xi5

/-! ## The point ξ(τ⁻¹) and the type-ab families -/

/-- n agrees with ξ(τ⁻¹) modulo m: τn ≡ 1 modulo the 17-part of m, and n ≡ 1 modulo the rest. -/
def AgreesInv (τ m n : ℕ) : Prop :=
  τ * n ≡ 1 [MOD 17 ^ m.factorization 17] ∧ n ≡ 1 [MOD m / 17 ^ m.factorization 17]

/-- The family classes of type ab: II1, I4, and I2 with 17 ∤ f. -/
def Fam.IsAB : Fam → Prop
  | II1 _ _ _ => True
  | I4 _ _ _ => True
  | I2 _ _ f => ¬ 17 ∣ f
  | _ => False

/-! ## Step 5: the finite check -/

/-- Case a ≤ 2 of (★): c(4μkab − μ − τb) = μa + ab determines c; reject 17μ ∣ a + τc. -/
def starA (τ μ k a b : ℕ) : Bool :=
  !(decide (μ + τ * b < 4 * μ * k * a * b) &&
    Nat.beq ((μ * a + a * b) % (4 * μ * k * a * b - (μ + τ * b))) 0 &&
    Nat.beq ((a + τ * ((μ * a + a * b) / (4 * μ * k * a * b - (μ + τ * b)))) % (17 * μ)) 0)

/-- Case c ≤ 2 of (★): a(4μkbc − μ − b) = μc + τbc determines a; reject 17μ ∣ a + τc. -/
def starC (τ μ k c b : ℕ) : Bool :=
  !(decide (μ + b < 4 * μ * k * c * b) &&
    Nat.beq ((μ * c + τ * b * c) % (4 * μ * k * c * b - (μ + b))) 0 &&
    Nat.beq (((μ * c + τ * b * c) / (4 * μ * k * c * b - (μ + b)) + τ * c) % (17 * μ)) 0)

/-- The whole check: 1 ≤ μ ≤ 4, 1 ≤ k ≤ 2, 1 ≤ b ≤ 68, 1 ≤ x ≤ 2, both cases. -/
def starCheck (τ : ℕ) : Bool :=
  allBelow 4 fun μ => allBelow 2 fun k => allBelow 68 fun b => allBelow 2 fun x =>
    starA τ (μ + 1) (k + 1) (x + 1) (b + 1) && starC τ (μ + 1) (k + 1) (x + 1) (b + 1)

/-- The check passes for every target 1 ≤ τ ≤ 7 (in particular 5 and 7). -/
theorem starCheck_le7 : ∀ τ, 1 ≤ τ → τ ≤ 7 → starCheck τ = true := by
  intro τ h1 h7; interval_cases τ <;> decide +kernel

/-- From y·D' = n with D' = N − s > 0 read off: s < N, n % (N − s) = 0, n / (N − s) = y. -/
theorem solve_lin {N s n y : ℕ} (hn : 0 < n) (h : y * N = y * s + n) :
    s < N ∧ n % (N - s) = 0 ∧ n / (N - s) = y := by
  have hlt : s < N := by
    by_contra hc
    have : y * N ≤ y * s := Nat.mul_le_mul_left _ (by omega)
    omega
  have hD : n = (N - s) * y := by
    rw [Nat.sub_mul, Nat.mul_comm N y, Nat.mul_comm s y]; omega
  refine ⟨hlt, ?_, ?_⟩
  · rw [hD]; simp
  · rw [hD]; exact Nat.mul_div_cancel_left y (by omega)

/-! ## Step 4: the bounds -/

/-- The b-bound of §3.3: from N x b y = μx + μy + l'xb + lby with x, y, b, μ ≥ 1 and l' ≥ 0,
b ≤ μ + μx + μxl'. (Proof: with G = Nx − l, (Gy − l'x)(Gb − μ) = μx(G + l') and both factors
are positive.) -/
theorem b_bound {N x y b μ l l' : ℤ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hb : 1 ≤ b) (hμ : 1 ≤ μ)
    (hl' : 0 ≤ l')
    (hE : N * x * b * y = μ * x + μ * y + l' * x * b + l * b * y) :
    b ≤ μ + μ * x + μ * x * l' := by
  set G := N * x - l with hG
  -- y(Gb − μ) = x(μ + l'b)
  have h1 : y * (G * b - μ) = x * (μ + l' * b) := by rw [hG]; linear_combination hE
  have hG0 : 0 < G := by
    by_contra hc
    push Not at hc
    have : y * (G * b - μ) < 0 := by
      have : G * b - μ < 0 := by nlinarith
      nlinarith
    have : 0 < x * (μ + l' * b) := mul_pos (by linarith) (by nlinarith)
    linarith
  have hGb : 0 < G * b - μ := by
    by_contra hc
    push Not at hc
    have : y * (G * b - μ) ≤ 0 := by nlinarith
    have : 0 < x * (μ + l' * b) := mul_pos (by linarith) (by nlinarith)
    linarith
  -- (Gy − l'x)(Gb − μ) = μx(G + l')
  have h2 : (G * y - l' * x) * (G * b - μ) = μ * x * (G + l') := by
    linear_combination G * h1
  have hGy : 1 ≤ G * y - l' * x := by
    by_contra hc
    push Not at hc
    have : (G * y - l' * x) * (G * b - μ) ≤ 0 := by nlinarith
    have : 0 < μ * x * (G + l') := by positivity
    linarith
  have h3 : G * b - μ ≤ μ * x * (G + l') := by nlinarith
  -- G b ≤ μ + μxG + μxl' ≤ G(μ + μx + μxl')
  by_contra hc
  push Not at hc
  have hG1 : 0 ≤ G - 1 := by linarith
  have hx0 : 0 ≤ μ * x * l' := by positivity
  nlinarith [mul_pos hG0 (sub_pos.mpr hc), mul_nonneg hG1 (by linarith : (0:ℤ) ≤ μ),
    mul_nonneg hG1 hx0]

/-- The bounds of §3.3 for (★) with τ ≤ 7. -/
theorem star_bounds {τ a b c k μ : ℕ} (hτ : τ ≤ 7) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hk : 1 ≤ k) (hμ : 1 ≤ μ)
    (hE : 4 * μ * k * a * b * c = μ * a + μ * c + a * b + τ * b * c) :
    μ ≤ 4 ∧ k ≤ 2 ∧ (a ≤ 2 ∨ c ≤ 2) := by
  -- 4μkb·ac ≤ (2μ + (1 + τ)b)·ac, so 4μkb ≤ 2μ + 8b
  have hac : 1 ≤ a * c := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hmain : 4 * μ * k * b ≤ 2 * μ + 8 * b := by
    have h1 : (4 * μ * k * b) * (a * c) ≤ (2 * μ + 8 * b) * (a * c) := by
      have e1 : (4 * μ * k * b) * (a * c) = μ * a + μ * c + a * b + τ * b * c := by
        rw [← hE]; ring
      rw [e1]
      have : μ * a ≤ μ * (a * c) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hc)
      have : μ * c ≤ μ * (a * c) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ ha)
      have : a * b * 1 ≤ a * b * c := Nat.mul_le_mul_left _ hc
      have : τ * b * c ≤ 7 * b * (a * c) := by
        have : τ * b * c ≤ 7 * b * c := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hτ)
        nlinarith
      nlinarith
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    have : 4 * μ * b * 1 ≤ 4 * μ * b * k := Nat.mul_le_mul_left _ hk
    nlinarith
  · by_contra h
    push Not at h
    have : 4 * μ * 3 * b ≤ 4 * μ * k * b := by
      have := Nat.mul_le_mul_left (4 * μ) h; nlinarith
    nlinarith
  · by_contra h
    push Not at h
    -- a, c ≥ 3: the left side of (★) is too big
    have h3 : 3 * (μ * a + μ * c + a * b + τ * b * c) ≤ (2 * μ + 8 * b) * (a * c) := by
      have : μ * a * 3 ≤ μ * a * c := Nat.mul_le_mul_left _ h.2
      have : μ * c * 3 ≤ μ * c * a := Nat.mul_le_mul_left _ h.1
      have : a * b * 3 ≤ a * b * c := Nat.mul_le_mul_left _ h.2
      have : 3 * (τ * b * c) ≤ 7 * b * (a * c) := by
        have : τ * b * c ≤ 7 * b * c := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hτ)
        nlinarith
      nlinarith
    rw [← hE] at h3
    have : 3 * (4 * μ * k * b) ≤ 2 * μ + 8 * b := by
      have h4 : 3 * (4 * μ * k * b) * (a * c) ≤ (2 * μ + 8 * b) * (a * c) := by
        calc 3 * (4 * μ * k * b) * (a * c) = 3 * (4 * μ * k * a * b * c) := by ring
          _ ≤ _ := h3
      exact Nat.le_of_mul_le_mul_right h4 (by omega)
    have : μ * b * 1 ≤ μ * b * k := Nat.mul_le_mul_left _ hk
    have : μ * 1 ≤ μ * b := Nat.mul_le_mul_left _ hb
    have : b * 1 ≤ b * μ := Nat.mul_le_mul_left _ hμ
    nlinarith

/-- **(★) has no solution with 17μ ∣ a + τc**, for 1 ≤ τ ≤ 7 (so for τ = 5 and τ = 7). -/
theorem star_false {τ a b c k μ : ℕ} (hτ : 1 ≤ τ ∧ τ ≤ 7) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hμ : 1 ≤ μ)
    (hE : 4 * μ * k * a * b * c = μ * a + μ * c + a * b + τ * b * c)
    (hd : 17 * μ ∣ a + τ * c) : False := by
  have hτ7 : τ ≤ 7 := hτ.2
  obtain ⟨hμ4, hk2, hsmall⟩ := star_bounds hτ7 ha hb hc hk hμ hE
  have hchk : starCheck τ = true := starCheck_le7 τ hτ.1 hτ.2
  have hE' : (4 * (μ : ℤ) * k) * a * b * c = μ * a + μ * c + 1 * a * b + τ * b * c := by
    exact_mod_cast (by rw [hE]; ring : 4 * μ * k * a * b * c = μ * a + μ * c + 1 * a * b + τ * b * c)
  have spec : ∀ x, 1 ≤ x → x ≤ 2 → b ≤ 68 →
      starA τ μ k x b = true ∧ starC τ μ k x b = true := by
    intro x hx1 hx2 hb68
    have h1 := allBelow_spec hchk (μ - 1) (by omega)
    have h2 := allBelow_spec h1 (k - 1) (by omega)
    have h3 := allBelow_spec h2 (b - 1) (by omega)
    have h4 := allBelow_spec h3 (x - 1) (by omega)
    rw [Nat.sub_add_cancel hμ, Nat.sub_add_cancel hk, Nat.sub_add_cancel hx1,
      Nat.sub_add_cancel hb, Bool.and_eq_true] at h4
    exact h4
  rcases hsmall with ha2 | hc2
  · -- a ≤ 2: b ≤ μ + 2μa ≤ 20, and c is determined
    have hb' : (b : ℤ) ≤ μ + μ * a + μ * a * 1 := by
      refine b_bound (N := 4 * μ * k) (y := c) (l := τ) (by exact_mod_cast ha)
        (by exact_mod_cast hc) (by exact_mod_cast hb) (by exact_mod_cast hμ)
        (by norm_num) ?_
      linear_combination hE'
    have hb68 : b ≤ 68 := by
      have : (μ : ℤ) * a ≤ 4 * 2 := by
        apply mul_le_mul <;> norm_cast; omega
      zify; linarith
    have hA := (spec a ha ha2 hb68).1
    obtain ⟨s1, s2, s3⟩ := solve_lin (N := 4 * μ * k * a * b) (s := μ + τ * b)
      (n := μ * a + a * b) (y := c) (by positivity) (by linarith [hE])
    unfold starA at hA
    rw [s3, show (μ * a + a * b) % (4 * μ * k * a * b - (μ + τ * b)) = 0 from s2] at hA
    simp only [decide_eq_true s1, Bool.true_and, Nat.beq_refl] at hA
    have : (a + τ * c) % (17 * μ) = 0 := Nat.mod_eq_zero_of_dvd hd
    rw [this, Nat.beq_refl] at hA
    exact absurd hA (by decide)
  · -- c ≤ 2: b ≤ μ + μc + μcτ ≤ 68, and a is determined
    have hb' : (b : ℤ) ≤ μ + μ * c + μ * c * τ := by
      refine b_bound (N := 4 * μ * k) (y := a) (l := 1) (by exact_mod_cast hc)
        (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hμ)
        (by positivity) ?_
      linear_combination hE'
    have hb68 : b ≤ 68 := by
      have h1 : (μ : ℤ) * c ≤ 4 * 2 := by
        apply mul_le_mul <;> norm_cast; omega
      have h2 : (μ : ℤ) * c * τ ≤ 8 * 7 := by
        apply mul_le_mul h1 (by exact_mod_cast hτ7) (by positivity) (by norm_num)
      zify; linarith
    have hC := (spec c hc hc2 hb68).2
    obtain ⟨s1, s2, s3⟩ := solve_lin (N := 4 * μ * k * c * b) (s := μ + b)
      (n := μ * c + τ * b * c) (y := a) (by positivity) (by linarith [hE])
    unfold starC at hC
    rw [s3, show (μ * c + τ * b * c) % (4 * μ * k * c * b - (μ + b)) = 0 from s2] at hC
    simp only [decide_eq_true s1, Bool.true_and, Nat.beq_refl] at hC
    have : (a + τ * c) % (17 * μ) = 0 := Nat.mod_eq_zero_of_dvd hd
    rw [this, Nat.beq_refl] at hC
    exact absurd hC (by decide)

/-! ## Steps 2 and 3: Lemma 2.1 and the elimination of Z -/

/-- The ab shape at any level, for the targets τ (`17^j ∣ e + τ`) and τ⁻¹ (`17^j ∣ τe + 1`):
no a, b, e ≥ 1 with 4ab = 17^j·Q, 17 ∤ Q, Q ∣ e + 1 and e ∣ a + b. -/
theorem ab_shape_all {τ j Q a b e : ℕ} (hτ : 1 ≤ τ ∧ τ ≤ 7) (ha : 0 < a) (hb : 0 < b)
    (he : 0 < e) (h1 : 4 * a * b = 17 ^ j * Q) (hQ : ¬ 17 ∣ Q) (h2 : Q ∣ e + 1)
    (hT : 17 ^ j ∣ e + τ ∨ 17 ^ j ∣ τ * e + 1) (h4 : e ∣ a + b) : False := by
  have h17τ : ¬ 17 ∣ τ := fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  -- the 17-parts of a and b
  have main : ∀ α β a₁ b₁, α ≤ β → ¬ 17 ∣ a₁ → ¬ 17 ∣ b₁ → 0 < a₁ → 0 < b₁ →
      4 * (17 ^ α * a₁) * (17 ^ β * b₁) = 17 ^ j * Q → e ∣ 17 ^ α * a₁ + 17 ^ β * b₁ → False := by
    intro α β a₁ b₁ hαβ ha₁ hb₁ ha1 hb1 h1 h4
    have h17 : ¬ 17 ∣ 4 * a₁ * b₁ := by
      intro h
      rcases (Nat.Prime.dvd_mul prime17).mp h with h | h
      · rcases (Nat.Prime.dvd_mul prime17).mp h with h | h
        · exact absurd (Nat.le_of_dvd (by norm_num) h) (by norm_num)
        · exact ha₁ h
      · exact hb₁ h
    have hsplit : 17 ^ (α + β) * (4 * a₁ * b₁) = 17 ^ j * Q := by rw [← h1, pow_add]; ring
    obtain ⟨hαβj, hQ'⟩ := pow17_cancel h17 hQ hsplit
    subst hQ'
    obtain ⟨k, hk⟩ := h2
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h] at hk; omega
      · exact h
    -- e is prime to 17 when j ≥ 1
    have he17 : 1 ≤ j → ¬ 17 ∣ e := by
      intro hj h17e
      have h17P : 17 ∣ 17 ^ j := dvd_pow_self 17 (by omega)
      rcases hT with hT | hT
      · exact h17τ ((Nat.dvd_add_right h17e).mp (dvd_trans h17P hT))
      · have := (Nat.dvd_add_right (Dvd.dvd.mul_left h17e τ)).mp (dvd_trans h17P hT)
        omega
    -- e ∣ a₁ + 17^(β−α) b₁
    have hsum : 17 ^ α * a₁ + 17 ^ β * b₁ = 17 ^ α * (a₁ + 17 ^ (β - α) * b₁) := by
      rw [Nat.mul_add, ← Nat.mul_assoc, ← pow_add, Nat.add_sub_cancel' hαβ]
    have hcop : Nat.Coprime e (17 ^ α) := by
      rcases Nat.eq_zero_or_pos α with h0 | h0
      · rw [h0, pow_zero]; exact Nat.coprime_one_right e
      · exact Nat.Coprime.symm (coprime_pow17 (he17 (by omega)))
    rw [hsum] at h4
    have h4' : e ∣ a₁ + 17 ^ (β - α) * b₁ := hcop.dvd_of_dvd_mul_left h4
    obtain ⟨c₁, hc₁⟩ := h4'
    have hc1 : 1 ≤ c₁ := by
      rcases Nat.eq_zero_or_pos c₁ with h | h
      · rw [h] at hc₁; omega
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
    -- α < β: Z = 17^(β−α), 17 ∣ Z, Z ∣ 17^j
    set Z := 17 ^ (β - α) with hZ
    have h17Z : 17 ∣ Z := dvd_pow_self 17 (by omega)
    have hZP : Z ∣ 17 ^ j := Nat.pow_dvd_pow 17 (by omega)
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
      refine star_false (a := a₁) (b := b₁) (c := c₁) (k := k) (μ := μ) hτ (by omega)
        (by omega) hc1 hk1 hμ1 ?_ ?_
      · have : μ * (4 * a₁ * b₁ * k * c₁) = μ * (c₁ + a₁ + Z * b₁) := by rw [hE1]
        calc 4 * μ * k * a₁ * b₁ * c₁ = μ * (4 * a₁ * b₁ * k * c₁) := by ring
          _ = μ * c₁ + μ * a₁ + b₁ * (Z * μ) := by rw [this]; ring
          _ = _ := by rw [← hμ]; ring
      · rw [hμ, Nat.mul_comm 17 μ, Nat.mul_comm Z μ]
        exact Nat.mul_dvd_mul_left μ h17Z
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
      refine star_false (a := c₁) (b := b₁) (c := a₁) (k := k) (μ := μ) hτ hc1
        (by omega) (by omega) hk1 hμ1 ?_ ?_
      · have : μ * (4 * a₁ * b₁ * k * c₁) = μ * (c₁ + a₁ + Z * b₁) := by rw [hE1]
        calc 4 * μ * k * c₁ * b₁ * a₁ = μ * (4 * a₁ * b₁ * k * c₁) := by ring
          _ = μ * c₁ + μ * a₁ + b₁ * (Z * μ) := by rw [this]; ring
          _ = _ := by rw [← hμ]; ring
      · rw [hμ, Nat.mul_comm 17 μ, Nat.mul_comm Z μ]
        exact Nat.mul_dvd_mul_left μ h17Z
  obtain ⟨α, a₁, ha₁, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha.ne' 17 (by norm_num)
  obtain ⟨β, b₁, hb₁, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb.ne' 17 (by norm_num)
  have ha1 : 0 < a₁ := Nat.pos_of_ne_zero (by rintro rfl; simp at ha)
  have hb1 : 0 < b₁ := Nat.pos_of_ne_zero (by rintro rfl; simp at hb)
  rcases Nat.le_total α β with h | h
  · exact main α β a₁ b₁ h ha₁ hb₁ ha1 hb1 h1 h4
  · exact main β α b₁ a₁ h hb₁ ha₁ hb1 ha1 (by rw [← h1]; ring) (by rwa [Nat.add_comm])

/-! ## Step 1: from a type-ab family class to the shape -/

/-- The target at 17, in the two forms: n ≡ τ, or τn ≡ 1 (mod 17^j). -/
def Tgt (inv : Bool) (τ P n : ℕ) : Prop :=
  if inv then τ * n ≡ 1 [MOD P] else n ≡ τ [MOD P]

/-- From P ∣ n + e and the target: P ∣ e + τ (target τ) or P ∣ τe + 1 (target τ⁻¹). -/
theorem tgt_add {inv : Bool} {τ P n e : ℕ} (ht : Tgt inv τ P n) (h : P ∣ n + e) :
    P ∣ e + τ ∨ P ∣ τ * e + 1 := by
  cases inv
  · left
    have h' : n + e ≡ τ + e [MOD P] := Nat.ModEq.add_right e ht
    rw [Nat.add_comm e τ]; exact (h'.dvd_iff dvd_rfl).mp h
  · right
    have ht' : τ * n ≡ 1 [MOD P] := ht
    have h' : τ * (n + e) ≡ 1 + τ * e [MOD P] := by
      rw [Nat.mul_add]; exact Nat.ModEq.add_right _ ht'
    rw [Nat.add_comm]; exact (h'.dvd_iff dvd_rfl).mp (Dvd.dvd.mul_left h τ)

/-- From P ∣ en + 1 and the target: P ∣ τe + 1 (target τ) or P ∣ e + τ (target τ⁻¹). -/
theorem tgt_mul {inv : Bool} {τ P n e : ℕ} (ht : Tgt inv τ P n) (h : P ∣ e * n + 1) :
    P ∣ e + τ ∨ P ∣ τ * e + 1 := by
  cases inv
  · right
    have h' : e * n + 1 ≡ e * τ + 1 [MOD P] := Nat.ModEq.add_right 1 (Nat.ModEq.mul_left e ht)
    rw [Nat.mul_comm τ e]; exact (h'.dvd_iff dvd_rfl).mp h
  · left
    have ht' : τ * n ≡ 1 [MOD P] := ht
    have h' : τ * (e * n + 1) ≡ e * 1 + τ [MOD P] := by
      rw [show τ * (e * n + 1) = e * (τ * n) + τ by ring]
      exact Nat.ModEq.add_right τ (Nat.ModEq.mul_left e ht')
    rw [Nat.mul_one] at h'; exact (h'.dvd_iff dvd_rfl).mp (Dvd.dvd.mul_left h τ)

/-- A type-ab family class at level j (P = 17^j, rest Q) misses every n with n ≡ 1 (mod Q) and
the target at 17. -/
theorem ab_mem_false {inv : Bool} {τ j Q n : ℕ} (hτ : 1 ≤ τ ∧ τ ≤ 7) (hQ : ¬ 17 ∣ Q)
    (hnP : Tgt inv τ (17 ^ j) n) (hnQ : n ≡ 1 [MOD Q]) {F : Fam} (hF : F.Pos) (hab : F.IsAB)
    (hm : 17 ^ j * Q = F.modulus) (hmem : F.Mem n) : False := by
  cases F with
  | II1 a b e =>
    obtain ⟨ha, hb, he⟩ := hF
    obtain ⟨h1, h2, -⟩ := hmem
    have hm' : 17 ^ j * Q = 4 * a * b := hm
    have hQe : Q ∣ e + 1 := by
      have := tr (hnQ.add_right e) (dvd_refl Q) (dvd_trans ⟨17 ^ j, by rw [← hm']; ring⟩ h1)
      rwa [Nat.add_comm] at this
    exact ab_shape_all hτ ha hb he hm'.symm hQ hQe
      (tgt_add hnP (dvd_trans ⟨Q, hm'.symm⟩ h1)) h2
  | I4 a b e =>
    obtain ⟨ha, hb, he⟩ := hF
    obtain ⟨h1, h2, -⟩ := hmem
    have hm' : 17 ^ j * Q = 4 * a * b := hm
    have hQe : Q ∣ e + 1 := by
      have := tr ((hnQ.mul_left e).add_right 1) (dvd_refl Q)
        (dvd_trans ⟨17 ^ j, by rw [← hm']; ring⟩ h1)
      rwa [Nat.mul_one] at this
    exact ab_shape_all hτ ha hb he hm'.symm hQ hQe
      (tgt_mul hnP (dvd_trans ⟨Q, hm'.symm⟩ h1)) h2
  | I2 a b f =>
    obtain ⟨ha, hb, hf⟩ := hF
    obtain ⟨h1, h2, -⟩ := hmem
    have h17 : ¬ 17 ∣ f := hab
    have hm' : 17 ^ j * Q = 4 * a * b * f := hm
    have hfQ : f ∣ Q := (Nat.Coprime.symm (coprime_pow17 h17)).dvd_of_dvd_mul_left
      ⟨4 * a * b, by rw [hm']; ring⟩
    obtain ⟨Q₁, hQ₁⟩ := hfQ
    have hm1 : 4 * a * b = 17 ^ j * Q₁ := by
      have : f * (4 * a * b) = f * (17 ^ j * Q₁) := by rw [hQ₁] at hm'; linarith
      exact Nat.eq_of_mul_eq_mul_left hf this
    have hQ1 : Q₁ ∣ f + 1 := by
      have := tr (D := Q₁) (hnQ.add_right f) ⟨f, by rw [hQ₁]; ring⟩
        (dvd_trans ⟨17 ^ j, by rw [hm1]; ring⟩ h1)
      rwa [Nat.add_comm] at this
    have hfab : f ∣ a + b := by
      have := tr (D := f) ((hnQ.mul_left a).add_right b) ⟨Q₁, hQ₁⟩ h2
      rwa [Nat.mul_one] at this
    have hQ1' : ¬ 17 ∣ Q₁ := fun h => hQ (hQ₁ ▸ Dvd.dvd.mul_left h f)
    exact ab_shape_all hτ ha hb hf hm1 hQ1' hQ1 (tgt_add hnP (dvd_trans ⟨Q₁, hm1⟩ h1)) hfab
  | I1 _ _ _ => exact (hab : False).elim
  | I3 _ _ _ => exact (hab : False).elim
  | II2 _ _ _ => exact (hab : False).elim
  | II3 _ _ _ => exact (hab : False).elim

/-- The general form: the target given by `Tgt inv τ` modulo the 17-part of the modulus. -/
theorem ab_not_mem {inv : Bool} {τ : ℕ} (hτ : 1 ≤ τ ∧ τ ≤ 7) {F : Fam} (hF : F.Pos)
    (hab : F.IsAB) {n : ℕ}
    (hnP : Tgt inv τ (17 ^ F.modulus.factorization 17) n)
    (hnQ : n ≡ 1 [MOD F.modulus / 17 ^ F.modulus.factorization 17]) : ¬ F.Mem n := by
  have hm := Fam.modulus_pos hF
  have hPQ : 17 ^ F.modulus.factorization 17 * (F.modulus / 17 ^ F.modulus.factorization 17) =
      F.modulus := Nat.ordProj_mul_ordCompl_eq_self _ 17
  have hQ : ¬ 17 ∣ F.modulus / 17 ^ F.modulus.factorization 17 :=
    Nat.not_dvd_ordCompl prime17 hm.ne'
  exact ab_mem_false hτ hQ hnP hnQ hF hab hPQ

/-! ## The theorems -/

/-- **ξ(τ), 1 ≤ τ ≤ 7 (so ξ₅ and ξ₇), lies in no type-ab family class (II1; I4; I2 with 17 ∤ f), for any
modulus:** every n that agrees with ξ(τ) modulo the class's modulus is outside the class. -/
theorem xi_not_in_ab {τ : ℕ} (hτ : 1 ≤ τ ∧ τ ≤ 7) (F : Fam) (hF : F.Pos) (hab : F.IsAB)
    (n : ℕ) (hn : Agrees τ F.modulus n) : ¬ F.Mem n :=
  ab_not_mem (inv := false) hτ hF hab hn.1 hn.2

/-- **ξ(τ⁻¹), 1 ≤ τ ≤ 7, lies in no type-ab family class, for any modulus.** -/
theorem xi_inv_not_in_ab {τ : ℕ} (hτ : 1 ≤ τ ∧ τ ≤ 7) (F : Fam) (hF : F.Pos) (hab : F.IsAB)
    (n : ℕ) (hn : AgreesInv τ F.modulus n) : ¬ F.Mem n :=
  ab_not_mem (inv := true) hτ hF hab hn.1 hn.2

theorem xi5_not_in_ab (F : Fam) (hF : F.Pos) (hab : F.IsAB) (n : ℕ)
    (hn : Agrees 5 F.modulus n) : ¬ F.Mem n := xi_not_in_ab (by norm_num) F hF hab n hn

theorem xi7_not_in_ab (F : Fam) (hF : F.Pos) (hab : F.IsAB) (n : ℕ)
    (hn : Agrees 7 F.modulus n) : ¬ F.Mem n := xi_not_in_ab (by norm_num) F hF hab n hn

theorem xi5_inv_not_in_ab (F : Fam) (hF : F.Pos) (hab : F.IsAB) (n : ℕ)
    (hn : AgreesInv 5 F.modulus n) : ¬ F.Mem n := xi_inv_not_in_ab (by norm_num) F hF hab n hn

theorem xi7_inv_not_in_ab (F : Fam) (hF : F.Pos) (hab : F.IsAB) (n : ℕ)
    (hn : AgreesInv 7 F.modulus n) : ¬ F.Mem n := xi_inv_not_in_ab (by norm_num) F hF hab n hn

end Xi5

#print axioms Xi5.xi5_not_in_ab
#print axioms Xi5.xi7_not_in_ab
#print axioms Xi5.xi5_inv_not_in_ab
#print axioms Xi5.xi7_inv_not_in_ab
#print axioms Xi5.xi_not_in_ab
#print axioms Xi5.xi_inv_not_in_ab
