import Xi5.TwoHard

/-!
# 3, 5 and 13 are hard at every prime ℓ outside a short list (brief 36)

`Xi5/TwoHard.lean` (brief 32) shows that for every prime ℓ ≥ 7 the points ξ_ℓ(2), ξ_ℓ(2⁻¹) (2 or
2⁻¹ at ℓ, 1 at every other prime) lie in no type-ab family class (II1; I4; I2 with ℓ ∤ f), hence
in no witness class. Here the same is done for τ = 3, 5 and 13.

**Steps.**

1. `abL_shape` (TwoHard) reduces a type-ab class at ℓ through ξ_ℓ(τ) or ξ_ℓ(τ⁻¹) to a solution of
   (★) 4μk·abc = μa + μc + ab + τbc with a + τc = μZ and Z = ℓ^t, t ≥ 1.
2. `star_bounds13` (this file) generalises ABAll's `star_bounds` from τ ≤ 7 to τ ≤ 13: μ ≤ 7,
   k ≤ 4, min(a, c) ≤ 4; `b_bound` then gives b ≤ μ(1 + 2a) or b ≤ μ(1 + c + cτ).
3. `starZCheck τ Zs`, evaluated by `decide +kernel`, checks that every solution of (★) with
   μ ∣ a + τc has Z = (a + τc)/μ in an explicit list `Zs`:
   * τ = 3:  Z ∈ {2, 5, 7, 10};
   * τ = 5:  Z ∈ {2, 3, 6, 7, 8, 12};
   * τ = 13: Z ∈ {2, 5, 7, 8, 10, 14, 15, 18, 20, 28, 30, 40, 56}.
   Each listed Z does occur (`star_sols3`, `star_sols5`, `star_sols13` give the solutions).
4. `exCheck 128 Zs E` (also `decide +kernel`) checks that every prime ℓ with a power ℓ^t (t ≥ 1) in
   `Zs` lies in `E`. The prime powers in the lists are 2, 5, 7 (τ = 3); 2, 3, 7, 8 (τ = 5);
   2, 5, 7, 8 (τ = 13). So the exceptional primes, where the argument does not apply, are
   * τ = 3: ℓ ∈ {2, 3, 5, 7}  (3 ∣ τ; 5, 7 from Z = 5, 7);
   * τ = 5: ℓ ∈ {2, 3, 5, 7}  (5 ∣ τ; 3, 7 from Z = 3, 7);
   * τ = 13: ℓ ∈ {2, 5, 7, 13} (13 ∣ τ; 5, 7 from Z = 5, 7). ℓ = 3 is *not* exceptional.
   (ℓ = 2 is excluded throughout because the reduction needs ℓ ∤ 4.)

**Results.** For every prime ℓ outside the exceptional list, and every modulus:
* `three_not_in_abL`, `three_inv_not_in_abL`, `five_…`, `thirteen_…`: no type-ab family class at ℓ
  contains a number agreeing with ξ_ℓ(τ) (resp. ξ_ℓ(τ⁻¹));
* `three_not_in_witness`, `three_inv_not_in_witness`, `five_…`, `thirteen_…`: no witness passes
  `witOK` on the class of such a number.
* The general form: `tau_not_in_abL`, `tau_not_in_witness` (any τ ≤ 13 whose two checks pass).

"Exceptional" means only that the reduction leaves a solution of (★) with Z a power of ℓ; it does
not show that ξ_ℓ(τ) lies in a witness class. As everywhere in `Xi5`, this is about the covering
method, not about the conjecture itself.
-/

namespace Xi5

/-! ## Step 2: the bounds for τ ≤ 13 -/

/-- The bounds of §3.3 for (★) with τ ≤ 13: μ ≤ 7, k ≤ 4, min(a, c) ≤ 4. -/
theorem star_bounds13 {τ a b c k μ : ℕ} (hτ : τ ≤ 13) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hk : 1 ≤ k) (hμ : 1 ≤ μ)
    (hE : 4 * μ * k * a * b * c = μ * a + μ * c + a * b + τ * b * c) :
    μ ≤ 7 ∧ k ≤ 4 ∧ (a ≤ 4 ∨ c ≤ 4) := by
  -- 4μkb·ac ≤ (2μ + 14b)·ac, so 4μkb ≤ 2μ + 14b
  have hac : 1 ≤ a * c := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hmain : 4 * μ * k * b ≤ 2 * μ + 14 * b := by
    have h1 : (4 * μ * k * b) * (a * c) ≤ (2 * μ + 14 * b) * (a * c) := by
      have e1 : (4 * μ * k * b) * (a * c) = μ * a + μ * c + a * b + τ * b * c := by
        rw [← hE]; ring
      rw [e1]
      have : μ * a ≤ μ * (a * c) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hc)
      have : μ * c ≤ μ * (a * c) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ ha)
      have : a * b * 1 ≤ a * b * c := Nat.mul_le_mul_left _ hc
      have : τ * b * c ≤ 13 * b * (a * c) := by
        have : τ * b * c ≤ 13 * b * c := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hτ)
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
    have : 4 * μ * 5 * b ≤ 4 * μ * k * b := by
      have := Nat.mul_le_mul_left (4 * μ) h; nlinarith
    nlinarith
  · by_contra h
    push Not at h
    -- a, c ≥ 5: the left side of (★) is too big
    have h3 : 5 * (μ * a + μ * c + a * b + τ * b * c) ≤ (2 * μ + 14 * b) * (a * c) := by
      have : μ * a * 5 ≤ μ * a * c := Nat.mul_le_mul_left _ h.2
      have : μ * c * 5 ≤ μ * c * a := Nat.mul_le_mul_left _ h.1
      have : a * b * 5 ≤ a * b * c := Nat.mul_le_mul_left _ h.2
      have : 5 * (τ * b * c) ≤ 13 * b * (a * c) := by
        have : τ * b * c ≤ 13 * b * c := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hτ)
        nlinarith
      nlinarith
    rw [← hE] at h3
    have : 5 * (4 * μ * k * b) ≤ 2 * μ + 14 * b := by
      have h4 : 5 * (4 * μ * k * b) * (a * c) ≤ (2 * μ + 14 * b) * (a * c) := by
        calc 5 * (4 * μ * k * b) * (a * c) = 5 * (4 * μ * k * a * b * c) := by ring
          _ ≤ _ := h3
      exact Nat.le_of_mul_le_mul_right h4 (by omega)
    have : μ * b * 1 ≤ μ * b * k := Nat.mul_le_mul_left _ hk
    have : μ * 1 ≤ μ * b := Nat.mul_le_mul_left _ hb
    have : b * 1 ≤ b * μ := Nat.mul_le_mul_left _ hμ
    nlinarith

/-! ## Step 3: the finite check, with the list of possible Z -/

/-- Case a small: c(4μkab − μ − τb) = μa + ab determines c; a solution with μ ∣ a + τc must have
(a + τc)/μ in `Zs`. -/
def starZA (τ μ k a b : ℕ) (Zs : List ℕ) : Bool :=
  !(decide (μ + τ * b < 4 * μ * k * a * b) &&
    Nat.beq ((μ * a + a * b) % (4 * μ * k * a * b - (μ + τ * b))) 0 &&
    Nat.beq ((a + τ * ((μ * a + a * b) / (4 * μ * k * a * b - (μ + τ * b)))) % μ) 0 &&
    !(Zs.contains ((a + τ * ((μ * a + a * b) / (4 * μ * k * a * b - (μ + τ * b)))) / μ)))

/-- Case c small: a(4μkbc − μ − b) = μc + τbc determines a; a solution with μ ∣ a + τc must have
(a + τc)/μ in `Zs`. -/
def starZC (τ μ k c b : ℕ) (Zs : List ℕ) : Bool :=
  !(decide (μ + b < 4 * μ * k * c * b) &&
    Nat.beq ((μ * c + τ * b * c) % (4 * μ * k * c * b - (μ + b))) 0 &&
    Nat.beq (((μ * c + τ * b * c) / (4 * μ * k * c * b - (μ + b)) + τ * c) % μ) 0 &&
    !(Zs.contains (((μ * c + τ * b * c) / (4 * μ * k * c * b - (μ + b)) + τ * c) / μ)))

/-- The whole check: 1 ≤ μ ≤ 7, 1 ≤ k ≤ 4, 1 ≤ x ≤ 4, and b up to the `b_bound` of each case. -/
def starZCheck (τ : ℕ) (Zs : List ℕ) : Bool :=
  allBelow 7 fun μ => allBelow 4 fun k => allBelow 4 fun x =>
    (allBelow ((μ + 1) * (1 + 2 * (x + 1))) fun b =>
      starZA τ (μ + 1) (k + 1) (x + 1) (b + 1) Zs) &&
    (allBelow ((μ + 1) * (1 + (x + 1) + (x + 1) * τ)) fun b =>
      starZC τ (μ + 1) (k + 1) (x + 1) (b + 1) Zs)

/-- **Every solution of (★) with τ ≤ 13 and a + τc = Zμ has Z in `Zs`**, if the check passes. -/
theorem star_Z_mem {τ : ℕ} {Zs : List ℕ} (hτ : τ ≤ 13) (hchk : starZCheck τ Zs = true)
    {a b c k μ Z : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hk : 1 ≤ k) (hμ : 1 ≤ μ)
    (hE : 4 * μ * k * a * b * c = μ * a + μ * c + a * b + τ * b * c)
    (hZ : a + τ * c = Z * μ) : Z ∈ Zs := by
  obtain ⟨hμ7, hk4, hsmall⟩ := star_bounds13 hτ ha hb hc hk hμ hE
  have hE' : (4 * (μ : ℤ) * k) * a * b * c = μ * a + μ * c + 1 * a * b + τ * b * c := by
    exact_mod_cast (by rw [hE]; ring : 4 * μ * k * a * b * c = μ * a + μ * c + 1 * a * b + τ * b * c)
  have spec : ∀ x, 1 ≤ x → x ≤ 4 →
      (∀ b', 1 ≤ b' → b' ≤ μ * (1 + 2 * x) → starZA τ μ k x b' Zs = true) ∧
      (∀ b', 1 ≤ b' → b' ≤ μ * (1 + x + x * τ) → starZC τ μ k x b' Zs = true) := by
    intro x hx1 hx4
    have h1 := allBelow_spec hchk (μ - 1) (by omega)
    have h2 := allBelow_spec h1 (k - 1) (by omega)
    have h3 := allBelow_spec h2 (x - 1) (by omega)
    rw [Nat.sub_add_cancel hμ, Nat.sub_add_cancel hk, Nat.sub_add_cancel hx1,
      Bool.and_eq_true] at h3
    refine ⟨fun b' hb1 hbB => ?_, fun b' hb1 hbB => ?_⟩
    · have := allBelow_spec h3.1 (b' - 1) (by omega)
      rwa [Nat.sub_add_cancel hb1] at this
    · have := allBelow_spec h3.2 (b' - 1) (by omega)
      rwa [Nat.sub_add_cancel hb1] at this
  have hmod : (a + τ * c) % μ = 0 := by rw [hZ]; simp
  have hdiv : (a + τ * c) / μ = Z := by rw [hZ]; exact Nat.mul_div_cancel Z (by omega)
  by_contra hnot
  have hnc : Zs.contains Z = false := by simpa using hnot
  rcases hsmall with ha4 | hc4
  · have hb' : (b : ℤ) ≤ μ + μ * a + μ * a * 1 := by
      refine b_bound (N := 4 * μ * k) (y := c) (l := τ) (by exact_mod_cast ha)
        (by exact_mod_cast hc) (by exact_mod_cast hb) (by exact_mod_cast hμ)
        (by norm_num) ?_
      linear_combination hE'
    have hbB : b ≤ μ * (1 + 2 * a) := by zify; linarith
    have hA := (spec a ha ha4).1 b hb hbB
    obtain ⟨s1, s2, s3⟩ := solve_lin (N := 4 * μ * k * a * b) (s := μ + τ * b)
      (n := μ * a + a * b) (y := c) (by positivity) (by linarith [hE])
    unfold starZA at hA
    rw [s3, show (μ * a + a * b) % (4 * μ * k * a * b - (μ + τ * b)) = 0 from s2, hmod, hdiv,
      hnc] at hA
    simp [decide_eq_true s1] at hA
  · have hb' : (b : ℤ) ≤ μ + μ * c + μ * c * τ := by
      refine b_bound (N := 4 * μ * k) (y := a) (l := 1) (by exact_mod_cast hc)
        (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hμ)
        (by positivity) ?_
      linear_combination hE'
    have hbB : b ≤ μ * (1 + c + c * τ) := by
      zify; nlinarith
    have hC := (spec c hc hc4).2 b hb hbB
    obtain ⟨s1, s2, s3⟩ := solve_lin (N := 4 * μ * k * c * b) (s := μ + b)
      (n := μ * c + τ * b * c) (y := a) (by positivity) (by linarith [hE])
    unfold starZC at hC
    rw [s3, show (μ * c + τ * b * c) % (4 * μ * k * c * b - (μ + b)) = 0 from s2, hmod, hdiv,
      hnc] at hC
    simp [decide_eq_true s1] at hC

/-! ## Step 4: from the list of Z to the exceptional primes -/

/-- A Boolean primality test by trial division (only the direction prime → true is used). -/
def primeB (ℓ : ℕ) : Bool :=
  decide (2 ≤ ℓ) && allBelow ℓ fun d => decide (d < 2) || !(Nat.beq (ℓ % d) 0)

theorem allBelow_of {n : ℕ} {p : ℕ → Bool} (h : ∀ i < n, p i = true) : allBelow n p = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : allBelow (n + 1) p = (p n && allBelow n p) := rfl
    rw [e, Bool.and_eq_true]
    exact ⟨h n (by omega), ih fun i hi => h i (by omega)⟩

theorem primeB_of_prime {ℓ : ℕ} (h : ℓ.Prime) : primeB ℓ = true := by
  unfold primeB
  rw [Bool.and_eq_true, decide_eq_true_iff]
  refine ⟨h.two_le, allBelow_of fun d hd => ?_⟩
  by_cases hd2 : d < 2
  · simp [hd2]
  · have hdvd : ¬ d ∣ ℓ := by
      intro hdl
      rcases h.eq_one_or_self_of_dvd d hdl with h1 | h1 <;> omega
    have : ℓ % d ≠ 0 := fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0)
    have hb : Nat.beq (ℓ % d) 0 = false := by
      cases h : Nat.beq (ℓ % d) 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h) this
    simp [hd2, hb]

/-- Every prime ℓ < B with a power ℓ^t (1 ≤ t ≤ 6) in `Zs` lies in `E`. -/
def exCheck (B : ℕ) (Zs E : List ℕ) : Bool :=
  allBelow B fun ℓ => allBelow 6 fun t =>
    !(Zs.contains (ℓ ^ (t + 1))) || E.contains ℓ || !(primeB ℓ)

/-- From the two checks: a prime outside `E` has no power ℓ^t, t ≥ 1, in `Zs`. -/
theorem not_pow_of_exCheck {Zs E : List ℕ} (hB : ∀ Z ∈ Zs, Z < 128)
    (hchk : exCheck 128 Zs E = true) {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ E) :
    ∀ Z ∈ Zs, ∀ t, 1 ≤ t → Z ≠ ℓ ^ t := by
  intro Z hZ t ht hZt
  have hZ128 := hB Z hZ
  have hℓ2 := hℓ.two_le
  have hℓZ : ℓ ≤ Z := by
    rw [hZt]; calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ ℓ ^ t := Nat.pow_le_pow_right (by omega) ht
  have ht6 : t ≤ 6 := by
    by_contra h
    have : 2 ^ 7 ≤ ℓ ^ t := calc
      2 ^ 7 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ ℓ ^ t := Nat.pow_le_pow_left hℓ2 t
    omega
  have h1 := allBelow_spec hchk ℓ (by omega)
  have h2 := allBelow_spec h1 (t - 1) (by omega)
  rw [Nat.sub_add_cancel ht, ← hZt, primeB_of_prime hℓ] at h2
  have hc : Zs.contains Z = true := by simpa using hZ
  have hEc : E.contains ℓ = false := by simpa using hE
  rw [hc, hEc] at h2
  simp at h2

/-! ## The general theorem for one τ -/

/-- The ab shape at ℓ for a target τ ≤ 13 whose checks pass, for ℓ ∤ 4τ not in `E`. -/
theorem abL_shape_tau {τ : ℕ} {Zs E : List ℕ} (hτ : τ ≤ 13) (hZs : starZCheck τ Zs = true)
    (hB : ∀ Z ∈ Zs, Z < 128) (hEx : exCheck 128 Zs E = true)
    {ℓ j Q a b e : ℕ} (hℓ : ℓ.Prime) (hℓ4 : ¬ ℓ ∣ 4) (hℓτ : ¬ ℓ ∣ τ) (hℓE : ℓ ∉ E)
    (ha : 0 < a) (hb : 0 < b)
    (he : 0 < e) (h1 : 4 * a * b = ℓ ^ j * Q) (hQ : ¬ ℓ ∣ Q) (h2 : Q ∣ e + 1)
    (hT : ℓ ^ j ∣ e + τ ∨ ℓ ^ j ∣ τ * e + 1) (h4 : e ∣ a + b) : False := by
  refine abL_shape hℓ hℓ4 hℓτ ?_ ha hb he h1 hQ h2 hT h4
  intro a b c k μ Z ha hb hc hk hμ hE hZ hℓZ ⟨t, hZt⟩
  have hmem := star_Z_mem hτ hZs ha hb hc hk hμ hE hZ
  have ht : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0, pow_zero] at hZt; rw [hZt] at hℓZ
      exact absurd (Nat.le_of_dvd one_pos hℓZ) (by have := hℓ.two_le; omega)
    · exact h0
  exact not_pow_of_exCheck hB hEx hℓ hℓE Z hmem t ht hZt

/-- Step 1 for a general target τ: a type-ab family class at ℓ, modulus ℓ^j·Q (ℓ ∤ Q), misses
every n with n ≡ 1 (mod Q) and the target τ or τ⁻¹ at ℓ, given the ab shape is impossible. -/
theorem abL_mem_false_of {inv : Bool} {τ ℓ j Q n : ℕ} (hℓ : ℓ.Prime)
    (hshape : ∀ {j Q a b e : ℕ}, 0 < a → 0 < b → 0 < e → 4 * a * b = ℓ ^ j * Q → ¬ ℓ ∣ Q →
      Q ∣ e + 1 → (ℓ ^ j ∣ e + τ ∨ ℓ ^ j ∣ τ * e + 1) → e ∣ a + b → False)
    (hQ : ¬ ℓ ∣ Q) (hnP : Tgt inv τ (ℓ ^ j) n) (hnQ : n ≡ 1 [MOD Q]) {F : Fam} (hF : F.Pos)
    (hab : F.IsABL ℓ) (hm : ℓ ^ j * Q = F.modulus) (hmem : F.Mem n) : False := by
  cases F with
  | II1 a b e =>
    obtain ⟨ha, hb, he⟩ := hF
    obtain ⟨h1, h2, -⟩ := hmem
    have hm' : ℓ ^ j * Q = 4 * a * b := hm
    have hQe : Q ∣ e + 1 := by
      have := tr (hnQ.add_right e) (dvd_refl Q) (dvd_trans ⟨ℓ ^ j, by rw [← hm']; ring⟩ h1)
      rwa [Nat.add_comm] at this
    exact hshape ha hb he hm'.symm hQ hQe (tgt_add hnP (dvd_trans ⟨Q, hm'.symm⟩ h1)) h2
  | I4 a b e =>
    obtain ⟨ha, hb, he⟩ := hF
    obtain ⟨h1, h2, -⟩ := hmem
    have hm' : ℓ ^ j * Q = 4 * a * b := hm
    have hQe : Q ∣ e + 1 := by
      have := tr ((hnQ.mul_left e).add_right 1) (dvd_refl Q)
        (dvd_trans ⟨ℓ ^ j, by rw [← hm']; ring⟩ h1)
      rwa [Nat.mul_one] at this
    exact hshape ha hb he hm'.symm hQ hQe (tgt_mul hnP (dvd_trans ⟨Q, hm'.symm⟩ h1)) h2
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
    exact hshape ha hb hf hm1 hQ1' hQ1 (tgt_add hnP (dvd_trans ⟨Q₁, hm1⟩ h1)) hfab
  | I1 _ _ _ => exact (hab : False).elim
  | I3 _ _ _ => exact (hab : False).elim
  | II2 _ _ _ => exact (hab : False).elim
  | II3 _ _ _ => exact (hab : False).elim

/-- The hypotheses of the general theorem for one target τ and one prime ℓ. -/
structure TauOK (τ ℓ : ℕ) (Zs E : List ℕ) : Prop where
  le13 : τ ≤ 13
  check : starZCheck τ Zs = true
  bound : ∀ Z ∈ Zs, Z < 128
  ex : exCheck 128 Zs E = true
  prime : ℓ.Prime
  not4 : ¬ ℓ ∣ 4
  notτ : ¬ ℓ ∣ τ
  notE : ℓ ∉ E

theorem TauOK.shape {τ ℓ : ℕ} {Zs E : List ℕ} (h : TauOK τ ℓ Zs E) {j Q a b e : ℕ} :
    0 < a → 0 < b → 0 < e → 4 * a * b = ℓ ^ j * Q → ¬ ℓ ∣ Q →
      Q ∣ e + 1 → (ℓ ^ j ∣ e + τ ∨ ℓ ^ j ∣ τ * e + 1) → e ∣ a + b → False :=
  fun ha hb he h1 hQ h2 hT h4 =>
    abL_shape_tau h.le13 h.check h.bound h.ex h.prime h.not4 h.notτ h.notE ha hb he h1 hQ h2 hT h4

theorem TauOK.not_mem {inv : Bool} {τ ℓ : ℕ} {Zs E : List ℕ} (h : TauOK τ ℓ Zs E) {F : Fam}
    (hF : F.Pos) (hab : F.IsABL ℓ) {n : ℕ}
    (hnP : Tgt inv τ (ℓ ^ F.modulus.factorization ℓ) n)
    (hnQ : n ≡ 1 [MOD F.modulus / ℓ ^ F.modulus.factorization ℓ]) : ¬ F.Mem n := by
  have hm := Fam.modulus_pos hF
  exact abL_mem_false_of h.prime h.shape (Nat.not_dvd_ordCompl h.prime hm.ne') hnP hnQ hF hab
    (Nat.ordProj_mul_ordCompl_eq_self _ ℓ)

/-- **General form, family classes**: ξ_ℓ(τ) lies in no type-ab family class at ℓ. -/
theorem tau_not_in_abL {τ ℓ : ℕ} {Zs E : List ℕ} (h : TauOK τ ℓ Zs E) (F : Fam) (hF : F.Pos)
    (hab : F.IsABL ℓ) (n : ℕ) (hn : AgreesL ℓ τ F.modulus n) : ¬ F.Mem n :=
  h.not_mem (inv := false) hF hab hn.1 hn.2

/-- **General form, family classes**: ξ_ℓ(τ⁻¹) lies in no type-ab family class at ℓ. -/
theorem tau_inv_not_in_abL {τ ℓ : ℕ} {Zs E : List ℕ} (h : TauOK τ ℓ Zs E) (F : Fam)
    (hF : F.Pos) (hab : F.IsABL ℓ) (n : ℕ) (hn : AgreesInvL ℓ τ F.modulus n) : ¬ F.Mem n :=
  h.not_mem (inv := true) hF hab hn.1 hn.2

/-- **General form, witnesses**: no witness passes `witOK` on the class of a number agreeing with
ξ_ℓ(τ) modulo M. -/
theorem tau_not_in_witness {τ ℓ : ℕ} {Zs E : List ℕ} (h : TauOK τ ℓ Zs E) {M n : ℕ}
    (hM : 0 < M) (hn : AgreesL ℓ τ M n) (w : Wit) : witOK (n % M) M w = false :=
  no_witness_of_II1_I4 (hn.coprime h.prime h.notτ)
    (fun a b e ha hb he hD => tau_not_in_abL h (Fam.II1 a b e) ⟨ha, hb, he⟩ trivial n
      (hn.of_dvd hM.ne' hD))
    (fun a b e ha hb he hD => tau_not_in_abL h (Fam.I4 a b e) ⟨ha, hb, he⟩ trivial n
      (hn.of_dvd hM.ne' hD)) w

/-- **General form, witnesses**, for ξ_ℓ(τ⁻¹). -/
theorem tau_inv_not_in_witness {τ ℓ : ℕ} {Zs E : List ℕ} (h : TauOK τ ℓ Zs E) {M n : ℕ}
    (hM : 0 < M) (hn : AgreesInvL ℓ τ M n) (w : Wit) : witOK (n % M) M w = false :=
  no_witness_of_II1_I4 hn.coprime
    (fun a b e ha hb he hD => tau_inv_not_in_abL h (Fam.II1 a b e) ⟨ha, hb, he⟩ trivial n
      (hn.of_dvd hM.ne' hD))
    (fun a b e ha hb he hD => tau_inv_not_in_abL h (Fam.I4 a b e) ⟨ha, hb, he⟩ trivial n
      (hn.of_dvd hM.ne' hD)) w

/-! ## The three targets -/

/-- The possible Z for τ = 3, 5, 13. -/
def Zs3 : List ℕ := [2, 5, 7, 10]
def Zs5 : List ℕ := [2, 3, 6, 7, 8, 12]
def Zs13 : List ℕ := [2, 5, 7, 8, 10, 14, 15, 18, 20, 28, 30, 40, 56]

/-- The primes with a power ℓ^t, t ≥ 1, in the lists. -/
def E3 : List ℕ := [2, 5, 7]
def E5 : List ℕ := [2, 3, 7]
def E13 : List ℕ := [2, 5, 7]

theorem starZCheck3 : starZCheck 3 Zs3 = true := by decide +kernel
theorem starZCheck5 : starZCheck 5 Zs5 = true := by decide +kernel
theorem starZCheck13 : starZCheck 13 Zs13 = true := by decide +kernel
theorem exCheck3 : exCheck 128 Zs3 E3 = true := by decide +kernel
theorem exCheck5 : exCheck 128 Zs5 E5 = true := by decide +kernel
theorem exCheck13 : exCheck 128 Zs13 E13 = true := by decide +kernel

/-- Each listed Z occurs: (μ, k, a, b, c) solves (★) with a + τc = Zμ. (So the lists are exact.) -/
def isSol (τ : ℕ) (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (μ, k, a, b, c, Z) := s
  Nat.beq (4 * μ * k * a * b * c) (μ * a + μ * c + a * b + τ * b * c) &&
    Nat.beq (a + τ * c) (Z * μ)

theorem star_sols3 : ([(2,1,1,1,1,2), (1,1,2,1,1,5), (1,1,1,3,2,7), (1,1,1,2,3,10)] :
    List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)).all (isSol 3) = true := by decide
theorem star_sols5 : ([(3,1,1,1,1,2), (2,1,1,2,1,3), (1,2,1,1,1,6), (1,1,2,3,1,7),
    (1,1,3,1,1,8), (1,1,2,1,2,12)] : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)).all (isSol 5) = true := by
  decide
theorem star_sols13 : ([(7,1,1,1,1,2), (3,1,2,1,1,5), (2,2,1,2,1,7), (2,1,3,1,1,8),
    (4,1,1,2,3,10), (1,4,1,1,1,14), (1,2,2,3,1,15), (1,1,5,3,1,18), (1,1,7,1,1,20),
    (1,2,2,1,2,28), (1,1,4,3,2,30), (2,1,2,1,6,40), (1,1,4,1,4,56)] :
    List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)).all (isSol 13) = true := by decide

theorem tauOK3 {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) : TauOK 3 ℓ Zs3 E3 :=
  ⟨by norm_num, starZCheck3, by decide, exCheck3, hℓ,
    fun h => by have := Nat.le_of_dvd (by norm_num) h; omega,
    fun h => by have := Nat.le_of_dvd (by norm_num) h; omega,
    by simp [E3]; omega⟩

theorem tauOK5 {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) : TauOK 5 ℓ Zs5 E5 :=
  ⟨by norm_num, starZCheck5, by decide, exCheck5, hℓ,
    fun h => by have := Nat.le_of_dvd (by norm_num) h; omega,
    fun h => by have := Nat.le_of_dvd (by norm_num) h; omega,
    by simp [E5]; omega⟩

theorem tauOK13 {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (h5 : ℓ ≠ 5) (h7 : ℓ ≠ 7) (h13 : ℓ ≠ 13) :
    TauOK 13 ℓ Zs13 E13 :=
  ⟨le_refl 13, starZCheck13, by decide, exCheck13, hℓ,
    fun h => h2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp
      (hℓ.dvd_of_dvd_pow (show ℓ ∣ 2 ^ 2 by norm_num; exact h))),
    fun h => h13 ((Nat.prime_dvd_prime_iff_eq hℓ (by norm_num)).mp h),
    by simp [E13]; omega⟩

/-! ### τ = 3: every prime ℓ ≥ 11 -/

/-- **3 is hard at every prime ℓ ≥ 11** (family classes). -/
theorem three_not_in_abL {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) (F : Fam) (hF : F.Pos)
    (hab : F.IsABL ℓ) (n : ℕ) (hn : AgreesL ℓ 3 F.modulus n) : ¬ F.Mem n :=
  tau_not_in_abL (tauOK3 hℓ h11) F hF hab n hn

theorem three_inv_not_in_abL {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) (F : Fam) (hF : F.Pos)
    (hab : F.IsABL ℓ) (n : ℕ) (hn : AgreesInvL ℓ 3 F.modulus n) : ¬ F.Mem n :=
  tau_inv_not_in_abL (tauOK3 hℓ h11) F hF hab n hn

/-- **3 is hard at every prime ℓ ≥ 11**: no witness passes `witOK` on the class of a number that
agrees with ξ_ℓ(3) modulo M. -/
theorem three_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) {M n : ℕ} (hM : 0 < M)
    (hn : AgreesL ℓ 3 M n) (w : Wit) : witOK (n % M) M w = false :=
  tau_not_in_witness (tauOK3 hℓ h11) hM hn w

theorem three_inv_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) {M n : ℕ} (hM : 0 < M)
    (hn : AgreesInvL ℓ 3 M n) (w : Wit) : witOK (n % M) M w = false :=
  tau_inv_not_in_witness (tauOK3 hℓ h11) hM hn w

/-! ### τ = 5: every prime ℓ ≥ 11 -/

theorem five_not_in_abL {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) (F : Fam) (hF : F.Pos)
    (hab : F.IsABL ℓ) (n : ℕ) (hn : AgreesL ℓ 5 F.modulus n) : ¬ F.Mem n :=
  tau_not_in_abL (tauOK5 hℓ h11) F hF hab n hn

theorem five_inv_not_in_abL {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) (F : Fam) (hF : F.Pos)
    (hab : F.IsABL ℓ) (n : ℕ) (hn : AgreesInvL ℓ 5 F.modulus n) : ¬ F.Mem n :=
  tau_inv_not_in_abL (tauOK5 hℓ h11) F hF hab n hn

/-- **5 is hard at every prime ℓ ≥ 11** (witnesses). -/
theorem five_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) {M n : ℕ} (hM : 0 < M)
    (hn : AgreesL ℓ 5 M n) (w : Wit) : witOK (n % M) M w = false :=
  tau_not_in_witness (tauOK5 hℓ h11) hM hn w

theorem five_inv_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) {M n : ℕ} (hM : 0 < M)
    (hn : AgreesInvL ℓ 5 M n) (w : Wit) : witOK (n % M) M w = false :=
  tau_inv_not_in_witness (tauOK5 hℓ h11) hM hn w

/-! ### τ = 13: every prime ℓ ∉ {2, 5, 7, 13} (ℓ = 3 included) -/

theorem thirteen_not_in_abL {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (h5 : ℓ ≠ 5) (h7 : ℓ ≠ 7)
    (h13 : ℓ ≠ 13) (F : Fam) (hF : F.Pos) (hab : F.IsABL ℓ) (n : ℕ)
    (hn : AgreesL ℓ 13 F.modulus n) : ¬ F.Mem n :=
  tau_not_in_abL (tauOK13 hℓ h2 h5 h7 h13) F hF hab n hn

theorem thirteen_inv_not_in_abL {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (h5 : ℓ ≠ 5) (h7 : ℓ ≠ 7)
    (h13 : ℓ ≠ 13) (F : Fam) (hF : F.Pos) (hab : F.IsABL ℓ) (n : ℕ)
    (hn : AgreesInvL ℓ 13 F.modulus n) : ¬ F.Mem n :=
  tau_inv_not_in_abL (tauOK13 hℓ h2 h5 h7 h13) F hF hab n hn

/-- **13 is hard at every prime ℓ ∉ {2, 5, 7, 13}** (witnesses). -/
theorem thirteen_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (h5 : ℓ ≠ 5) (h7 : ℓ ≠ 7)
    (h13 : ℓ ≠ 13) {M n : ℕ} (hM : 0 < M) (hn : AgreesL ℓ 13 M n) (w : Wit) :
    witOK (n % M) M w = false :=
  tau_not_in_witness (tauOK13 hℓ h2 h5 h7 h13) hM hn w

theorem thirteen_inv_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (h5 : ℓ ≠ 5)
    (h7 : ℓ ≠ 7) (h13 : ℓ ≠ 13) {M n : ℕ} (hM : 0 < M) (hn : AgreesInvL ℓ 13 M n) (w : Wit) :
    witOK (n % M) M w = false :=
  tau_inv_not_in_witness (tauOK13 hℓ h2 h5 h7 h13) hM hn w

end Xi5

#print axioms Xi5.three_not_in_witness
#print axioms Xi5.three_inv_not_in_witness
#print axioms Xi5.five_not_in_witness
#print axioms Xi5.five_inv_not_in_witness
#print axioms Xi5.thirteen_not_in_witness
#print axioms Xi5.thirteen_inv_not_in_witness
#print axioms Xi5.three_not_in_abL
#print axioms Xi5.five_not_in_abL
#print axioms Xi5.thirteen_not_in_abL
