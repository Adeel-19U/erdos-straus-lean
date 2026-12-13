import Xi5.HardResidues

/-!
# Every τ is hard at every prime ℓ > τ(4τ + 1) (brief 45)

`Xi5/ThreeFiveHard.lean` (brief 36) and `Xi5/HardResidues.lean` (brief 39) decide, for each τ ≤ 13,
the possible values Z of the equation (★) by a finite `decide +kernel` check, which needs the
bounds of `star_bounds13` (τ ≤ 13 only). Here the bound is proved for **every** τ, by hand:

* `star_a_le`: every solution of (★) 4μk·abc = μa + μc + ab + τbc has a ≤ τ;
* `star_c_le`: c ≤ a(μ + b);
* `star_b_le`: if 2a ≤ c then b ≤ 3μ;
* `star_Z_le`: if a + τc = Zμ then **Z ≤ τ(4τ + 1)** (`tauBound τ`).

Since `abL_shape` (brief 32) only needs that no solution of (★) has Z a positive power of ℓ, every
prime ℓ > τ(4τ + 1) works (such an ℓ divides neither 4 nor τ). Results, for every τ ≥ 1 and every
prime ℓ > τ(4τ + 1):

* `tau_large_not_in_abL`, `tau_large_inv_not_in_abL`: ξ_ℓ(τ), ξ_ℓ(τ⁻¹) lie in no type-ab family
  class at ℓ (II1; I4; I2 with ℓ ∤ f);
* `tau_large_not_in_witness`, `tau_large_inv_not_in_witness`, and in brief 37's form
  `noWitnessAt_large`, `noWitnessAtInv_large`: no witness passes `witOK` on the class of a number
  agreeing with ξ_ℓ(τ) (resp. ξ_ℓ(τ⁻¹));
* brief 37's corollary for every τ: `tau_infinite_primes_no_small_witness` (for every X and Q > 0
  prime to ℓ, infinitely many primes p ≡ τ (mod ℓ), p ≡ 1 (mod Q) have no witness of modulus
  ≤ X), its `_modulus` form, the case Q = 1 (`…'`) and the inverse point
  (`tau_inv_infinite_primes_no_small_witness`, τp ≡ 1 mod ℓ).

The bound τ(4τ + 1) is not sharp: for τ ≤ 13 the exact exceptional lists (brief 39) end at 47, and
the computed data of brief 46 (τ ≤ 200) have largest exceptional ℓ about τ²/4. Below the bound
nothing is claimed here. As everywhere in `Xi5`, this is about the covering method (the size of
witnesses), not about the conjecture itself.
-/

namespace Xi5

/-! ## The bounds for (★), for every τ -/

/-- Every solution of (★) has a ≤ τ. -/
theorem star_a_le {τ a b c k μ : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hk : 1 ≤ k)
    (hμ : 1 ≤ μ) (hE : 4 * μ * k * a * b * c = μ * a + μ * c + a * b + τ * b * c) : a ≤ τ := by
  by_contra h
  push Not at h
  have hbc : 1 ≤ b * c := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have habc : 1 ≤ a * (b * c) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  -- τbc + bc ≤ abc
  have h1 : τ * (b * c) + b * c ≤ a * (b * c) := by
    have := Nat.mul_le_mul_right (b * c) (show τ + 1 ≤ a by omega)
    nlinarith
  have h2 : μ * a ≤ μ * (a * (b * c)) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hbc)
  have h3 : μ * c ≤ μ * (a * (b * c)) := by
    apply Nat.mul_le_mul_left
    calc c ≤ b * c := Nat.le_mul_of_pos_left _ hb
      _ ≤ a * (b * c) := Nat.le_mul_of_pos_left _ ha
  have h4 : a * b ≤ a * (b * c) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hc)
  have h5 : 4 * μ * (a * (b * c)) ≤ 4 * μ * k * a * b * c := by
    have := Nat.mul_le_mul_left (4 * μ * (a * (b * c))) hk
    calc 4 * μ * (a * (b * c)) = 4 * μ * (a * (b * c)) * 1 := by ring
      _ ≤ 4 * μ * (a * (b * c)) * k := this
      _ = 4 * μ * k * a * b * c := by ring
  have h6 : a * (b * c) ≤ μ * (a * (b * c)) := Nat.le_mul_of_pos_left _ hμ
  have e1 : τ * b * c = τ * (b * c) := by ring
  rw [e1] at hE
  linarith

/-- Every solution of (★) has c ≤ a(μ + b). -/
theorem star_c_le {τ a b c k μ : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hE : 4 * μ * k * a * b * c = μ * a + μ * c + a * b + τ * b * c) : c ≤ a * (μ + b) := by
  have key : c * (4 * μ * k * a * b) = c * (μ + τ * b) + a * (μ + b) := by
    rw [show c * (4 * μ * k * a * b) = 4 * μ * k * a * b * c by ring, hE]; ring
  have hpos : 1 ≤ a * (μ + b) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  -- 4μkab > μ + τb, so c·4μkab ≥ c(μ + τb) + c
  have hN : μ + τ * b + 1 ≤ 4 * μ * k * a * b := by
    by_contra h
    push Not at h
    have : c * (4 * μ * k * a * b) ≤ c * (μ + τ * b) := Nat.mul_le_mul_left _ (by omega)
    omega
  have : c * (μ + τ * b + 1) ≤ c * (4 * μ * k * a * b) := Nat.mul_le_mul_left _ hN
  have e : c * (μ + τ * b + 1) = c * (μ + τ * b) + c := by ring
  omega

/-- If 2a ≤ c, every solution of (★) has b ≤ 3μ. -/
theorem star_b_le {τ a b c k μ : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hE : 4 * μ * k * a * b * c = μ * a + μ * c + a * b + τ * b * c) (h2a : 2 * a ≤ c) :
    b ≤ 3 * μ := by
  have key : (b * c) * (4 * μ * k * a) = μ * a + μ * c + a * b + τ * (b * c) := by
    rw [show (b * c) * (4 * μ * k * a) = 4 * μ * k * a * b * c by ring, hE]; ring
  have hbc : 1 ≤ b * c := Nat.one_le_iff_ne_zero.mpr (by positivity)
  -- 4μka > τ
  have hτ : τ + 1 ≤ 4 * μ * k * a := by
    by_contra h
    push Not at h
    have : (b * c) * (4 * μ * k * a) ≤ (b * c) * τ := Nat.mul_le_mul_left _ (by omega)
    have : 1 ≤ μ * a + μ * c + a * b := by
      have : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    linarith
  -- so bc ≤ μa + μc + ab
  have h1 : (b * c) * (τ + 1) ≤ (b * c) * (4 * μ * k * a) := Nat.mul_le_mul_left _ hτ
  have e1 : (b * c) * (τ + 1) = τ * (b * c) + b * c := by ring
  have h2 : b * c ≤ μ * a + μ * c + a * b := by omega
  -- with 2ab ≤ bc and 2μa ≤ μc: bc ≤ 3μc
  have h3 : 2 * (a * b) ≤ b * c := by
    have := Nat.mul_le_mul_right b h2a; nlinarith
  have h4 : 2 * (μ * a) ≤ μ * c := by
    have := Nat.mul_le_mul_left μ h2a; nlinarith
  have h5 : b * c ≤ (3 * μ) * c := by nlinarith
  exact Nat.le_of_mul_le_mul_right h5 hc

/-- The bound τ(4τ + 1) for Z. -/
def tauBound (τ : ℕ) : ℕ := τ * (4 * τ + 1)

/-- **Every solution of (★) with a + τc = Zμ has Z ≤ τ(4τ + 1)**, for every τ. -/
theorem star_Z_le {τ a b c k μ Z : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hk : 1 ≤ k)
    (hμ : 1 ≤ μ) (hE : 4 * μ * k * a * b * c = μ * a + μ * c + a * b + τ * b * c)
    (hZ : a + τ * c = Z * μ) : Z ≤ tauBound τ := by
  unfold tauBound
  have haτ := star_a_le ha hb hc hk hμ hE
  have hZμ : Z ≤ Z * μ := Nat.le_mul_of_pos_right _ hμ
  rcases Nat.lt_or_ge c (2 * a) with h | h
  · -- c < 2a: Z ≤ Zμ = a + τc ≤ a(2τ + 1) ≤ τ(4τ + 1)
    have : τ * c ≤ τ * (2 * a) := Nat.mul_le_mul_left _ h.le
    have : τ * (2 * a) ≤ τ * (2 * τ) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  · -- 2a ≤ c: c ≤ a(μ + b) ≤ 4μa, so Zμ ≤ μ·a(4τ + 1)
    have hb3 := star_b_le ha hb hc hE h
    have hc' := star_c_le ha hb hE
    have h1 : c ≤ 4 * μ * a := by nlinarith
    have h2 : Z * μ ≤ (a * (4 * τ + 1)) * μ := by
      have : τ * c ≤ τ * (4 * μ * a) := Nat.mul_le_mul_left _ h1
      have : a ≤ a * μ := Nat.le_mul_of_pos_right _ hμ
      nlinarith
    have h3 : Z ≤ a * (4 * τ + 1) := Nat.le_of_mul_le_mul_right h2 hμ
    have : a * (4 * τ + 1) ≤ τ * (4 * τ + 1) := Nat.mul_le_mul_right _ haτ
    omega

theorem le_tauBound {τ : ℕ} (hτ : 1 ≤ τ) : 5 ≤ tauBound τ ∧ τ ≤ tauBound τ := by
  unfold tauBound; constructor <;> nlinarith

/-! ## The shape at a large prime -/

/-- A prime ℓ > τ(4τ + 1), τ ≥ 1, divides neither 4 nor τ. -/
theorem large_not_dvd {τ ℓ : ℕ} (hτ : 1 ≤ τ) (hB : tauBound τ < ℓ) : ¬ ℓ ∣ 4 ∧ ¬ ℓ ∣ τ := by
  obtain ⟨h5, hτB⟩ := le_tauBound hτ
  exact ⟨fun h => by have := Nat.le_of_dvd (by norm_num) h; omega,
    fun h => by have := Nat.le_of_dvd (by omega) h; omega⟩

/-- **The ab shape is impossible at every prime ℓ > τ(4τ + 1).** -/
theorem abL_shape_large {τ ℓ : ℕ} (hτ : 1 ≤ τ) (hℓ : ℓ.Prime) (hB : tauBound τ < ℓ)
    {j Q a b e : ℕ} (ha : 0 < a) (hb : 0 < b) (he : 0 < e) (h1 : 4 * a * b = ℓ ^ j * Q)
    (hQ : ¬ ℓ ∣ Q) (h2 : Q ∣ e + 1) (hT : ℓ ^ j ∣ e + τ ∨ ℓ ^ j ∣ τ * e + 1)
    (h4 : e ∣ a + b) : False := by
  obtain ⟨hℓ4, hℓτ⟩ := large_not_dvd hτ hB
  refine abL_shape hℓ hℓ4 hℓτ ?_ ha hb he h1 hQ h2 hT h4
  intro a b c k μ Z ha hb hc hk hμ hE hZ hℓZ _
  have hZ0 : 0 < Z := Nat.pos_of_ne_zero (by rintro rfl; simp at hZ; omega)
  have := Nat.le_of_dvd hZ0 hℓZ
  have := star_Z_le ha hb hc hk hμ hE hZ
  omega

/-! ## From the shape to family classes and witnesses (as in ThreeFiveHard, for every τ) -/

theorem large_not_mem {inv : Bool} {τ ℓ : ℕ} (hτ : 1 ≤ τ) (hℓ : ℓ.Prime) (hB : tauBound τ < ℓ)
    {F : Fam} (hF : F.Pos) (hab : F.IsABL ℓ) {n : ℕ}
    (hnP : Tgt inv τ (ℓ ^ F.modulus.factorization ℓ) n)
    (hnQ : n ≡ 1 [MOD F.modulus / ℓ ^ F.modulus.factorization ℓ]) : ¬ F.Mem n := by
  have hm := Fam.modulus_pos hF
  exact abL_mem_false_of hℓ (fun ha hb he h1 hQ h2 hT h4 =>
      abL_shape_large hτ hℓ hB ha hb he h1 hQ h2 hT h4)
    (Nat.not_dvd_ordCompl hℓ hm.ne') hnP hnQ hF hab (Nat.ordProj_mul_ordCompl_eq_self _ ℓ)

/-- **Every τ ≥ 1 is hard at every prime ℓ > τ(4τ + 1)** (family classes): ξ_ℓ(τ) lies in no
type-ab family class at ℓ. -/
theorem tau_large_not_in_abL {τ ℓ : ℕ} (hτ : 1 ≤ τ) (hℓ : ℓ.Prime) (hB : tauBound τ < ℓ)
    (F : Fam) (hF : F.Pos) (hab : F.IsABL ℓ) (n : ℕ) (hn : AgreesL ℓ τ F.modulus n) :
    ¬ F.Mem n :=
  large_not_mem (inv := false) hτ hℓ hB hF hab hn.1 hn.2

/-- The same for ξ_ℓ(τ⁻¹). -/
theorem tau_large_inv_not_in_abL {τ ℓ : ℕ} (hτ : 1 ≤ τ) (hℓ : ℓ.Prime) (hB : tauBound τ < ℓ)
    (F : Fam) (hF : F.Pos) (hab : F.IsABL ℓ) (n : ℕ) (hn : AgreesInvL ℓ τ F.modulus n) :
    ¬ F.Mem n :=
  large_not_mem (inv := true) hτ hℓ hB hF hab hn.1 hn.2

/-- **Every τ ≥ 1 is hard at every prime ℓ > τ(4τ + 1)**: no witness passes `witOK` on the class
of a number that agrees with ξ_ℓ(τ) modulo M. -/
theorem tau_large_not_in_witness {τ ℓ : ℕ} (hτ : 1 ≤ τ) (hℓ : ℓ.Prime) (hB : tauBound τ < ℓ)
    {M n : ℕ} (hM : 0 < M) (hn : AgreesL ℓ τ M n) (w : Wit) : witOK (n % M) M w = false :=
  no_witness_of_II1_I4 (hn.coprime hℓ (large_not_dvd hτ hB).2)
    (fun a b e ha hb he hD => tau_large_not_in_abL hτ hℓ hB (Fam.II1 a b e) ⟨ha, hb, he⟩ trivial
      n (hn.of_dvd hM.ne' hD))
    (fun a b e ha hb he hD => tau_large_not_in_abL hτ hℓ hB (Fam.I4 a b e) ⟨ha, hb, he⟩ trivial
      n (hn.of_dvd hM.ne' hD)) w

/-- The same for ξ_ℓ(τ⁻¹). -/
theorem tau_large_inv_not_in_witness {τ ℓ : ℕ} (hτ : 1 ≤ τ) (hℓ : ℓ.Prime)
    (hB : tauBound τ < ℓ) {M n : ℕ} (hM : 0 < M) (hn : AgreesInvL ℓ τ M n) (w : Wit) :
    witOK (n % M) M w = false :=
  no_witness_of_II1_I4 hn.coprime
    (fun a b e ha hb he hD => tau_large_inv_not_in_abL hτ hℓ hB (Fam.II1 a b e) ⟨ha, hb, he⟩
      trivial n (hn.of_dvd hM.ne' hD))
    (fun a b e ha hb he hD => tau_large_inv_not_in_abL hτ hℓ hB (Fam.I4 a b e) ⟨ha, hb, he⟩
      trivial n (hn.of_dvd hM.ne' hD)) w

/-- **ξ_ℓ(τ) lies in no witness class, for every τ ≥ 1 and every prime ℓ > τ(4τ + 1).** -/
theorem noWitnessAt_large {τ ℓ : ℕ} (hτ : 1 ≤ τ) (hℓ : ℓ.Prime) (hB : tauBound τ < ℓ) :
    NoWitnessAt ℓ τ :=
  fun _ _ hM hn w => tau_large_not_in_witness hτ hℓ hB hM hn w

/-- **ξ_ℓ(τ⁻¹) lies in no witness class, for every τ ≥ 1 and every prime ℓ > τ(4τ + 1).** -/
theorem noWitnessAtInv_large {τ ℓ : ℕ} (hτ : 1 ≤ τ) (hℓ : ℓ.Prime) (hB : tauBound τ < ℓ) :
    NoWitnessAtInv ℓ τ :=
  fun _ _ hM hn w => tau_large_inv_not_in_witness hτ hℓ hB hM hn w

/-- **Brief 45's headline: for every τ ≥ 1 and every prime ℓ > τ(4τ + 1), both ξ_ℓ(τ) and
ξ_ℓ(τ⁻¹) lie in no witness class.** -/
theorem tau_hard_large {τ ℓ : ℕ} (hτ : 1 ≤ τ) (hℓ : ℓ.Prime) (hB : tauBound τ < ℓ) :
    NoWitnessAt ℓ τ ∧ NoWitnessAtInv ℓ τ :=
  ⟨noWitnessAt_large hτ hℓ hB, noWitnessAtInv_large hτ hℓ hB⟩

/-! ## Brief 37's corollary for every τ -/

/-- **For every τ ≥ 1, every prime ℓ > τ(4τ + 1), every X and every Q > 0 prime to ℓ, infinitely
many primes p ≡ τ (mod ℓ), p ≡ 1 (mod Q) have no witness of modulus ≤ X.** -/
theorem tau_infinite_primes_no_small_witness {τ ℓ Q : ℕ} (hτ : 1 ≤ τ) (hℓ : ℓ.Prime)
    (hB : tauBound τ < ℓ) (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ τ [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  infinite_primes_no_small_witness hℓ (large_not_dvd hτ hB).2 hQ hQℓ
    (noWitnessAt_large hτ hℓ hB) X

/-- The same with the witness's modulus: every witness that passes for p has modulus > X. -/
theorem tau_infinite_primes_no_small_witness_modulus {τ ℓ Q : ℕ} (hτ : 1 ≤ τ) (hℓ : ℓ.Prime)
    (hB : tauBound τ < ℓ) (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ τ [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, witOK (p % M) M w = true → X < w.modulus}.Infinite :=
  infinite_primes_no_small_witness_modulus hℓ (large_not_dvd hτ hB).2 hQ hQℓ
    (noWitnessAt_large hτ hℓ hB) X

/-- **The case Q = 1: for every τ ≥ 1, every prime ℓ > τ(4τ + 1) and every X, infinitely many
primes p ≡ τ (mod ℓ) have no witness of modulus ≤ X.** -/
theorem tau_infinite_primes_no_small_witness' {τ ℓ : ℕ} (hτ : 1 ≤ τ) (hℓ : ℓ.Prime)
    (hB : tauBound τ < ℓ) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ τ [MOD ℓ] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  (tau_infinite_primes_no_small_witness hτ hℓ hB one_pos hℓ.not_dvd_one X).mono <| by
    rintro p ⟨hp, h1, -, h3⟩; exact ⟨hp, h1, h3⟩

/-- The inverse point: infinitely many primes p with τp ≡ 1 (mod ℓ), p ≡ 1 (mod Q) have no
witness of modulus ≤ X. -/
theorem tau_inv_infinite_primes_no_small_witness {τ ℓ Q : ℕ} (hτ : 1 ≤ τ) (hℓ : ℓ.Prime)
    (hB : tauBound τ < ℓ) (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ τ * p ≡ 1 [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  infinite_primes_no_small_witness_inv hℓ (large_not_dvd hτ hB).2 hQ hQℓ
    (noWitnessAtInv_large hτ hℓ hB) X

end Xi5

#print axioms Xi5.star_Z_le
#print axioms Xi5.tau_hard_large
#print axioms Xi5.tau_large_not_in_witness
#print axioms Xi5.tau_large_inv_not_in_witness
#print axioms Xi5.tau_infinite_primes_no_small_witness
#print axioms Xi5.tau_inv_infinite_primes_no_small_witness
