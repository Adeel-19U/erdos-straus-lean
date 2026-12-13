import Xi5.TauGeneral

/-!
# The sharp bound for (★): Z ≤ (τ + 1)(3τ + 1)/4 (brief 59)

`Xi5/TauGeneral.lean` (brief 45) proves Z ≤ τ(4τ + 1) for every solution of

  (★) 4μk·abc = μa + μc + ab + τbc,  a + τc = Zμ.

Here the bound is made sharp. Put j = 4μka − τ and D = jb − μ; then j ≥ 1, D ≥ 1 and
c·D = a(μ + b) (`star_jD`). A case analysis (j ≤ μ; j > μ with μ ≥ 2; μ = 1 with j = 2 or j ≥ 3)
gives

* `star_sharp`: 4(a + τc) ≤ μ(τ + 1)(3τ + 1), so **4Z ≤ (τ + 1)(3τ + 1)** (`star_Z_sharp`).
  Equality holds for τ ≡ 3 (mod 4) at (μ, k, a, b, c) = (1, 1, s, 2, 3s), τ = 4s − 1
  (`star_sharp_attained`), so this is the true maximum of the Z-list for τ ≡ 3 (mod 4).
* `star_sharp_ne3`: if τ ≢ 3 (mod 4) then 4(a + τc) ≤ μ(τ + 2)(2τ + 1); equality for τ ≡ 2 (mod 4)
  at (1, 1, s, 1, 2s), τ = 4s − 2 (`star_sharp_ne3_attained`).

Consequence (`tau_hard_sharp`): for every τ ≥ 1 and every prime ℓ with 4ℓ > (τ + 1)(3τ + 1),
ξ_ℓ(τ) and ξ_ℓ(τ⁻¹) lie in no witness class. This replaces the threshold τ(4τ + 1) of
`tau_hard_large` by about 3τ²/4. The chain from (★) to witnesses is written once, for any
hypothesis `StarFree τ ℓ` (no solution of (★) has Z a positive power of ℓ), in `hard_of_starFree`.

The largest *prime power* in the Z-list is smaller, about τ²/4 (notes/sharp-bound.md, paper); that
bound is not formalised here. As everywhere in `Xi5`, this is about the covering method, not
about the conjecture.
-/

namespace Xi5

/-! ## The normal form j, D -/

/-- From (★): j = 4μka − τ ≥ 1 and D = jb − μ ≥ 1, with c·D = a(μ + b). -/
theorem star_jD {τ a b c k μ : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hE : 4 * μ * k * a * b * c = μ * a + μ * c + a * b + τ * b * c) :
    ∃ j D, 1 ≤ j ∧ 1 ≤ D ∧ 4 * μ * k * a = τ + j ∧ j * b = μ + D ∧ c * D = a * (μ + b) := by
  have hab : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hbc : 1 ≤ b * c := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hτ : τ + 1 ≤ 4 * μ * k * a := by
    by_contra h
    push Not at h
    have : (b * c) * (4 * μ * k * a) ≤ (b * c) * τ := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  obtain ⟨j, hj⟩ : ∃ j, 4 * μ * k * a = τ + j := ⟨4 * μ * k * a - τ, by omega⟩
  have hj1 : 1 ≤ j := by omega
  -- j·bc = μa + μc + ab
  have h1 : j * b * c = μ * a + μ * c + a * b := by
    have e : 4 * μ * k * a * b * c = (τ + j) * b * c := by rw [← hj]
    nlinarith
  -- jb > μ
  have h2 : μ + 1 ≤ j * b := by
    by_contra h
    push Not at h
    have : j * b * c ≤ μ * c := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  obtain ⟨D, hD⟩ : ∃ D, j * b = μ + D := ⟨j * b - μ, by omega⟩
  refine ⟨j, D, hj1, by omega, hj, hD, ?_⟩
  have : (μ + D) * c = μ * a + μ * c + a * b := by rw [← hD]; exact h1
  nlinarith

/-- Case j ≤ μ: c ≤ a(2μ + 1). -/
theorem star_c_le_small {a b c j D μ : ℕ} (hj : 1 ≤ j) (hD1 : 1 ≤ D) (hD : j * b = μ + D)
    (hcD : c * D = a * (μ + b)) : c ≤ a * (2 * μ + 1) := by
  -- j·c·D = a(jμ + μ) + aD ≤ a(jμ + μ + 1)·D
  have e : j * c * D = a * (j * μ + μ) + a * D := by
    have : j * (c * D) = a * (j * μ + j * b) := by rw [hcD]; ring
    rw [hD] at this; nlinarith
  have h1 : j * c * D ≤ (a * (j * μ + μ + 1)) * D := by
    have : a * (j * μ + μ) ≤ a * (j * μ + μ) * D := Nat.le_mul_of_pos_right _ hD1
    nlinarith
  have h2 : j * c ≤ a * (j * μ + μ + 1) := Nat.le_of_mul_le_mul_right h1 (by omega)
  have h3 : j * c ≤ j * (a * (2 * μ + 1)) := by
    have := Nat.mul_le_mul_right (a * (μ + 1)) hj
    nlinarith
  exact Nat.le_of_mul_le_mul_left h3 (by omega)

/-- Case j = μ + i: i·c ≤ a(μ + 1). -/
theorem star_c_le_big {a b c i D μ : ℕ} (hb : 1 ≤ b) (hD1 : 1 ≤ D) (hD : (μ + i) * b = μ + D)
    (hcD : c * D = a * (μ + b)) : i * c ≤ a * (μ + 1) := by
  -- i(μ + b) ≤ (μ + 1)D, since (μ + 1)D − i(μ + b) = μ(μ + i + 1)(b − 1)
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have h0 : i * (μ + (b' + 1)) ≤ (μ + 1) * D := by
    have e1 : (μ + 1) * D + μ * (μ + 1) = (μ + 1) * ((μ + i) * (b' + 1)) := by rw [hD]; ring
    have e2 : (μ + 1) * ((μ + i) * (b' + 1)) = i * (μ + (b' + 1)) + μ * (μ + 1) + μ * (μ + i + 1) * b' := by ring
    omega
  have h1 : i * c * D ≤ a * (μ + 1) * D := by
    have : i * c * D = a * (i * (μ + (b' + 1))) := by rw [mul_assoc, hcD]; ring
    rw [this]
    have := Nat.mul_le_mul_left a h0
    nlinarith
  exact Nat.le_of_mul_le_mul_right h1 (by omega)

/-! ## The sharp bound -/

/-- **Every solution of (★) has 4(a + τc) ≤ μ(τ + 1)(3τ + 1).** -/
theorem star_sharp {τ a b c k μ : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hk : 1 ≤ k)
    (hμ : 1 ≤ μ) (hE : 4 * μ * k * a * b * c = μ * a + μ * c + a * b + τ * b * c) :
    4 * (a + τ * c) ≤ μ * ((τ + 1) * (3 * τ + 1)) := by
  have haτ := star_a_le ha hb hc hk hμ hE
  obtain ⟨j, D, hj1, hD1, hj, hD, hcD⟩ := star_jD ha hb hc hE
  have h4a : 4 * μ * a ≤ τ + j := by
    have : 4 * μ * a ≤ 4 * μ * k * a := by
      have := Nat.mul_le_mul_left (4 * μ * a) hk; nlinarith
    omega
  rcases le_or_gt j μ with hjμ | hjμ
  · -- j ≤ μ: c ≤ a(2μ + 1), 4μa ≤ τ + μ
    have hc' := star_c_le_small hj1 hD1 hD hcD
    have h1 : 4 * μ * a ≤ τ + μ := by omega
    have h2 : μ * (4 * (a + τ * c)) ≤ μ * (μ * ((τ + 1) * (3 * τ + 1))) := by
      have e1 : μ * (4 * (a + τ * c)) ≤ (4 * μ * a) * (1 + τ * (2 * μ + 1)) := by
        have := Nat.mul_le_mul_left (4 * μ * τ) hc'; nlinarith
      have e2 : (4 * μ * a) * (1 + τ * (2 * μ + 1)) ≤ (τ + μ) * (1 + τ * (2 * μ + 1)) :=
        Nat.mul_le_mul_right _ h1
      have e3 : (τ + μ) * (1 + τ * (2 * μ + 1)) ≤ μ * (μ * ((τ + 1) * (3 * τ + 1))) := by
        nlinarith [Nat.mul_le_mul_left (τ * τ) hμ, Nat.mul_le_mul_left τ hμ]
      omega
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  · obtain ⟨i, rfl⟩ : ∃ i, j = μ + i := ⟨j - μ, by omega⟩
    have hi : 1 ≤ i := by omega
    have hc' := star_c_le_big hb hD1 hD hcD
    rcases Nat.lt_or_ge μ 2 with hμ2 | hμ2
    · -- μ = 1
      obtain rfl : μ = 1 := by omega
      rcases Nat.lt_or_ge i 2 with hi2 | hi2
      · obtain rfl : i = 1 := by omega
        -- c ≤ 2a, 4a ≤ τ + 2
        have hτ2 : 2 ≤ τ := by
          by_contra h
          have : 4 * (k * a) = τ + 2 := by rw [← hj]; ring
          omega
        have e1 : 4 * (a + τ * c) ≤ (4 * a) * (1 + 2 * τ) := by nlinarith
        have e2 : (4 * a) * (1 + 2 * τ) ≤ (τ + 2) * (1 + 2 * τ) :=
          Nat.mul_le_mul_right _ (by omega)
        nlinarith
      · -- i ≥ 2: 4c ≤ τ + 3
        have h4c : 4 * c ≤ τ + 3 := by
          by_contra h
          push Not at h
          have : i * (τ + 4) ≤ i * (4 * c) := Nat.mul_le_mul_left _ h
          nlinarith
        have : τ * (4 * c) ≤ τ * (τ + 3) := Nat.mul_le_mul_left _ h4c
        nlinarith
    · -- μ ≥ 2: 4μc ≤ (μ + 1)(τ + μ + 1)
      have h4c : 4 * μ * c ≤ (μ + 1) * (τ + μ + 1) := by
        have e1 : i * (4 * μ * c) ≤ (μ + 1) * (τ + μ + i) := by
          calc i * (4 * μ * c) = 4 * μ * (i * c) := by ring
            _ ≤ 4 * μ * (a * (μ + 1)) := Nat.mul_le_mul_left _ hc'
            _ = (μ + 1) * (4 * μ * a) := by ring
            _ ≤ (μ + 1) * (τ + μ + i) := Nat.mul_le_mul_left _ (by omega)
        have e2 : (μ + 1) * (τ + μ + i) ≤ i * ((μ + 1) * (τ + μ + 1)) := by
          obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
          have : (i' + 1) * ((μ + 1) * (τ + μ + 1)) = (μ + 1) * (τ + μ + (i' + 1)) + i' * ((μ + 1) * (τ + μ)) := by ring
          omega
        exact Nat.le_of_mul_le_mul_left (le_trans e1 e2) (by omega)
      have h2 : μ * (4 * (a + τ * c)) ≤ μ * (μ * ((τ + 1) * (3 * τ + 1))) := by
        have e1 : μ * (4 * (a + τ * c)) = 4 * μ * a + τ * (4 * μ * c) := by ring
        have e2 : 4 * μ * a ≤ 4 * μ * τ := Nat.mul_le_mul_left _ haτ
        have e3 : τ * (4 * μ * c) ≤ τ * ((μ + 1) * (τ + μ + 1)) := Nat.mul_le_mul_left _ h4c
        have e4 : 4 * μ * τ + τ * ((μ + 1) * (τ + μ + 1)) ≤ μ * (μ * ((τ + 1) * (3 * τ + 1))) := by
          obtain ⟨m, rfl⟩ : ∃ m, μ = m + 2 := ⟨μ - 2, by omega⟩
          have H : (m + 2) * ((m + 2) * ((τ + 1) * (3 * τ + 1))) + τ =
              4 * (m + 2) * τ + τ * ((m + 2 + 1) * (τ + (m + 2) + 1)) +
              (τ * τ * (3 * m * m + 11 * m + 9) + τ * (3 * m * m + 6 * m) + (m * m + 4 * m + 4)) := by ring
          have h9 : τ ≤ τ * τ * (3 * m * m + 11 * m + 9) := by
            have : τ ≤ τ * τ := Nat.le_mul_self τ
            have : τ * τ ≤ τ * τ * (3 * m * m + 11 * m + 9) := Nat.le_mul_of_pos_right _ (by omega)
            omega
          generalize τ * τ * (3 * m * m + 11 * m + 9) = Y at H h9
          generalize τ * (3 * m * m + 6 * m) + (m * m + 4 * m + 4) = W at H
          generalize (m + 2) * ((m + 2) * ((τ + 1) * (3 * τ + 1))) = R at H ⊢
          generalize 4 * (m + 2) * τ + τ * ((m + 2 + 1) * (τ + (m + 2) + 1)) = L at H ⊢
          omega
        omega
      exact Nat.le_of_mul_le_mul_left h2 (by omega)

/-- **4Z ≤ (τ + 1)(3τ + 1)** for every solution of (★) with a + τc = Zμ. -/
theorem star_Z_sharp {τ a b c k μ Z : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hk : 1 ≤ k)
    (hμ : 1 ≤ μ) (hE : 4 * μ * k * a * b * c = μ * a + μ * c + a * b + τ * b * c)
    (hZ : a + τ * c = Z * μ) : 4 * Z ≤ (τ + 1) * (3 * τ + 1) := by
  have h := star_sharp ha hb hc hk hμ hE
  rw [hZ] at h
  have : μ * (4 * Z) ≤ μ * ((τ + 1) * (3 * τ + 1)) := by nlinarith
  exact Nat.le_of_mul_le_mul_left this (by omega)

/-- The bound is attained for τ = 4s − 1: (μ, k, a, b, c) = (1, 1, s, 2, 3s), Z = s(3τ + 1). -/
theorem star_sharp_attained (s : ℕ) (hs : 1 ≤ s) :
    let τ := 4 * s - 1
    4 * 1 * 1 * s * 2 * (3 * s) = 1 * s + 1 * (3 * s) + s * 2 + τ * 2 * (3 * s) ∧
      s + τ * (3 * s) = (s * (3 * τ + 1)) * 1 ∧ 4 * (s * (3 * τ + 1)) = (τ + 1) * (3 * τ + 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have e : 4 * (t + 1) - 1 = 4 * t + 3 := by omega
  simp only [e]
  refine ⟨by ring, by ring, by ring⟩

/-- **If τ ≢ 3 (mod 4), every solution of (★) has 4(a + τc) ≤ μ(τ + 2)(2τ + 1)** (sharp for
τ ≡ 2 mod 4, see `star_sharp_ne3_attained`). -/
theorem star_sharp_ne3 {τ a b c k μ : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hk : 1 ≤ k)
    (hμ : 1 ≤ μ) (hE : 4 * μ * k * a * b * c = μ * a + μ * c + a * b + τ * b * c)
    (h3 : τ % 4 ≠ 3) : 4 * (a + τ * c) ≤ μ * ((τ + 2) * (2 * τ + 1)) := by
  have haτ := star_a_le ha hb hc hk hμ hE
  obtain ⟨j, D, hj1, hD1, hj, hD, hcD⟩ := star_jD ha hb hc hE
  have h4a : 4 * μ * a ≤ τ + j := by
    have : 4 * μ * a ≤ 4 * μ * k * a := by
      have := Nat.mul_le_mul_left (4 * μ * a) hk; nlinarith
    omega
  rcases le_or_gt j μ with hjμ | hjμ
  · -- j ≤ μ; μ = 1 would force j = 1 and τ + 1 = 4ka
    have hμ2 : 2 ≤ μ := by
      by_contra h
      obtain rfl : μ = 1 := by omega
      obtain rfl : j = 1 := by omega
      have : 4 * (k * a) = τ + 1 := by rw [← hj]; ring
      omega
    have hc' := star_c_le_small hj1 hD1 hD hcD
    have h1 : 4 * μ * a ≤ τ + μ := by omega
    have h2 : μ * (4 * (a + τ * c)) ≤ μ * (μ * ((τ + 2) * (2 * τ + 1))) := by
      have e1 : μ * (4 * (a + τ * c)) ≤ (4 * μ * a) * (1 + τ * (2 * μ + 1)) := by
        have := Nat.mul_le_mul_left (4 * μ * τ) hc'; nlinarith
      have e2 : (4 * μ * a) * (1 + τ * (2 * μ + 1)) ≤ (τ + μ) * (1 + τ * (2 * μ + 1)) :=
        Nat.mul_le_mul_right _ h1
      have e3 : (τ + μ) * (1 + τ * (2 * μ + 1)) ≤ μ * (μ * ((τ + 2) * (2 * τ + 1))) := by
        obtain ⟨m, rfl⟩ : ∃ m, μ = m + 2 := ⟨μ - 2, by omega⟩
        have H : (m + 2) * ((m + 2) * ((τ + 2) * (2 * τ + 1))) =
            (τ + (m + 2)) * (1 + τ * (2 * (m + 2) + 1)) +
            (τ * τ * (2 * m * m + 6 * m + 3) + τ * (3 * m * m + 11 * m + 9) +
              (2 * m * m + 7 * m + 6)) := by ring
        omega
      omega
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  · obtain ⟨i, rfl⟩ : ∃ i, j = μ + i := ⟨j - μ, by omega⟩
    have hi : 1 ≤ i := by omega
    have hc' := star_c_le_big hb hD1 hD hcD
    rcases Nat.lt_or_ge μ 2 with hμ2 | hμ2
    · obtain rfl : μ = 1 := by omega
      rcases Nat.lt_or_ge i 2 with hi2 | hi2
      · obtain rfl : i = 1 := by omega
        have e1 : 4 * (a + τ * c) ≤ (4 * a) * (1 + 2 * τ) := by nlinarith
        have e2 : (4 * a) * (1 + 2 * τ) ≤ (τ + 2) * (1 + 2 * τ) :=
          Nat.mul_le_mul_right _ (by omega)
        nlinarith
      · have h4c : 4 * c ≤ τ + 3 := by
          by_contra h
          push Not at h
          have : i * (τ + 4) ≤ i * (4 * c) := Nat.mul_le_mul_left _ h
          nlinarith
        have : τ * (4 * c) ≤ τ * (τ + 3) := Nat.mul_le_mul_left _ h4c
        nlinarith
    · have h4c : 4 * μ * c ≤ (μ + 1) * (τ + μ + 1) := by
        have e1 : i * (4 * μ * c) ≤ (μ + 1) * (τ + μ + i) := by
          calc i * (4 * μ * c) = 4 * μ * (i * c) := by ring
            _ ≤ 4 * μ * (a * (μ + 1)) := Nat.mul_le_mul_left _ hc'
            _ = (μ + 1) * (4 * μ * a) := by ring
            _ ≤ (μ + 1) * (τ + μ + i) := Nat.mul_le_mul_left _ (by omega)
        have e2 : (μ + 1) * (τ + μ + i) ≤ i * ((μ + 1) * (τ + μ + 1)) := by
          obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
          have : (i' + 1) * ((μ + 1) * (τ + μ + 1)) = (μ + 1) * (τ + μ + (i' + 1)) + i' * ((μ + 1) * (τ + μ)) := by ring
          omega
        exact Nat.le_of_mul_le_mul_left (le_trans e1 e2) (by omega)
      have h2 : μ * (4 * (a + τ * c)) ≤ μ * (μ * ((τ + 2) * (2 * τ + 1))) := by
        have e1 : μ * (4 * (a + τ * c)) = 4 * μ * a + τ * (4 * μ * c) := by ring
        have e2 : 4 * μ * a ≤ 4 * μ * τ := Nat.mul_le_mul_left _ haτ
        have e3 : τ * (4 * μ * c) ≤ τ * ((μ + 1) * (τ + μ + 1)) := Nat.mul_le_mul_left _ h4c
        have e4 : 4 * μ * τ + τ * ((μ + 1) * (τ + μ + 1)) ≤ μ * (μ * ((τ + 2) * (2 * τ + 1))) := by
          obtain ⟨m, rfl⟩ : ∃ m, μ = m + 2 := ⟨μ - 2, by omega⟩
          have H : (m + 2) * ((m + 2) * ((τ + 2) * (2 * τ + 1))) =
              4 * (m + 2) * τ + τ * ((m + 2 + 1) * (τ + (m + 2) + 1)) +
              (τ * τ * (2 * m * m + 7 * m + 5) + τ * (4 * m * m + 10 * m + 3) +
                (2 * m * m + 8 * m + 8)) := by ring
          omega
        omega
      exact Nat.le_of_mul_le_mul_left h2 (by omega)

/-- The bound for τ ≢ 3 is attained for τ = 4s − 2: (μ, k, a, b, c) = (1, 1, s, 1, 2s). -/
theorem star_sharp_ne3_attained (s : ℕ) (hs : 1 ≤ s) :
    let τ := 4 * s - 2
    4 * 1 * 1 * s * 1 * (2 * s) = 1 * s + 1 * (2 * s) + s * 1 + τ * 1 * (2 * s) ∧
      4 * (s + τ * (2 * s)) = (τ + 2) * (2 * τ + 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have e : 4 * (t + 1) - 2 = 4 * t + 2 := by omega
  simp only [e]
  refine ⟨by ring, by ring⟩

/-! ## From (★) to witnesses, for any threshold -/

/-- No solution of (★) has Z a positive power of ℓ (the hypothesis of `abL_shape`). -/
def StarFree (τ ℓ : ℕ) : Prop :=
  ∀ a b c k μ Z : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ k → 1 ≤ μ →
    4 * μ * k * a * b * c = μ * a + μ * c + a * b + τ * b * c → a + τ * c = Z * μ →
    ℓ ∣ Z → (∃ t, Z = ℓ ^ t) → False

theorem starFree_not_mem {inv : Bool} {τ ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ4 : ¬ ℓ ∣ 4) (hℓτ : ¬ ℓ ∣ τ)
    (hS : StarFree τ ℓ) {F : Fam} (hF : F.Pos) (hab : F.IsABL ℓ) {n : ℕ}
    (hnP : Tgt inv τ (ℓ ^ F.modulus.factorization ℓ) n)
    (hnQ : n ≡ 1 [MOD F.modulus / ℓ ^ F.modulus.factorization ℓ]) : ¬ F.Mem n := by
  have hm := Fam.modulus_pos hF
  exact abL_mem_false_of hℓ (fun ha hb he h1 hQ h2 hT h4 =>
      abL_shape hℓ hℓ4 hℓτ hS ha hb he h1 hQ h2 hT h4)
    (Nat.not_dvd_ordCompl hℓ hm.ne') hnP hnQ hF hab (Nat.ordProj_mul_ordCompl_eq_self _ ℓ)

/-- **If (★) has no solution with Z a power of ℓ (ℓ prime, ℓ ∤ 4τ), then ξ_ℓ(τ) and ξ_ℓ(τ⁻¹)
lie in no witness class.** -/
theorem hard_of_starFree {τ ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ4 : ¬ ℓ ∣ 4) (hℓτ : ¬ ℓ ∣ τ)
    (hS : StarFree τ ℓ) : NoWitnessAt ℓ τ ∧ NoWitnessAtInv ℓ τ := by
  refine ⟨fun M n hM hn w => ?_, fun M n hM hn w => ?_⟩
  · exact no_witness_of_II1_I4 (hn.coprime hℓ hℓτ)
      (fun a b e ha hb he hD => starFree_not_mem (inv := false) hℓ hℓ4 hℓτ hS
        (F := Fam.II1 a b e) ⟨ha, hb, he⟩ trivial (hn.of_dvd hM.ne' hD).1 (hn.of_dvd hM.ne' hD).2)
      (fun a b e ha hb he hD => starFree_not_mem (inv := false) hℓ hℓ4 hℓτ hS
        (F := Fam.I4 a b e) ⟨ha, hb, he⟩ trivial (hn.of_dvd hM.ne' hD).1 (hn.of_dvd hM.ne' hD).2) w
  · exact no_witness_of_II1_I4 hn.coprime
      (fun a b e ha hb he hD => starFree_not_mem (inv := true) hℓ hℓ4 hℓτ hS
        (F := Fam.II1 a b e) ⟨ha, hb, he⟩ trivial (hn.of_dvd hM.ne' hD).1 (hn.of_dvd hM.ne' hD).2)
      (fun a b e ha hb he hD => starFree_not_mem (inv := true) hℓ hℓ4 hℓτ hS
        (F := Fam.I4 a b e) ⟨ha, hb, he⟩ trivial (hn.of_dvd hM.ne' hD).1 (hn.of_dvd hM.ne' hD).2) w

/-! ## The sharp threshold -/

/-- A prime ℓ with 4ℓ > (τ + 1)(3τ + 1), τ ≥ 1, divides neither 4 nor τ, and (★) has no solution
with ℓ ∣ Z. -/
theorem sharp_starFree {τ ℓ : ℕ} (hτ : 1 ≤ τ) (hℓ : ℓ.Prime)
    (hB : (τ + 1) * (3 * τ + 1) < 4 * ℓ) : ¬ ℓ ∣ 4 ∧ ¬ ℓ ∣ τ ∧ StarFree τ ℓ := by
  have h8 : 8 ≤ (τ + 1) * (3 * τ + 1) := by nlinarith
  have h4τ : 4 * τ ≤ (τ + 1) * (3 * τ + 1) := by nlinarith
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have := Nat.le_of_dvd (by norm_num) h
    have := hℓ.two_le
    interval_cases ℓ <;> norm_num at hℓ <;> omega
  · have := Nat.le_of_dvd (by omega) h; omega
  · intro a b c k μ Z ha hb hc hk hμ hE hZ hℓZ _
    have hZ0 : 0 < Z := Nat.pos_of_ne_zero (by rintro rfl; simp at hZ; omega)
    have := Nat.le_of_dvd hZ0 hℓZ
    have := star_Z_sharp ha hb hc hk hμ hE hZ
    omega

/-- **Brief 59's headline: for every τ ≥ 1 and every prime ℓ with 4ℓ > (τ + 1)(3τ + 1), both
ξ_ℓ(τ) and ξ_ℓ(τ⁻¹) lie in no witness class.** The threshold (τ + 1)(3τ + 1)/4 is the largest Z
of (★) (attained for τ ≡ 3 mod 4), so no better threshold follows from the size of Z alone. -/
theorem tau_hard_sharp {τ ℓ : ℕ} (hτ : 1 ≤ τ) (hℓ : ℓ.Prime)
    (hB : (τ + 1) * (3 * τ + 1) < 4 * ℓ) : NoWitnessAt ℓ τ ∧ NoWitnessAtInv ℓ τ :=
  let h := sharp_starFree hτ hℓ hB
  hard_of_starFree hℓ h.1 h.2.1 h.2.2

/-- Brief 37's corollary with the sharp threshold: for every X and Q > 0 prime to ℓ, infinitely
many primes p ≡ τ (mod ℓ), p ≡ 1 (mod Q) have no witness of modulus ≤ X. -/
theorem tau_infinite_primes_no_small_witness_sharp {τ ℓ Q : ℕ} (hτ : 1 ≤ τ) (hℓ : ℓ.Prime)
    (hB : (τ + 1) * (3 * τ + 1) < 4 * ℓ) (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ τ [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  infinite_primes_no_small_witness hℓ (sharp_starFree hτ hℓ hB).2.1 hQ hQℓ
    (tau_hard_sharp hτ hℓ hB).1 X

/-- The inverse point, with the sharp threshold. -/
theorem tau_inv_infinite_primes_no_small_witness_sharp {τ ℓ Q : ℕ} (hτ : 1 ≤ τ) (hℓ : ℓ.Prime)
    (hB : (τ + 1) * (3 * τ + 1) < 4 * ℓ) (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ τ * p ≡ 1 [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  infinite_primes_no_small_witness_inv hℓ (sharp_starFree hτ hℓ hB).2.1 hQ hQℓ
    (tau_hard_sharp hτ hℓ hB).2 X

/-- The sharp threshold improves brief 45's: (τ + 1)(3τ + 1) ≤ 4τ(4τ + 1). -/
theorem sharp_le_tauBound (τ : ℕ) : (τ + 1) * (3 * τ + 1) ≤ 4 * tauBound τ + 1 := by
  unfold tauBound; nlinarith

end Xi5
