import Xi5.SharpBound

/-!
# The exceptional-prime bound: 4Z ≤ τ² + 6τ + 1 for odd Z prime to a (brief 63)

`Xi5/SharpBound.lean` (brief 59) proves 4Z ≤ (τ + 1)(3τ + 1) for every solution of

  (★) 4μk·abc = μa + μc + ab + τbc,  a + τc = Zμ,

and this is sharp, but the extremal Z = s(3τ + 1) is composite. Here (notes/sharp-bound.md,
Thm 3, on `research-notes`): **if Z is odd, gcd(a, Z) = 1 and τ ≥ 3, then 4Z ≤ τ² + 6τ + 1**
(`star_exc_bound`). Equality holds for τ = 4s − 1 at (μ, k, a, b, c) = (1, 1, s, 2s + 1, s + 1)
(`star_exc_attained`, with Z = 4s² + τ odd and prime to s).

Proof. With j, D from `star_jD` (4μka = τ + j, jb = μ + D, cD = a(μ + b)): μZ·D = a(D + τ(μ + b)),
so gcd(a, Z) = 1 gives a ∣ μD, μD = am, and then m(jc − a) = μ²(j + 1) (`star_mg`). Put
g = jc − a, so μjZ = a(τ + j) + τg and g ≤ μ²(j + 1). Cases:

* j = 1, μ = 1: g ∣ 2; g = 2 makes Z even, g = 1 gives 4Z = 4a(τ + 1) + 4τ ≤ (τ + 1)² + 4τ.
* j = 1, μ = 2: g ∣ 8; g = 1, 4, 8 contradict parity (τ is odd), g = 2 gives Z ≤ (τ+1)²/16 + τ.
* j ≤ μ, μ ≥ 3, or 2 ≤ j ≤ μ: size alone (`star_jc_le`).
* j > μ ≥ 2: size alone (as in `star_sharp`).
* μ = 1, j ≥ 2: c = 1 gives Z ≤ 2τ; c ≥ 2 gives j ≤ τ + 1 and 4jZ ≤ (τ + j)² + 4τ(j + 1), which is
  ≤ j(τ² + 6τ + 1) for 3 ≤ j ≤ τ + 1, and for j = 2 because then τ ≡ 2 (mod 4), so τ ≥ 6.

No finite check is used, so this covers every τ ≥ 3 (the note's hand proof needed τ ≥ 7; the
sharper μ = 1, j ≥ 2 estimate here, via g ≤ j + 1, removes that). τ = 2 is a real exception:
(1, 1, 1, 1, 2) has Z = 5.

Consequence (`tau_hard_exc`): for τ ≥ 3 and every prime ℓ with 4ℓ > τ² + 6τ + 1, ξ_ℓ(τ) and
ξ_ℓ(τ⁻¹) lie in no witness class. This improves `tau_hard_sharp`'s threshold (τ + 1)(3τ + 1)/4 by
a factor of about 3, and is sharp whenever (τ² + 6τ + 1)/4 is prime (τ ≡ 3 mod 4): that prime is
then in τ's Z-list. As everywhere in `Xi5`, this is about the covering method, not about the
conjecture.
-/

namespace Xi5

/-- From the normal form: j·c ≤ a(jμ + μ + 1). -/
theorem star_jc_le {a b c j D μ : ℕ} (hD1 : 1 ≤ D) (hD : j * b = μ + D)
    (hcD : c * D = a * (μ + b)) : j * c ≤ a * (j * μ + μ + 1) := by
  have e : j * c * D = a * (j * μ + μ) + a * D := by
    have : j * (c * D) = a * (j * μ + j * b) := by rw [hcD]; ring
    rw [hD] at this; nlinarith
  have h1 : j * c * D ≤ (a * (j * μ + μ + 1)) * D := by
    have : a * (j * μ + μ) ≤ a * (j * μ + μ) * D := Nat.le_mul_of_pos_right _ hD1
    nlinarith
  exact Nat.le_of_mul_le_mul_right h1 (by omega)

/-- **The arithmetic step.** If gcd(a, Z) = 1 then a ∣ μD; writing μD = am and g = jc − a,
g ≥ 1 and m·g = μ²(j + 1). -/
theorem star_mg {τ a b c j D μ Z : ℕ} (ha : 1 ≤ a) (hμ : 1 ≤ μ) (hD1 : 1 ≤ D)
    (hD : j * b = μ + D) (hcD : c * D = a * (μ + b)) (hZ : a + τ * c = Z * μ)
    (hcop : Nat.Coprime a Z) :
    ∃ m g, 1 ≤ m ∧ 1 ≤ g ∧ j * c = a + g ∧ m * g = μ * μ * (j + 1) := by
  have hdvd : a ∣ μ * D * Z := by
    refine ⟨D + τ * (μ + b), ?_⟩
    calc μ * D * Z = D * (Z * μ) := by ring
      _ = D * (a + τ * c) := by rw [hZ]
      _ = a * D + τ * (c * D) := by ring
      _ = a * D + τ * (a * (μ + b)) := by rw [hcD]
      _ = a * (D + τ * (μ + b)) := by ring
  obtain ⟨m, hm⟩ := hcop.dvd_of_dvd_mul_right hdvd
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hm
      have : 1 ≤ μ * D := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    · exact h
  -- j c D = a μ (j + 1) + a D
  have e1 : j * c * D = a * (μ * (j + 1)) + a * D := by
    have : j * (c * D) = a * (j * μ + j * b) := by rw [hcD]; ring
    rw [hD] at this; nlinarith
  -- times μ, with μD = am, then cancel a
  have e2 : a * (m * (j * c)) = a * (μ * μ * (j + 1) + m * a) := by
    calc a * (m * (j * c)) = (μ * D) * (j * c) := by rw [hm]; ring
      _ = μ * (j * c * D) := by ring
      _ = μ * (a * (μ * (j + 1)) + a * D) := by rw [e1]
      _ = a * (μ * μ * (j + 1)) + a * (μ * D) := by ring
      _ = a * (μ * μ * (j + 1) + m * a) := by rw [hm]; ring
  have e3 : m * (j * c) = μ * μ * (j + 1) + m * a := Nat.eq_of_mul_eq_mul_left (by omega) e2
  have hlt : a < j * c := by
    by_contra h
    push Not at h
    have : m * (j * c) ≤ m * a := Nat.mul_le_mul_left _ h
    have : 1 ≤ μ * μ * (j + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  obtain ⟨g, hg⟩ : ∃ g, j * c = a + g := ⟨j * c - a, by omega⟩
  refine ⟨m, g, hm1, by omega, hg, ?_⟩
  rw [hg] at e3
  have : m * (a + g) = m * a + m * g := by ring
  omega

/-- Case j = 1, μ ≥ 3 of `star_exc_bound`: size alone. -/
theorem exc_case_j1_big {τ a b c D μ Z : ℕ} (hμ3 : 3 ≤ μ) (hD1 : 1 ≤ D) (hD : 1 * b = μ + D)
    (hcD : c * D = a * (μ + b)) (hZ : a + τ * c = Z * μ) (h4a : 4 * μ * a ≤ τ + 1) :
    4 * Z ≤ τ * τ + 6 * τ + 1 := by
  have hc' : 1 * c ≤ a * (1 * μ + μ + 1) := star_jc_le hD1 hD hcD
  have h2 : μ * μ * (4 * Z) ≤ μ * μ * (τ * τ + 6 * τ + 1) := by
    have e1 : μ * μ * (4 * Z) = 4 * μ * a + τ * (4 * μ * c) := by
      have : μ * μ * (4 * Z) = 4 * μ * (Z * μ) := by ring
      rw [this, ← hZ]; ring
    have e2 : τ * (4 * μ * c) ≤ τ * (4 * μ * a * (2 * μ + 1)) := by
      apply Nat.mul_le_mul_left
      have := Nat.mul_le_mul_left (4 * μ) hc'
      nlinarith
    have e3 : 4 * μ * a + τ * (4 * μ * a * (2 * μ + 1)) = (4 * μ * a) * (1 + τ * (2 * μ + 1)) := by
      ring
    have e4 : (4 * μ * a) * (1 + τ * (2 * μ + 1)) ≤ (τ + 1) * (1 + τ * (2 * μ + 1)) :=
      Nat.mul_le_mul_right _ h4a
    have e5 : (τ + 1) * (1 + τ * (2 * μ + 1)) ≤ μ * μ * (τ * τ + 6 * τ + 1) := by
      obtain ⟨n, rfl⟩ : ∃ n, μ = n + 3 := ⟨μ - 3, by omega⟩
      have H : (n + 3) * (n + 3) * (τ * τ + 6 * τ + 1) = (τ + 1) * (1 + τ * (2 * (n + 3) + 1)) +
          (n * n * τ * τ + 6 * n * n * τ + n * n + 4 * n * τ * τ + 34 * n * τ + 6 * n +
            2 * τ * τ + 46 * τ + 8) := by ring
      rw [H]; exact Nat.le_add_right _ _
    omega
  exact Nat.le_of_mul_le_mul_left h2 (by positivity)

/-- The polynomial step of case μ = 1, j ≥ 2. -/
theorem exc_poly_mu1 {τ j : ℕ} (hτ : 3 ≤ τ) (hj2 : 2 ≤ j) (hjτ : j ≤ τ + 1) (h6 : j = 2 → 6 ≤ τ) :
    (τ + j) * (τ + j) + 4 * τ * (j + 1) ≤ j * (τ * τ + 6 * τ + 1) := by
  rcases Nat.lt_or_ge j 3 with hj3 | hj3
  · obtain rfl : j = 2 := by omega
    have h6 := h6 rfl
    obtain ⟨w, rfl⟩ : ∃ w, τ = w + 6 := ⟨τ - 6, by omega⟩
    have H : 2 * ((w + 6) * (w + 6) + 6 * (w + 6) + 1) =
        (w + 6 + 2) * (w + 6 + 2) + 4 * (w + 6) * (2 + 1) + (w * w + 8 * w + 10) := by ring
    rw [H]; exact Nat.le_add_right _ _
  rcases Nat.lt_or_ge j 4 with hj4 | hj4
  · obtain rfl : j = 3 := by omega
    obtain ⟨w, rfl⟩ : ∃ w, τ = w + 3 := ⟨τ - 3, by omega⟩
    have H : 3 * ((w + 3) * (w + 3) + 6 * (w + 3) + 1) =
        (w + 3 + 3) * (w + 3 + 3) + 4 * (w + 3) * (3 + 1) + (2 * w * w + 8 * w) := by ring
    rw [H]; exact Nat.le_add_right _ _
  · obtain ⟨u, rfl⟩ : ∃ u, j = u + 4 := ⟨j - 4, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, τ = u + v + 3 := ⟨τ - u - 3, by omega⟩
    have H : (u + 4) * ((u + v + 3) * (u + v + 3) + 6 * (u + v + 3) + 1) =
        (u + v + 3 + (u + 4)) * (u + v + 3 + (u + 4)) + 4 * (u + v + 3) * (u + 4 + 1) +
        (u * u * u + 2 * u * u * v + 8 * u * u + u * v * v + 12 * u * v + 16 * u +
          3 * v * v + 14 * v + 3) := by ring
    rw [H]; exact Nat.le_add_right _ _

/-- Cases j ≥ 2, μ ≥ 2 of `star_exc_bound`: size alone. -/
theorem exc_case_mu2 {τ a b c j D μ Z : ℕ} (hb : 1 ≤ b) (hj2 : 2 ≤ j) (hμ2 : 2 ≤ μ) (hD1 : 1 ≤ D)
    (hD : j * b = μ + D) (hcD : c * D = a * (μ + b)) (hZ : a + τ * c = Z * μ)
    (h4a : 4 * μ * a ≤ τ + j) (haτ : a ≤ τ) : 4 * Z ≤ τ * τ + 6 * τ + 1 := by
  rcases le_or_gt j μ with hjμ | hjμ
  · -- 2 ≤ j ≤ μ: 2c ≤ a(3μ + 1)
    have hc' := star_jc_le hD1 hD hcD
    have h2c : 2 * c ≤ a * (3 * μ + 1) := by
      have : j * (2 * c) ≤ j * (a * (3 * μ + 1)) := by
        have e : 2 * (j * μ + μ + 1) ≤ j * (3 * μ + 1) := by nlinarith
        have := Nat.mul_le_mul_left a e
        nlinarith
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have h2 : μ * μ * (8 * Z) ≤ μ * μ * (2 * (τ * τ + 6 * τ + 1)) := by
      have e1 : μ * μ * (8 * Z) = 8 * μ * a + 4 * μ * τ * (2 * c) := by
        have : μ * μ * (8 * Z) = 8 * μ * (Z * μ) := by ring
        rw [this, ← hZ]; ring
      have e2 : 4 * μ * τ * (2 * c) ≤ 4 * μ * τ * (a * (3 * μ + 1)) :=
        Nat.mul_le_mul_left _ h2c
      have e3 : 8 * μ * a + 4 * μ * τ * (a * (3 * μ + 1)) = (4 * μ * a) * (2 + τ * (3 * μ + 1)) := by
        ring
      have e4 : (4 * μ * a) * (2 + τ * (3 * μ + 1)) ≤ (τ + μ) * (2 + τ * (3 * μ + 1)) :=
        Nat.mul_le_mul_right _ (by omega)
      have e5 : (τ + μ) * (2 + τ * (3 * μ + 1)) ≤ μ * μ * (2 * (τ * τ + 6 * τ + 1)) := by
        obtain ⟨n, rfl⟩ : ∃ n, μ = n + 2 := ⟨μ - 2, by omega⟩
        have H : (n + 2) * (n + 2) * (2 * (τ * τ + 6 * τ + 1)) = (τ + (n + 2)) * (2 + τ * (3 * (n + 2) + 1)) +
            (2 * n * n * τ * τ + 9 * n * n * τ + 2 * n * n + 5 * n * τ * τ + 35 * n * τ + 6 * n +
              τ * τ + 32 * τ + 4) := by ring
        rw [H]; exact Nat.le_add_right _ _
      omega
    have : 8 * Z ≤ 2 * (τ * τ + 6 * τ + 1) := Nat.le_of_mul_le_mul_left h2 (by positivity)
    omega
  · -- j > μ ≥ 2: 4μc ≤ (μ + 1)(τ + μ + 1), as in `star_sharp`
    obtain ⟨i, rfl⟩ : ∃ i, j = μ + i := ⟨j - μ, by omega⟩
    have hi : 1 ≤ i := by omega
    have hc' := star_c_le_big hb hD1 hD hcD
    have h4c : 4 * μ * c ≤ (μ + 1) * (τ + μ + 1) := by
      have e1 : i * (4 * μ * c) ≤ (μ + 1) * (τ + μ + i) := by
        calc i * (4 * μ * c) = 4 * μ * (i * c) := by ring
          _ ≤ 4 * μ * (a * (μ + 1)) := Nat.mul_le_mul_left _ hc'
          _ = (μ + 1) * (4 * μ * a) := by ring
          _ ≤ (μ + 1) * (τ + μ + i) := Nat.mul_le_mul_left _ (by omega)
      have e2 : (μ + 1) * (τ + μ + i) ≤ i * ((μ + 1) * (τ + μ + 1)) := by
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        have : (i' + 1) * ((μ + 1) * (τ + μ + 1)) =
            (μ + 1) * (τ + μ + (i' + 1)) + i' * ((μ + 1) * (τ + μ)) := by ring
        omega
      exact Nat.le_of_mul_le_mul_left (le_trans e1 e2) (by omega)
    have h2 : μ * μ * (4 * Z) ≤ μ * μ * (τ * τ + 6 * τ + 1) := by
      have e1 : μ * μ * (4 * Z) = 4 * μ * a + τ * (4 * μ * c) := by
        have : μ * μ * (4 * Z) = 4 * μ * (Z * μ) := by ring
        rw [this, ← hZ]; ring
      have e2 : 4 * μ * a ≤ 4 * μ * τ := Nat.mul_le_mul_left _ haτ
      have e3 : τ * (4 * μ * c) ≤ τ * ((μ + 1) * (τ + μ + 1)) := Nat.mul_le_mul_left _ h4c
      have e4 : 4 * μ * τ + τ * ((μ + 1) * (τ + μ + 1)) ≤ μ * μ * (τ * τ + 6 * τ + 1) := by
        obtain ⟨n, rfl⟩ : ∃ n, μ = n + 2 := ⟨μ - 2, by omega⟩
        have H : (n + 2) * (n + 2) * (τ * τ + 6 * τ + 1) =
            4 * (n + 2) * τ + τ * ((n + 2 + 1) * (τ + (n + 2) + 1)) +
            (n * n * τ * τ + 5 * n * n * τ + n * n + 3 * n * τ * τ + 14 * n * τ + 4 * n +
              τ * τ + 7 * τ + 4) := by ring
        rw [H]; exact Nat.le_add_right _ _
      omega
    exact Nat.le_of_mul_le_mul_left h2 (by positivity)

/-- **Brief 63 (notes/sharp-bound.md, Thm 3): if (★) holds with Z odd, gcd(a, Z) = 1 and τ ≥ 3,
then 4Z ≤ τ² + 6τ + 1.** -/
theorem star_exc_bound {τ a b c k μ Z : ℕ} (hτ : 3 ≤ τ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hk : 1 ≤ k) (hμ : 1 ≤ μ) (hE : 4 * μ * k * a * b * c = μ * a + μ * c + a * b + τ * b * c)
    (hZ : a + τ * c = Z * μ) (hodd : Z % 2 = 1) (hcop : Nat.Coprime a Z) :
    4 * Z ≤ τ * τ + 6 * τ + 1 := by
  have haτ := star_a_le ha hb hc hk hμ hE
  obtain ⟨j, D, hj1, hD1, hj, hD, hcD⟩ := star_jD ha hb hc hE
  obtain ⟨m, g, hm1, hg1, hjc, hmg⟩ := star_mg ha hμ hD1 hD hcD hZ hcop
  have h4a : 4 * μ * a ≤ τ + j := by
    have : 4 * μ * a ≤ 4 * μ * k * a := by
      have := Nat.mul_le_mul_left (4 * μ * a) hk; nlinarith
    omega
  have hjZ : μ * (j * Z) = a * (τ + j) + τ * g := by
    calc μ * (j * Z) = j * (Z * μ) := by ring
      _ = j * (a + τ * c) := by rw [hZ]
      _ = a * j + τ * (j * c) := by ring
      _ = a * j + τ * (a + g) := by rw [hjc]
      _ = a * (τ + j) + τ * g := by ring
  have hgdvd : g ∣ μ * μ * (j + 1) := ⟨m, by rw [← hmg]; ring⟩
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · -- j = 1: 4μka = τ + 1
    obtain rfl : j = 1 := by omega
    have hX : τ + 1 = 4 * μ * (k * a) := by rw [← hj]; ring
    have hY : a * (τ + 1) = 4 * μ * (k * a * a) := by rw [hX]; ring
    rcases Nat.lt_or_ge μ 3 with hμ3 | hμ3
    · interval_cases μ
      · -- μ = 1: g ∣ 2
        have hg2 : g ≤ 2 := Nat.le_of_dvd (by norm_num) hgdvd
        interval_cases g
        · -- Z = a(τ + 1) + τ
          have h1 : 4 * a * (τ + 1) ≤ (τ + 1) * (τ + 1) := Nat.mul_le_mul_right _ (by omega)
          nlinarith
        · -- Z = 4ka² + 2τ is even
          have : 1 * (1 * Z) = 4 * 1 * (k * a * a) + τ * 2 := by rw [hjZ, ← hY]
          omega
      · -- μ = 2: g ∣ 8, τ odd
        have hg8 : g ≤ 8 := Nat.le_of_dvd (by norm_num) hgdvd
        have hτo : τ % 2 = 1 := by omega
        interval_cases g <;> try omega
        -- g = 2: 2Z = a(τ + 1) + 2τ, 8a ≤ τ + 1
        have h1 : 2 * a * (τ + 1) ≤ (τ + 1) * (τ + 1) := Nat.mul_le_mul_right _ (by omega)
        nlinarith
    · -- μ ≥ 3: size alone
      exact exc_case_j1_big hμ3 hD1 hD hcD hZ h4a
  · rcases Nat.lt_or_ge μ 2 with hμ2 | hμ2
    · -- μ = 1, j ≥ 2
      obtain rfl : μ = 1 := by omega
      rcases Nat.lt_or_ge c 2 with hc2 | hc2
      · obtain rfl : c = 1 := by omega
        nlinarith
      · have hg : g ≤ j + 1 := by
          have := Nat.le_of_dvd (by omega) hgdvd; simpa using this
        have hjτ : j ≤ τ + 1 := by
          have : j * 2 ≤ j * c := Nat.mul_le_mul_left _ hc2
          omega
        -- 4jZ ≤ (τ + j)² + 4τ(j + 1)
        have hjZ' : 4 * (j * Z) ≤ (τ + j) * (τ + j) + 4 * τ * (j + 1) := by
          have e1 : 4 * a * (τ + j) ≤ (τ + j) * (τ + j) := Nat.mul_le_mul_right _ (by omega)
          have e2 : τ * g ≤ τ * (j + 1) := Nat.mul_le_mul_left _ hg
          linarith
        have hP : (τ + j) * (τ + j) + 4 * τ * (j + 1) ≤ j * (τ * τ + 6 * τ + 1) := by
          -- j = 2 forces 4ka = τ + 2, so τ ≡ 2 (mod 4) and τ ≥ 6
          refine exc_poly_mu1 hτ hj2 hjτ (fun h => ?_)
          subst h
          have : τ + 2 = 4 * (k * a) := by rw [← hj]; ring
          omega
        have : j * (4 * Z) ≤ j * (τ * τ + 6 * τ + 1) := by
          have : 1 * (j * Z) = j * Z := by ring
          linarith
        exact Nat.le_of_mul_le_mul_left this (by omega)
    · exact exc_case_mu2 hb hj2 hμ2 hD1 hD hcD hZ h4a haτ

/-- The bound is attained for τ = 4s − 1: (μ, k, a, b, c) = (1, 1, s, 2s + 1, s + 1),
Z = 4s² + τ = (τ² + 6τ + 1)/4, which is odd and prime to a = s. -/
theorem star_exc_attained (s : ℕ) (hs : 1 ≤ s) :
    let τ := 4 * s - 1
    let Z := 4 * s * s + τ
    4 * 1 * 1 * s * (2 * s + 1) * (s + 1) =
        1 * s + 1 * (s + 1) + s * (2 * s + 1) + τ * (2 * s + 1) * (s + 1) ∧
      s + τ * (s + 1) = Z * 1 ∧ 4 * Z = τ * τ + 6 * τ + 1 ∧ Z % 2 = 1 ∧ Nat.Coprime s Z := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have e : 4 * (t + 1) - 1 = 4 * t + 3 := by omega
  simp only [e]
  have h2 : 4 * (t + 1) * (t + 1) + (4 * t + 3) = 2 * (2 * (t + 1) * (t + 1) + 2 * t + 1) + 1 := by
    ring
  refine ⟨by ring, by ring, by ring, by omega, ?_⟩
  -- Z = t + (4t + 7)(t + 1), and gcd(t + 1, t) = 1
  have hZ : 4 * (t + 1) * (t + 1) + (4 * t + 3) = t + (4 * t + 7) * (t + 1) := by ring
  rw [hZ, Nat.coprime_add_mul_right_right]
  exact Nat.coprime_comm.mp (by simp)

/-! ## The threshold for hardness -/

/-- For τ ≥ 3, a prime ℓ with 4ℓ > τ² + 6τ + 1 divides neither 4 nor τ, and (★) has no solution
with Z a positive power of ℓ. -/
theorem exc_starFree {τ ℓ : ℕ} (hτ : 3 ≤ τ) (hℓ : ℓ.Prime)
    (hB : τ * τ + 6 * τ + 1 < 4 * ℓ) : ¬ ℓ ∣ 4 ∧ ¬ ℓ ∣ τ ∧ StarFree τ ℓ := by
  have hτℓ : τ < ℓ := by nlinarith
  have hℓ2 : ℓ ≠ 2 := by rintro rfl; nlinarith
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have := Nat.le_of_dvd (by norm_num) h
    have := hℓ.two_le
    interval_cases ℓ <;> norm_num at hℓ <;> omega
  · have := Nat.le_of_dvd (by omega) h; omega
  · intro a b c k μ Z ha hb hc hk hμ hE hZ hℓZ ⟨t, ht⟩
    have haτ := star_a_le ha hb hc hk hμ hE
    have hZ0 : 0 < Z := Nat.pos_of_ne_zero (by rintro rfl; simp at hZ; omega)
    have hodd : Z % 2 = 1 := by
      have hℓo : ℓ % 2 = 1 := by
        rcases hℓ.eq_two_or_odd with h | h
        · exact absurd h hℓ2
        · exact h
      rw [ht, Nat.pow_mod, hℓo, Nat.one_pow]
    have hcop : Nat.Coprime a Z := by
      rw [ht]
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, hℓ.coprime_iff_not_dvd]
      intro h; have := Nat.le_of_dvd (by omega) h; omega
    have := Nat.le_of_dvd hZ0 hℓZ
    have := star_exc_bound hτ ha hb hc hk hμ hE hZ hodd hcop
    omega

/-- **Brief 63's headline: for every τ ≥ 3 and every prime ℓ with 4ℓ > τ² + 6τ + 1, both
ξ_ℓ(τ) and ξ_ℓ(τ⁻¹) lie in no witness class.** For τ ≡ 3 (mod 4) with (τ² + 6τ + 1)/4 prime the
threshold is attained (`star_exc_attained`), so no better bound of this form holds there. -/
theorem tau_hard_exc {τ ℓ : ℕ} (hτ : 3 ≤ τ) (hℓ : ℓ.Prime)
    (hB : τ * τ + 6 * τ + 1 < 4 * ℓ) : NoWitnessAt ℓ τ ∧ NoWitnessAtInv ℓ τ :=
  let h := exc_starFree hτ hℓ hB
  hard_of_starFree hℓ h.1 h.2.1 h.2.2

/-- Brief 37's corollary with the exceptional-prime threshold. -/
theorem tau_infinite_primes_no_small_witness_exc {τ ℓ Q : ℕ} (hτ : 3 ≤ τ) (hℓ : ℓ.Prime)
    (hB : τ * τ + 6 * τ + 1 < 4 * ℓ) (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ τ [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  infinite_primes_no_small_witness hℓ (exc_starFree hτ hℓ hB).2.1 hQ hQℓ
    (tau_hard_exc hτ hℓ hB).1 X

/-- The inverse point, with the exceptional-prime threshold. -/
theorem tau_inv_infinite_primes_no_small_witness_exc {τ ℓ Q : ℕ} (hτ : 3 ≤ τ) (hℓ : ℓ.Prime)
    (hB : τ * τ + 6 * τ + 1 < 4 * ℓ) (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ τ * p ≡ 1 [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  infinite_primes_no_small_witness_inv hℓ (exc_starFree hτ hℓ hB).2.1 hQ hQℓ
    (tau_hard_exc hτ hℓ hB).2 X

/-- The new threshold improves brief 59's: τ² + 6τ + 1 ≤ (τ + 1)(3τ + 1). -/
theorem exc_le_sharp (τ : ℕ) : τ * τ + 6 * τ + 1 ≤ (τ + 1) * (3 * τ + 1) := by nlinarith

end Xi5
