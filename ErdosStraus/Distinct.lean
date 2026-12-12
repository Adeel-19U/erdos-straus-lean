module

public import ErdosStraus.Basic

@[expose] public section

/-!
# Distinct denominators

The usual statement asks for distinct x < y < z (and n > 2), as in Google DeepMind's
formal-conjectures (`Erdos242.erdos_242`). `ES` allows repeats, e.g. 4/6 = 1/3 + 1/6 + 1/6.
This file proves the two agree for n ≥ 3: `ES_iff_distinct`.

* n ≡ 0 (mod 4): 1/k = 1/(2k) + 1/(3k) + 1/(6k).
* n ≡ 2 (mod 4): 2/m = 1/p + 1/(t+1) + 1/(t(t+1)), with p = (m+1)/2 and t = mp.
* n odd: take any solution. If two denominators agree, the term 2/y is rewritten as
  1/(y/2) (y even, then the larger term split by 1/w = 1/(w+1) + 1/(w(w+1))) or as
  1/p + 1/(yp) with p = (y+1)/2 (y odd). The cases where this would create a new
  repeat are impossible for odd n ≥ 3.
-/

/-- 4/n = 1/x + 1/y + 1/z with 0 < x < y < z. -/
def ESd (n : Nat) : Prop :=
  ∃ x y z : Nat, 0 < x ∧ x < y ∧ y < z ∧ 4 * x * y * z = n * (y * z + x * z + x * y)

/-- A solution with distinct denominators is a solution. -/
theorem ESd.toES {n : Nat} (h : ESd n) : ES n := by
  obtain ⟨x, y, z, hx, hxy, hyz, e⟩ := h
  exact ⟨x, y, z, hx, by omega, by omega, e⟩

/-- Pairwise distinct positive denominators can be sorted. -/
theorem ESd_of_ne {n x y z : Nat} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h1 : x ≠ y) (h2 : y ≠ z) (h3 : x ≠ z) (e : 4 * x * y * z = n * (y * z + x * z + x * y)) :
    ESd n := by
  rcases Nat.lt_or_gt_of_ne h1 with a | a <;> rcases Nat.lt_or_gt_of_ne h2 with b | b <;>
    rcases Nat.lt_or_gt_of_ne h3 with c | c
  all_goals first
    | omega
    | exact ⟨x, y, z, hx, a, b, e⟩
    | exact ⟨x, z, y, hx, c, b, by grind⟩
    | exact ⟨y, x, z, hy, a, c, by grind⟩
    | exact ⟨y, z, x, hy, b, c, by grind⟩
    | exact ⟨z, x, y, hz, c, a, by grind⟩
    | exact ⟨z, y, x, hz, b, a, by grind⟩

/-- n = 4k: 4/(4k) = 1/(2k) + 1/(3k) + 1/(6k). -/
theorem ESd_four_mul (k : Nat) (hk : 0 < k) : ESd (4 * k) :=
  ⟨2 * k, 3 * k, 6 * k, by omega, by omega, by omega, by grind⟩

/-- n = 4k + 2: 4/n = 1/(k+1) + 1/(a+1) + 1/(a(a+1)) with a = (2k+1)(k+1). -/
theorem ESd_four_mul_add_two (k : Nat) (hk : 0 < k) : ESd (4 * k + 2) := by
  have ht : k + 1 < (2 * k + 1) * (k + 1) + 1 := by
    have : k + 1 ≤ (2 * k + 1) * (k + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have ht2 : (2 * k + 1) * (k + 1) + 1 < ((2 * k + 1) * (k + 1)) * ((2 * k + 1) * (k + 1) + 1) := by
    have h1 : 2 ≤ (2 * k + 1) * (k + 1) := by
      have : 3 * 1 ≤ (2 * k + 1) * (k + 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have := Nat.mul_le_mul_right ((2 * k + 1) * (k + 1) + 1) h1
    omega
  exact ⟨k + 1, (2 * k + 1) * (k + 1) + 1, ((2 * k + 1) * (k + 1)) * ((2 * k + 1) * (k + 1) + 1),
    by omega, ht, ht2, by grind⟩

/-- n = 4k + 3: 4/n = 1/(k+1) + 1/(a+1) + 1/(a(a+1)) with a = n(k+1). -/
theorem ESd_four_mul_add_three (k : Nat) : ESd (4 * k + 3) := by
  have ha : (4 * k + 3) * 1 ≤ (4 * k + 3) * (k + 1) := Nat.mul_le_mul_left _ (by omega)
  have hk1 : k + 1 ≤ (4 * k + 3) * (k + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hb : (4 * k + 3) * (k + 1) + 1 < ((4 * k + 3) * (k + 1)) * ((4 * k + 3) * (k + 1) + 1) := by
    have := Nat.mul_le_mul_right ((4 * k + 3) * (k + 1) + 1) (show 2 ≤ (4 * k + 3) * (k + 1) by omega)
    omega
  exact ⟨k + 1, (4 * k + 3) * (k + 1) + 1, ((4 * k + 3) * (k + 1)) * ((4 * k + 3) * (k + 1) + 1),
    by omega, by omega, hb, by grind⟩

/-- No positive n satisfies n(2y + 1) = 2y(y + 1). -/
theorem no_sol₁ (n y : Nat) (hn : 0 < n) : n * (2 * y + 1) ≠ 2 * y * (y + 1) := by
  intro h
  rcases Nat.lt_or_ge y n with a | a
  rotate_left
  · have := Nat.mul_le_mul_right (2 * y + 1) a
    have : y * (2 * y + 1) < 2 * y * (y + 1) ∨ y = 0 := by
      rcases Nat.eq_zero_or_pos y with h0 | h0
      · exact Or.inr h0
      · left; have : y * (2 * y + 1) + y = 2 * y * (y + 1) := by grind
        omega
    rcases this with b | b
    · omega
    · subst b; simp at h; omega
  · have := Nat.mul_le_mul_right (2 * y + 1) (show y + 1 ≤ n by omega)
    have : (y + 1) * (2 * y + 1) = 2 * y * (y + 1) + (y + 1) := by grind
    omega

/-- For odd y ≥ 3, no n satisfies n(y + 2) = 2y(y + 1). -/
theorem no_sol₂ (n y : Nat) (hy : 3 ≤ y) (ho : y % 2 = 1) : n * (y + 2) ≠ 2 * y * (y + 1) := by
  intro h
  rcases Nat.lt_or_ge (2 * y - 2) n with a | a
  rotate_left
  · have := Nat.mul_le_mul_right (y + 2) a
    have : (2 * y - 2) * (y + 2) + 4 = 2 * y * (y + 1) := by
      obtain ⟨j, rfl⟩ : ∃ j, y = j + 3 := ⟨y - 3, by omega⟩
      rw [show 2 * (j + 3) - 2 = 2 * j + 4 by omega]; grind
    omega
  · rcases Nat.lt_or_ge n (2 * y) with b | b
    · obtain rfl : n = 2 * y - 1 := by omega
      obtain ⟨j, rfl⟩ : ∃ j, y = j + 3 := ⟨y - 3, by omega⟩
      rw [show 2 * (j + 3) - 1 = 2 * j + 5 by omega] at h
      have : (2 * j + 5) * (j + 3 + 2) = 2 * (j + 3) * (j + 3 + 1) + (j + 1) := by grind
      omega
    · have := Nat.mul_le_mul_right (y + 2) b
      have : 2 * y * (y + 2) = 2 * y * (y + 1) + 2 * y := by grind
      omega

/-- Core case: 4xy = n(y + 2x), i.e. 4/n = 1/x + 2/y, with n odd, n ≥ 3. -/
theorem ESd_of_double {n x y : Nat} (hn : 3 ≤ n) (ho : n % 2 = 1) (hx : 0 < x) (hy : 0 < y)
    (e : 4 * x * y = n * (y + 2 * x)) : ESd n := by
  obtain ⟨w, rfl⟩ | ⟨j, rfl⟩ : (∃ w, y = 2 * w) ∨ (∃ j, y = 2 * j + 1) := by
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · exact Or.inl ⟨y / 2, by omega⟩
    · exact Or.inr ⟨y / 2, by omega⟩
  · -- y = 2w: 4/n = 1/x + 1/w
    have hw : 0 < w := by omega
    have e2 : 4 * x * w = n * (w + x) := by
      have : 2 * (4 * x * w) = 2 * (n * (w + x)) := by grind
      omega
    rcases Nat.lt_trichotomy x w with c | c | c
    · refine ESd_of_ne hx ((show 0 < w + 1 by omega)) (Nat.mul_pos hw ((show 0 < w + 1 by omega))) (by omega)
        (?_ : w + 1 ≠ w * (w + 1)) (?_ : x ≠ w * (w + 1)) ?_
      · intro h; have := Nat.mul_le_mul_right (w + 1) (show 2 ≤ w by omega); omega
      · intro h; have := Nat.le_mul_of_pos_right w ((show 0 < w + 1 by omega)); omega
      · have : 4 * x * (w + 1) * (w * (w + 1)) = (4 * x * w) * ((w + 1) * (w + 1)) := by grind
        rw [this, e2]; grind
    · subst c
      have : 2 * (2 * x) = n * 2 := by
        have : x * (2 * (2 * x)) = x * (n * 2) := by grind
        exact Nat.eq_of_mul_eq_mul_left hx this
      omega
    · refine ESd_of_ne hw ((show 0 < x + 1 by omega)) (Nat.mul_pos hx ((show 0 < x + 1 by omega))) (by omega)
        (?_ : x + 1 ≠ x * (x + 1)) (?_ : w ≠ x * (x + 1)) ?_
      · intro h; have := Nat.mul_le_mul_right (x + 1) (show 2 ≤ x by omega); omega
      · intro h; have := Nat.le_mul_of_pos_right x ((show 0 < x + 1 by omega)); omega
      · have : 4 * w * (x + 1) * (x * (x + 1)) = (4 * x * w) * ((x + 1) * (x + 1)) := by grind
        rw [this, e2]; grind
  · -- y = 2j + 1: 2/y = 1/p + 1/(y p), p = j + 1
    have hj : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0
        have : n * (1 + 2 * x) < 2 * (1 + 2 * x) := by
          have : 4 * x < 2 * (1 + 2 * x) := by omega
          grind
        have := Nat.mul_le_mul_right (1 + 2 * x) hn
        omega
      · exact h0
    have hq : j + 1 < (2 * j + 1) * (j + 1) := by
      have := Nat.mul_le_mul_right (j + 1) (show 3 ≤ 2 * j + 1 by omega); omega
    refine ESd_of_ne hx ((show 0 < j + 1 by omega)) (Nat.mul_pos (show 0 < 2 * j + 1 by omega) ((show 0 < j + 1 by omega)))
      ?_ (by omega) ?_ ?_
    · intro h; subst h
      apply no_sol₁ n (2 * j + 1) (by omega)
      have : 4 * (j + 1) * (2 * j + 1) = n * (2 * j + 1 + 2 * (j + 1)) := e
      grind
    · intro h; subst h
      apply no_sol₂ n (2 * j + 1) (by omega) (by omega)
      have h' : 4 * ((2 * j + 1) * (j + 1)) * (2 * j + 1) =
          n * (2 * j + 1 + 2 * ((2 * j + 1) * (j + 1))) := e
      have : (2 * j + 1) * (n * (2 * j + 1 + 2)) = (2 * j + 1) * (2 * (2 * j + 1) * (2 * j + 1 + 1)) := by
        grind
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    · have : 4 * x * (j + 1) * ((2 * j + 1) * (j + 1)) = (4 * x * (2 * j + 1)) * ((j + 1) * (j + 1)) := by
        grind
      rw [this, e]; grind

/-- For odd n ≥ 3, any solution gives one with distinct denominators. -/
theorem ESd_of_ES_odd {n : Nat} (hn : 3 ≤ n) (ho : n % 2 = 1) (h : ES n) : ESd n := by
  obtain ⟨x, y, z, hx, hy, hz, e⟩ := h
  by_cases h1 : x = y
  · subst h1
    -- 4/n = 2/x + 1/z: the double is x, the single is z
    by_cases h3 : x = z
    · subst h3
      have : x * (x * (4 * x)) = x * (x * (3 * n)) := by grind
      have := Nat.eq_of_mul_eq_mul_left hx (Nat.eq_of_mul_eq_mul_left hx this)
      omega
    · exact ESd_of_double hn ho hz hx (by
        have : x * (4 * z * x) = x * (n * (x + 2 * z)) := by grind
        exact Nat.eq_of_mul_eq_mul_left hx this)
  · by_cases h2 : y = z
    · subst h2
      exact ESd_of_double hn ho hx hy (by
        have : y * (4 * x * y) = y * (n * (y + 2 * x)) := by grind
        exact Nat.eq_of_mul_eq_mul_left hy this)
    · by_cases h3 : x = z
      · subst h3
        exact ESd_of_double hn ho hy hx (by
          have : x * (4 * y * x) = x * (n * (x + 2 * y)) := by grind
          exact Nat.eq_of_mul_eq_mul_left hx this)
      · exact ESd_of_ne hx hy hz h1 h2 h3 e

/-- **For n ≥ 3, repeats make no difference**: `ES n` iff a solution with x < y < z exists. -/
theorem ES_iff_distinct {n : Nat} (hn : 3 ≤ n) : ES n ↔ ESd n := by
  refine ⟨fun h => ?_, ESd.toES⟩
  rcases Nat.mod_two_eq_zero_or_one n with ho | ho
  · rcases Nat.mod_two_eq_zero_or_one (n / 2) with h4 | h4
    · have := ESd_four_mul (n / 4) (by omega)
      rwa [show 4 * (n / 4) = n by omega] at this
    · have := ESd_four_mul_add_two (n / 4) (by omega)
      rwa [show 4 * (n / 4) + 2 = n by omega] at this
  · exact ESd_of_ES_odd hn ho h

/-- The distinct-denominator statement with fractions, in the exact form used by
formal-conjectures' `Erdos242.erdos_242`. -/
theorem ES_iff_distinct_rat {n : Nat} (hn : 3 ≤ n) :
    ES n ↔ ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z := by
  rw [ES_iff_distinct hn]
  constructor
  · rintro ⟨x, y, z, hx, hxy, hyz, e⟩
    exact ⟨x, y, z, hx, hxy, hyz, (eq_iff_rat (by omega) hx (by omega) (by omega)).mp e⟩
  · rintro ⟨x, y, z, hx, hxy, hyz, e⟩
    exact ⟨x, y, z, hx, hxy, hyz, (eq_iff_rat (by omega) hx (by omega) (by omega)).mpr e⟩
