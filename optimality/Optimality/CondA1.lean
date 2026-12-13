import Optimality.CondHe

/-!
# Brief 60's small facts on `a = 1` conditions, in Lean (Brief 65)

From `notes/a-one.md` (Brief 60, branch `research-notes`), §1.1 and §1.3. Notation as in
`CondFamilies.lean`: `C(II, e, a)` is `CondII e a n`, `C(I, e, a)` is `CondI e a n`.

1. `condII_one_of_pm1`, `condI_one_of_pm1`: a condition `C(T, e, a)` with divisor `d` gives
   `C(T, e, 1)` at the same `e` whenever `a ≡ ±1` or `d ≡ ±1 (mod e)`.
2. `condII_three_one`, `condI_three_one`, `cond_three_one`: for `n ≡ 1 (mod 3)` (in particular every
   `n` in Mordell's classes) `C(T, 3, a) ⇒ C(T, 3, 1)`, because `3 ∤ N`, so `{a, d} ≡ {1, 2} (mod 3)`.
3. The factorisation forms:
   * `condII_one_iff`: `C(II, e, 1) ⟺ ∃ k m ≥ 1, m n + 1 = (4km − 1)(em − 1)`;
   * `condI_one_iff`: `C(I, e, 1) ⟺ ∃ m j ≥ 1, e n + 1 = (me − 1)(je − 1) ∧ 4 ∣ je − 1`;
   * `condI_one_iff'`: the same as `n + m + j = m j e ∧ 4 ∣ je − 1` (the note's `p = mje − m − j`).
   No hypotheses on `n` or `e` are needed (`e = 0` makes both sides false).
4. `HypHe3` ((H_e) with `e = 3` alone) and `HypHe3Any` (some `a > 0` with `C(T, 3, a)`):
   `hypHe3_iff_any` shows they are equivalent, so the `a = 1` restriction costs nothing at `e = 3`.
   Also `hypHe_of_hypHe3`: `HypHe3` is `HypHe` with the constant bound `3`.

`HypHe3` itself is false (Brief 60: e₁ = 3 for only about 76–80 % of primes, computed); it is stated
only to record that at `e = 3` the two versions coincide.
-/

namespace ErdosStrausOptimality
namespace CondFamilies

/-! ### 1. `a ≡ ±1` or `d ≡ ±1 (mod e)` gives an `a = 1` condition -/

/-- The core step on `N`: if `a ∣ N`, `d ∣ N / a`, `e ∣ a + d` and one of `a, d` is `≡ ±1 (mod e)`,
then `N` has a divisor `≡ −1 (mod e)` (stated as `d' ∣ N / 1`, `e ∣ 1 + d'`). -/
theorem one_of_pm1 {N e a d : ℕ} (haN : a ∣ N) (hd : d ∣ N / a) (hed : e ∣ a + d)
    (hpm : e ∣ a + 1 ∨ e ∣ d + 1 ∨ a ≡ 1 [MOD e] ∨ d ≡ 1 [MOD e]) :
    ∃ d', d' ∣ N / 1 ∧ e ∣ 1 + d' := by
  rw [Nat.div_one]
  have hdN : d ∣ N := by
    obtain ⟨c, hc⟩ := haN
    rcases Nat.eq_zero_or_pos a with h0 | ha
    · subst h0; simp at hc; subst hc; exact dvd_zero d
    · rw [hc, Nat.mul_div_cancel_left c ha] at hd
      rw [hc]; exact Dvd.dvd.mul_left hd a
  rcases hpm with h | h | h | h
  · exact ⟨a, haN, by rwa [Nat.add_comm]⟩
  · exact ⟨d, hdN, by rwa [Nat.add_comm]⟩
  · refine ⟨d, hdN, ?_⟩
    have h1 : a + d ≡ 1 + d [MOD e] := Nat.ModEq.add_right d h
    have h0 : a + d ≡ 0 [MOD e] := Nat.modEq_zero_iff_dvd.mpr hed
    exact Nat.modEq_zero_iff_dvd.mp (h1.symm.trans h0)
  · refine ⟨a, haN, ?_⟩
    have h1 : a + d ≡ a + 1 [MOD e] := Nat.ModEq.add_left a h
    have h0 : a + d ≡ 0 [MOD e] := Nat.modEq_zero_iff_dvd.mpr hed
    rw [Nat.add_comm]
    exact Nat.modEq_zero_iff_dvd.mp (h1.symm.trans h0)

/-- **`C(II, e, a)` with `a ≡ ±1` or `d ≡ ±1 (mod e)` gives `C(II, e, 1)`.** -/
theorem condII_one_of_pm1 {n e a d : ℕ} (h4 : 4 ∣ n + e) (haN : a ∣ (n + e) / 4)
    (hd : d ∣ (n + e) / 4 / a) (hed : e ∣ a + d)
    (hpm : e ∣ a + 1 ∨ e ∣ d + 1 ∨ a ≡ 1 [MOD e] ∨ d ≡ 1 [MOD e]) : CondII e 1 n :=
  ⟨h4, one_dvd _, one_of_pm1 haN hd hed hpm⟩

/-- **`C(I, e, a)` with `a ≡ ±1` or `d ≡ ±1 (mod e)` gives `C(I, e, 1)`.** -/
theorem condI_one_of_pm1 {n e a d : ℕ} (h4 : 4 ∣ e * n + 1) (haN : a ∣ (e * n + 1) / 4)
    (hd : d ∣ (e * n + 1) / 4 / a) (hed : e ∣ a + d)
    (hpm : e ∣ a + 1 ∨ e ∣ d + 1 ∨ a ≡ 1 [MOD e] ∨ d ≡ 1 [MOD e]) : CondI e 1 n :=
  ⟨h4, one_dvd _, one_of_pm1 haN hd hed hpm⟩

/-! ### 2. `e = 3`: every condition is an `a = 1` condition -/

/-- If `3 ∤ N`, `a ∣ N`, `d ∣ N / a` and `3 ∣ a + d`, then one of `a, d` is `≡ −1` or `a ≡ 1 (mod 3)`. -/
theorem three_pm1 {N a d : ℕ} (hN : ¬ 3 ∣ N) (haN : a ∣ N) (_hd : d ∣ N / a) (hed : 3 ∣ a + d) :
    3 ∣ a + 1 ∨ 3 ∣ d + 1 ∨ a ≡ 1 [MOD 3] ∨ d ≡ 1 [MOD 3] := by
  have ha3 : ¬ 3 ∣ a := fun h => hN (h.trans haN)
  have ha : a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases ha with ha | ha
  · exact Or.inr (Or.inr (Or.inl ha))
  · left; omega

/-- For `n ≡ 1 (mod 3)`, `3 ∤ (n + 3)/4` (when `4 ∣ n + 3`). -/
theorem not_three_dvd_II {n : ℕ} (hn : n % 3 = 1) (h4 : 4 ∣ n + 3) : ¬ 3 ∣ (n + 3) / 4 := by
  omega

/-- For `n ≡ 1 (mod 3)`, `3 ∤ (3n + 1)/4` (when `4 ∣ 3n + 1`). -/
theorem not_three_dvd_I {n : ℕ} (hn : n % 3 = 1) (h4 : 4 ∣ 3 * n + 1) : ¬ 3 ∣ (3 * n + 1) / 4 := by
  omega

/-- **`C(II, 3, a) ⇒ C(II, 3, 1)`** for `n ≡ 1 (mod 3)`. -/
theorem condII_three_one {n a : ℕ} (hn : n % 3 = 1) (h : CondII 3 a n) : CondII 3 1 n := by
  obtain ⟨h4, haN, d, hd, hed⟩ := h
  exact condII_one_of_pm1 h4 haN hd hed (three_pm1 (not_three_dvd_II hn h4) haN hd hed)

/-- **`C(I, 3, a) ⇒ C(I, 3, 1)`** for `n ≡ 1 (mod 3)`. -/
theorem condI_three_one {n a : ℕ} (hn : n % 3 = 1) (h : CondI 3 a n) : CondI 3 1 n := by
  obtain ⟨h4, haN, d, hd, hed⟩ := h
  exact condI_one_of_pm1 h4 haN hd hed (three_pm1 (not_three_dvd_I hn h4) haN hd hed)

/-- Every `n` in Mordell's classes is `≡ 1 (mod 3)`. -/
theorem EXC_mod3 {n : ℕ} (h : n % 840 ∈ EXC) : n % 3 = 1 := by
  have := EXC_mod24 h; omega

/-- **For `p` in Mordell's classes, `C(T, 3, a) ⇒ C(T, 3, 1)`** (both kinds). -/
theorem cond_three_one {p a : ℕ} (hexc : p % 840 ∈ EXC) (h : CondII 3 a p ∨ CondI 3 a p) :
    CondII 3 1 p ∨ CondI 3 1 p :=
  h.imp (condII_three_one (EXC_mod3 hexc)) (condI_three_one (EXC_mod3 hexc))

/-! ### 3. The factorisation forms of the `a = 1` conditions -/

/-- **Kind II as a factorisation:** `C(II, e, 1) ⟺ ∃ k m ≥ 1, m n + 1 = (4km − 1)(em − 1)`
(with `N = (n + e)/4 = k·d`, `d = em − 1`). -/
theorem condII_one_iff {n e : ℕ} :
    CondII e 1 n ↔ ∃ k m, 0 < k ∧ 0 < m ∧ m * n + 1 = (4 * k * m - 1) * (e * m - 1) := by
  constructor
  · rintro ⟨⟨N, hN⟩, -, d, hd, hed⟩
    have hN' : (n + e) / 4 = N := by omega
    rw [hN', Nat.div_one] at hd
    obtain ⟨m, hm⟩ := hed
    have he : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · subst h0; omega
      · exact h0
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; omega
      · exact h0
    have hNpos : 0 < N := by omega
    obtain ⟨k, hk⟩ := hd
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; omega
      · exact h0
    refine ⟨k, m, hk0, hm0, ?_⟩
    have hd' : d = e * m - 1 := by omega
    have h1 : 1 ≤ 4 * k * m := by
      have := Nat.mul_pos (Nat.mul_pos (by norm_num : 0 < 4) hk0) hm0; omega
    have h2 : 1 ≤ e * m := Nat.mul_pos he hm0
    -- m (n + e) = 4 k m d, and e m = d + 1
    have key : m * (n + e) = 4 * k * m * d := by rw [hN, hk]; ring
    rw [← hd']
    zify [h1] at key ⊢
    have hem : (e : ℤ) * m = d + 1 := by exact_mod_cast hm.symm.trans (by ring)
    linear_combination key - hem
  · rintro ⟨k, m, hk, hm, h⟩
    have he : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · subst h0; simp at h
      · exact h0
    have h1 : 1 ≤ 4 * k * m := by
      have := Nat.mul_pos (Nat.mul_pos (by norm_num : 0 < 4) hk) hm; omega
    have h2 : 1 ≤ e * m := Nat.mul_pos he hm
    -- m (n + e) = m · 4 k (e m − 1), so n + e = 4 k (e m − 1)
    have key : m * (n + e) = m * (4 * k * (e * m - 1)) := by
      zify [h1, h2] at h ⊢
      linear_combination h
    have hne : n + e = 4 * (k * (e * m - 1)) := by
      rw [Nat.eq_of_mul_eq_mul_left hm key]; ring
    refine ⟨⟨_, hne⟩, one_dvd _, e * m - 1, ?_, ?_⟩
    · rw [hne, Nat.mul_div_cancel_left _ (by norm_num), Nat.div_one]
      exact Dvd.intro_left k rfl
    · rw [show 1 + (e * m - 1) = e * m by omega]
      exact Dvd.intro m rfl

/-- **Kind I as a factorisation:** `C(I, e, 1) ⟺ ∃ m j ≥ 1, e n + 1 = (me − 1)(je − 1)` with
`4 ∣ je − 1` (with `N = (e n + 1)/4`, `d = me − 1`, `N/d = (je − 1)/4`). -/
theorem condI_one_iff {n e : ℕ} :
    CondI e 1 n ↔ ∃ m j, 0 < m ∧ 0 < j ∧ e * n + 1 = (m * e - 1) * (j * e - 1) ∧ 4 ∣ j * e - 1 := by
  constructor
  · rintro ⟨⟨N, hN⟩, -, d, hd, hed⟩
    have hN' : (e * n + 1) / 4 = N := by omega
    rw [hN', Nat.div_one] at hd
    obtain ⟨m, hm⟩ := hed
    have he : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · subst h0; omega
      · exact h0
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; omega
      · exact h0
    obtain ⟨c, hc⟩ := hd
    -- e n + 1 = 4 c d and d + 1 = e m, so e ∣ 4 c + 1
    have hsum : e * n + 1 + 4 * c = e * (m * 4 * c) := by
      have : e * n + 1 = 4 * c * d := by rw [hN, hc]; ring
      rw [this]
      zify at hm ⊢
      linear_combination (4 * (c : ℤ)) * hm
    have hej : e ∣ 4 * c + 1 := by
      have h1 : e ∣ e * n + (4 * c + 1) := ⟨m * 4 * c, by rw [← hsum]; ring⟩
      exact (Nat.dvd_add_right (Dvd.intro n rfl)).mp h1
    obtain ⟨j, hj⟩ := hej
    have hj0 : 0 < j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0; omega
      · exact h0
    refine ⟨m, j, hm0, hj0, ?_, ?_⟩
    · have hd' : m * e - 1 = d := by rw [Nat.mul_comm]; omega
      have hj' : j * e - 1 = 4 * c := by rw [Nat.mul_comm]; omega
      rw [hd', hj', hN, hc]; ring
    · exact ⟨c, by rw [Nat.mul_comm]; omega⟩
  · rintro ⟨m, j, hm, hj, h, ⟨c, hc⟩⟩
    have he : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · subst h0; simp at h
      · exact h0
    have h1 : 1 ≤ m * e := Nat.mul_pos hm he
    have hne : e * n + 1 = 4 * ((m * e - 1) * c) := by rw [h, hc]; ring
    refine ⟨⟨_, hne⟩, one_dvd _, m * e - 1, ?_, ?_⟩
    · rw [hne, Nat.mul_div_cancel_left _ (by norm_num), Nat.div_one]
      exact Dvd.intro c rfl
    · rw [show 1 + (m * e - 1) = e * m by rw [Nat.mul_comm e m]; omega]
      exact Dvd.intro m rfl

/-- **Kind I, the note's form `p = mje − m − j`:** `C(I, e, 1) ⟺ ∃ m j ≥ 1, n + m + j = m j e`
with `4 ∣ je − 1`. -/
theorem condI_one_iff' {n e : ℕ} :
    CondI e 1 n ↔ ∃ m j, 0 < m ∧ 0 < j ∧ n + m + j = m * j * e ∧ 4 ∣ j * e - 1 := by
  rw [condI_one_iff]
  constructor
  · rintro ⟨m, j, hm, hj, h, h4⟩
    have he : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · subst h0; simp at h
      · exact h0
    have h1 : 1 ≤ m * e := Nat.mul_pos hm he
    have h2 : 1 ≤ j * e := Nat.mul_pos hj he
    refine ⟨m, j, hm, hj, ?_, h4⟩
    have key : e * (n + m + j) = e * (m * j * e) := by
      zify [h1, h2] at h ⊢
      linear_combination h
    exact Nat.eq_of_mul_eq_mul_left he key
  · rintro ⟨m, j, hm, hj, h, h4⟩
    have he : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · subst h0; simp at h; omega
      · exact h0
    have h1 : 1 ≤ m * e := Nat.mul_pos hm he
    have h2 : 1 ≤ j * e := Nat.mul_pos hj he
    refine ⟨m, j, hm, hj, ?_, h4⟩
    have h' : (n : ℤ) + m + j = m * j * e := by exact_mod_cast h
    zify [h1, h2]
    linear_combination (e : ℤ) * h'

/-! ### 4. (H_e) at `e = 3` alone: `a = 1` costs nothing -/

/-- **(H_e) with `e = 3` alone**: every prime in Mordell's classes has `C(II, 3, 1)` or `C(I, 3, 1)`.
(False, by Brief 60's data; stated to compare with `HypHe3Any`.) -/
def HypHe3 : Prop :=
  ∀ p, p.Prime → p % 840 ∈ EXC → CondII 3 1 p ∨ CondI 3 1 p

/-- `e = 3` with `a` free: every prime in Mordell's classes has `C(T, 3, a)` for some `a > 0`. -/
def HypHe3Any : Prop :=
  ∀ p, p.Prime → p % 840 ∈ EXC → ∃ a, 0 < a ∧ (CondII 3 a p ∨ CondI 3 a p)

/-- Pointwise: for `p` in Mordell's classes, `C(T, 3, 1)` holds iff `C(T, 3, a)` holds for some
`a > 0`. -/
theorem cond_three_one_iff {p : ℕ} (hexc : p % 840 ∈ EXC) :
    (CondII 3 1 p ∨ CondI 3 1 p) ↔ ∃ a, 0 < a ∧ (CondII 3 a p ∨ CondI 3 a p) :=
  ⟨fun h => ⟨1, Nat.one_pos, h⟩, fun ⟨_, _, h⟩ => cond_three_one hexc h⟩

/-- **At `e = 3` the `a = 1` restriction costs nothing:** `HypHe3 ↔ HypHe3Any`. -/
theorem hypHe3_iff_any : HypHe3 ↔ HypHe3Any :=
  ⟨fun h p hp hexc => (cond_three_one_iff hexc).mp (h p hp hexc),
    fun h p hp hexc => (cond_three_one_iff hexc).mpr (h p hp hexc)⟩

/-- `HypHe3` is (H_e) with the constant bound `3`. -/
theorem hypHe_of_hypHe3 (h : HypHe3) : HypHe (fun _ => 3) := fun p hp hexc =>
  ⟨3, by norm_num, le_refl 3, h p hp hexc⟩

end CondFamilies
end ErdosStrausOptimality
