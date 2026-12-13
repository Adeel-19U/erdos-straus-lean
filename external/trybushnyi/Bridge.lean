import ErdosStraus.Uniform.Stage2
import ErdosStraus.BoxA.StageZ
/-!
# Bridge from Trybushnyi's 3/4 theorem to this project's `ES`

Compiled inside Trybushnyi's Lean supplement (arXiv:2611.14167; Lean 4.22, Mathlib v4.22) by the
workflow `trybushnyi.yml`; see `README.md` here. Nothing of theirs is copied: the theorems used are
`ErdosStraus.BoxA.erdos_straus_EK_uniformZ` (Theorem A(a)) and
`ErdosStraus.Uniform.erdos_straus_EK_uniform` (Theorem A(b)) of their package.

* `ES n`: this project's definition, copied word for word from `ErdosStraus/Basic.lean`
  (`4·x·y·z = n·(y·z + x·z + x·y)` with positive `x, y, z`).
* `MyRep`, `MyEK`, `MycU`: their audit file's definitions (`ImprovedStatementAudit.lean`), copied;
  `MyEK = EKu` and `MycU = cU` by `rfl`. (Their audit file is not a module, so it cannot be imported.)
* `ES_iff_MyRep`: `ES n ↔ MyRep 4 n` for every `n` (also `n = 0`, where both are false).
* `EK4_eq`: `MyEK 4 N = #{2 ≤ n ≤ N : ¬ ES n}`.
* `main_bound_full_ES'`, `main_bound_ES'`: Theorem A at `K = 4` with our `ES`;
  `main_bound_8689`: `#{2 ≤ n ≤ N : ¬ ES n} ≤ N·exp(−(log N)^{3/4}/8689)` once `⌊log₂ N⌋ ≥ 2⁶⁴`.
-/

namespace ESBridge

/-- This project's `ES` (`ErdosStraus/Basic.lean`), verbatim: 4/n = 1/x + 1/y + 1/z without division. -/
def ES (n : Nat) : Prop :=
  ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (y * z + x * z + x * y)

/-- Their `MyRep` (`ImprovedStatementAudit.lean`), verbatim. -/
def MyRep (K n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (K : ℚ) / (n : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)

open Classical in
/-- Their `MyEK` (`ImprovedStatementAudit.lean`), verbatim. -/
noncomputable def MyEK (K N : ℕ) : ℕ := ((Finset.Icc 2 N).filter fun (n : ℕ) =>
  ¬ ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    (K : ℚ) / (n : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)).card

example : ErdosStraus.Uniform.EKu = MyEK := rfl

/-- Their `MycU`, verbatim: `1/(24 M^{1/4})`. -/
noncomputable def MycU (M : ℕ) : ℝ := 1 / (24 * (M : ℝ) ^ ((1 : ℝ) / 4))

example : ErdosStraus.Uniform.cU = MycU := rfl

/-- For positive `n, x, y, z`, the division-free equation is the rational one. -/
theorem eq_iff_rat {n x y z : ℕ} (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    4 * x * y * z = n * (y * z + x * z + x * y) ↔
      (4 : ℚ) / (n : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  have hn' : (n : ℚ) ≠ 0 := by positivity
  have hx' : (x : ℚ) ≠ 0 := by positivity
  have hy' : (y : ℚ) ≠ 0 := by positivity
  have hz' : (z : ℚ) ≠ 0 := by positivity
  rw [div_add_div _ _ hx' hy', div_add_div _ _ (mul_ne_zero hx' hy') hz',
    div_eq_div_iff hn' (mul_ne_zero (mul_ne_zero hx' hy') hz')]
  constructor
  · intro h
    have h' : ((4 * x * y * z : ℕ) : ℚ) = ((n * (y * z + x * z + x * y) : ℕ) : ℚ) := by rw [h]
    push_cast at h'
    linear_combination h'
  · intro h
    have h' : ((4 * x * y * z : ℕ) : ℚ) = ((n * (y * z + x * z + x * y) : ℕ) : ℚ) := by
      push_cast
      linear_combination h
    exact_mod_cast h'

/-- **Bridge.** Our `ES n` is their `MyRep 4 n`, for every `n` (for `n = 0` both are false). -/
theorem ES_iff_MyRep (n : ℕ) : ES n ↔ MyRep 4 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor
    · rintro ⟨x, y, z, hx, hy, hz, h⟩
      have : 0 < 4 * x * y * z := by positivity
      omega
    · rintro ⟨x, y, z, hx, hy, hz, h⟩
      have : (0 : ℚ) < 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by positivity
      simp only [one_div] at this
      simp at h
      linarith
  · constructor
    · rintro ⟨x, y, z, hx, hy, hz, h⟩
      exact ⟨x, y, z, hx, hy, hz, by exact_mod_cast (eq_iff_rat hn hx hy hz).mp h⟩
    · rintro ⟨x, y, z, hx, hy, hz, h⟩
      exact ⟨x, y, z, hx, hy, hz, (eq_iff_rat hn hx hy hz).mpr (by exact_mod_cast h)⟩

open Classical in
/-- `E₄(N)` in their sense is the number of `2 ≤ n ≤ N` with `¬ ES n` in ours. -/
theorem EK4_eq (N : ℕ) : MyEK 4 N = ((Finset.Icc 2 N).filter fun n => ¬ ES n).card := by
  unfold MyEK
  congr 1
  apply Finset.filter_congr
  intro n _
  rw [ES_iff_MyRep]
  rfl

open Classical in
/-- **Theorem A(a) at `K = 4`, with our `ES`**: once `⌊log₂ N⌋ ≥ 2⁶⁴`,
`#{2 ≤ n ≤ N : ¬ ES n} ≤ N exp(−(log N)^{3/4}/(24 · (2³⁴)^{1/4}))`. -/
theorem main_bound_full_ES' (N : ℕ) (hn : 2 ^ 64 ≤ Nat.log 2 N) :
    ((((Finset.Icc 2 N).filter fun n => ¬ ES n).card : ℕ) : ℝ)
      ≤ (N : ℝ) * Real.exp (-MycU (2 ^ 32 * 4) * Real.log (N : ℝ) ^ ((3 : ℝ) / 4)) := by
  rw [← EK4_eq]
  refine ErdosStraus.BoxA.erdos_straus_EK_uniformZ 4 le_rfl N (le_trans (by norm_num) hn)
    (by omega) ?_
  calc 2 ^ 85 * 4 ≤ (2 ^ 64) ^ 3 := by norm_num
    _ ≤ (Nat.log 2 N) ^ 3 := Nat.pow_le_pow_left hn 3

open Classical in
/-- **Theorem A(b) at `K = 4`, with our `ES`**: once `⌊log₂ N⌋ ≥ 2⁵⁹`,
`#{2 ≤ n ≤ N : ¬ ES n} ≤ N exp(−(log N)^{3/4}/(24 · (2³⁹)^{1/4}))`. -/
theorem main_bound_ES' (N : ℕ) (hn : 2 ^ 59 ≤ Nat.log 2 N) :
    ((((Finset.Icc 2 N).filter fun n => ¬ ES n).card : ℕ) : ℝ)
      ≤ (N : ℝ) * Real.exp (-MycU (2 ^ 37 * 4) * Real.log (N : ℝ) ^ ((3 : ℝ) / 4)) := by
  rw [← EK4_eq]
  refine ErdosStraus.Uniform.erdos_straus_EK_uniform 4 le_rfl N (le_trans (by norm_num) hn)
    (by omega) ?_
  calc 2 ^ 90 * 4 ≤ (2 ^ 59) ^ 3 := by norm_num
    _ ≤ (Nat.log 2 N) ^ 3 := Nat.pow_le_pow_left hn 3

/-- `1/8689 ≤ MycU (2³⁴)`, i.e. `24 · 2^{34/4} ≤ 8689` (`24 · 2^{8.5} ≈ 8688.5`). -/
theorem inv8689_le : (1 : ℝ) / 8689 ≤ MycU (2 ^ 32 * 4) := by
  unfold MycU
  have hq : ((2 ^ 32 * 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ 8689 / 24 := by
    have h0 : (0 : ℝ) ≤ ((2 ^ 32 * 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by positivity
    have h4 : (((2 ^ 32 * 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = ((2 ^ 32 * 4 : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    by_contra hc
    push_neg at hc
    have : ((8689 : ℝ) / 24) ^ (4 : ℕ) < (((2 ^ 32 * 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    rw [h4] at this
    norm_num at this
  have hpos : (0 : ℝ) < 24 * ((2 ^ 32 * 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by positivity
  rw [div_le_div_iff₀ (by norm_num) hpos]
  linarith

open Classical in
/-- **The headline form**: once `⌊log₂ N⌋ ≥ 2⁶⁴`,
`#{2 ≤ n ≤ N : ¬ ES n} ≤ N exp(−(log N)^{3/4}/8689)`. -/
theorem main_bound_8689 (N : ℕ) (hn : 2 ^ 64 ≤ Nat.log 2 N) :
    ((((Finset.Icc 2 N).filter fun n => ¬ ES n).card : ℕ) : ℝ)
      ≤ (N : ℝ) * Real.exp (-(Real.log (N : ℝ) ^ ((3 : ℝ) / 4)) / 8689) := by
  refine (main_bound_full_ES' N hn).trans ?_
  gcongr
  have hL : 0 ≤ Real.log (N : ℝ) ^ ((3 : ℝ) / 4) := by
    have : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
    positivity
  have := mul_le_mul_of_nonneg_right inv8689_le hL
  linarith

end ESBridge

#print axioms ESBridge.ES_iff_MyRep
#print axioms ESBridge.EK4_eq
#print axioms ESBridge.main_bound_full_ES'
#print axioms ESBridge.main_bound_ES'
#print axioms ESBridge.main_bound_8689
