import ErdosStraus.Uniform.Stage2
import ErdosStraus.BoxA.StageZ
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Complex.ExponentialBounds
/-!
# The primes `p` with `¬ ES p` have relative density 0 among the primes

Compiled inside Trybushnyi's Lean supplement (arXiv:2611.14167; Lean 4.22, Mathlib v4.22) by the
workflow `trybushnyi.yml`. Uses their Theorem A(a) at `K = 4` (`ErdosStraus.BoxA.erdos_straus_EK_uniformZ`):
`E₄(N) ≤ N exp(−c (log N)^{3/4})`, `c = 1/(24·2^{34/4})`, once `⌊log₂ N⌋ ≥ 2⁶⁴`.

`Bridge.lean` cannot be imported (the workflow compiles it with `lake env lean`, which writes no
`.olean`), so its first part (`ES`, `ES_iff_MyRep`, `EK4_eq`, `main_bound_full_ES'`) is repeated here.

* `chebyshev_lower`: `N ≤ (⌊log₂ N⌋ + 1)(π(N) + 1) + 1` for every `N` (Chebyshev's lower bound,
  from `4ⁿ ≤ (2n+1)·C(2n, n)` and `C(2n, n) ≤ (2n)^{π(2n)}`; Mathlib v4.22 has no lower bound for `π`).
* `primes_not_ES_density_zero`: `#{p ≤ N prime : ¬ ES p} / π(N) → 0`.
* `primes_not_ES_isLittleO`: the same as `=o[atTop]`.
-/

open Filter Topology

namespace ESBridge

/-! ### Repeated from `Bridge.lean` -/

/-- This project's `ES` (`ErdosStraus/Basic.lean`), verbatim. -/
def ES (n : Nat) : Prop :=
  ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (y * z + x * z + x * y)

/-- Their `MyRep` (`ImprovedStatementAudit.lean`), verbatim. -/
def MyRep (K n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (K : ℚ) / (n : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)

open Classical in
/-- Their `MyEK`, verbatim. -/
noncomputable def MyEK (K N : ℕ) : ℕ := ((Finset.Icc 2 N).filter fun (n : ℕ) =>
  ¬ ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    (K : ℚ) / (n : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)).card

example : ErdosStraus.Uniform.EKu = MyEK := rfl

/-- Their `MycU`, verbatim. -/
noncomputable def MycU (M : ℕ) : ℝ := 1 / (24 * (M : ℝ) ^ ((1 : ℝ) / 4))

example : ErdosStraus.Uniform.cU = MycU := rfl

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
theorem EK4_eq (N : ℕ) : MyEK 4 N = ((Finset.Icc 2 N).filter fun n => ¬ ES n).card := by
  unfold MyEK
  congr 1
  apply Finset.filter_congr
  intro n _
  rw [ES_iff_MyRep]
  rfl

open Classical in
theorem main_bound_full_ES' (N : ℕ) (hn : 2 ^ 64 ≤ Nat.log 2 N) :
    ((((Finset.Icc 2 N).filter fun n => ¬ ES n).card : ℕ) : ℝ)
      ≤ (N : ℝ) * Real.exp (-MycU (2 ^ 32 * 4) * Real.log (N : ℝ) ^ ((3 : ℝ) / 4)) := by
  rw [← EK4_eq]
  refine ErdosStraus.BoxA.erdos_straus_EK_uniformZ 4 le_rfl N (le_trans (by norm_num) hn)
    (by omega) ?_
  calc 2 ^ 85 * 4 ≤ (2 ^ 64) ^ 3 := by norm_num
    _ ≤ (Nat.log 2 N) ^ 3 := Nat.pow_le_pow_left hn 3

/-! ### Chebyshev's lower bound for `π` -/

/-- `C(2n, n) ≤ (2n)^{π(2n)}` for `n ≥ 1`: each prime-power factor of `C(2n, n)` is at most `2n`. -/
theorem centralBinom_le_pow_primeCounting {n : ℕ} (hn : 0 < n) :
    n.centralBinom ≤ (2 * n) ^ Nat.primeCounting (2 * n) := by
  rw [← Nat.prod_pow_factorization_centralBinom n]
  rw [← Finset.prod_filter_of_ne (p := Nat.Prime)]
  · have hcard : ((Finset.range (2 * n + 1)).filter Nat.Prime).card = Nat.primeCounting (2 * n) := by
      rw [Nat.primeCounting, ← Nat.primesBelow_card_eq_primeCounting']
      rfl
    rw [← hcard]
    apply Finset.prod_le_pow_card
    intro p _
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.pow_factorization_choose_le (by omega)
  · intro p _ hp
    by_contra h
    apply hp
    rw [Nat.factorization_eq_zero_of_non_prime _ h, pow_zero]

/-- **Chebyshev's lower bound**, in base 2: `N ≤ (⌊log₂ N⌋ + 1)(π(N) + 1) + 1`. -/
theorem chebyshev_lower (N : ℕ) :
    N ≤ (Nat.log 2 N + 1) * (Nat.primeCounting N + 1) + 1 := by
  set k := Nat.log 2 N
  set n := N / 2
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · omega
  have hlt : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have h2n : 2 * n ≤ N := Nat.mul_div_le N 2
  have hπ : Nat.primeCounting (2 * n) ≤ Nat.primeCounting N := Nat.monotone_primeCounting h2n
  -- 2^{2n} = 4^n ≤ (2n+1) C(2n,n) ≤ 2^{k+1} (2^{k+1})^{π(2n)}
  have h1 : 2 ^ (2 * n) ≤ 2 ^ (k + 1) * (2 ^ (k + 1)) ^ Nat.primeCounting (2 * n) := by
    calc 2 ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
      _ ≤ (2 * n + 1) * n.centralBinom := by
          rw [Nat.centralBinom_eq_two_mul_choose]
          exact Nat.four_pow_le_two_mul_add_one_mul_central_binom n
      _ ≤ 2 ^ (k + 1) * (2 * n) ^ Nat.primeCounting (2 * n) :=
          Nat.mul_le_mul (by omega) (centralBinom_le_pow_primeCounting hn)
      _ ≤ 2 ^ (k + 1) * (2 ^ (k + 1)) ^ Nat.primeCounting (2 * n) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  rw [← pow_mul, ← pow_add] at h1
  have h2 : 2 * n ≤ k + 1 + (k + 1) * Nat.primeCounting (2 * n) :=
    (Nat.pow_le_pow_iff_right (by norm_num)).mp h1
  have h3 : (k + 1) * Nat.primeCounting (2 * n) ≤ (k + 1) * Nat.primeCounting N :=
    Nat.mul_le_mul_left _ hπ
  have h4 : N ≤ 2 * n + 1 := by omega
  nlinarith

/-! ### Density zero among primes -/

open Classical in
/-- The number of primes `p ≤ N` with `¬ ES p`. -/
noncomputable def badPrimes (N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter fun p => p.Prime ∧ ¬ ES p).card

open Classical in
theorem badPrimes_le (N : ℕ) :
    badPrimes N ≤ ((Finset.Icc 2 N).filter fun n => ¬ ES n).card := by
  unfold badPrimes
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp ⊢
  exact ⟨⟨hp.2.1.two_le, by omega⟩, hp.2.2⟩

/-- `exp(−c L^{3/4}) ≤ 24/(c⁴ L³)` for `c > 0`, `L ≥ 0` (from `x⁴/4! ≤ eˣ`). -/
theorem exp_neg_le {c L : ℝ} (hc : 0 < c) (hL : 0 < L) :
    Real.exp (-c * L ^ ((3 : ℝ) / 4)) ≤ 24 / (c ^ 4 * L ^ 3) := by
  have hx : 0 ≤ c * L ^ ((3 : ℝ) / 4) := by positivity
  have h4 : (c * L ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = c ^ 4 * L ^ 3 := by
    rw [mul_pow, ← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hL.le]
    norm_num
  have hexp := Real.pow_div_factorial_le_exp (c * L ^ ((3 : ℝ) / 4)) hx 4
  rw [h4] at hexp
  have hpos : 0 < c ^ 4 * L ^ 3 := by positivity
  rw [neg_mul, Real.exp_neg, le_div_iff₀ hpos]
  rw [inv_mul_le_iff₀ (Real.exp_pos _)]
  have : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [this, div_le_iff₀ (by norm_num)] at hexp
  linarith

theorem tendsto_log2 : Tendsto (fun N : ℕ => Nat.log 2 N) atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨2 ^ b, fun _ hN => Nat.le_log_of_pow_le (by norm_num) hN⟩

open Classical in
/-- The key estimate: for `⌊log₂ N⌋ ≥ 2⁶⁴`, `badPrimes N / π(N) ≤ B / ⌊log₂ N⌋`. -/
theorem ratio_le (N : ℕ) (hk : 2 ^ 64 ≤ Nat.log 2 N) :
    (badPrimes N : ℝ) / (Nat.primeCounting N : ℝ)
      ≤ (960 / MycU (2 ^ 32 * 4) ^ 4) / (Nat.log 2 N : ℝ) := by
  set k := Nat.log 2 N with hkdef
  set c := MycU (2 ^ 32 * 4) with hcdef
  have hc : 0 < c := by rw [hcdef]; unfold MycU; positivity
  have hk1 : 1 ≤ k := le_trans (Nat.one_le_two_pow) hk
  have hN2 : 2 ≤ N := by
    have : 2 ^ k ≤ N := Nat.pow_log_le_self 2 (by intro h; rw [h] at hkdef; simp at hkdef; omega)
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
      _ ≤ N := this
  have hπ1 : 1 ≤ Nat.primeCounting N := by
    have := Nat.monotone_primeCounting hN2
    simpa using this
  -- log N ≥ k/2
  have hlogN : (k : ℝ) / 2 ≤ Real.log N := by
    have hpow : ((2 : ℕ) ^ k : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have : Real.log ((2 : ℝ) ^ k) ≤ Real.log N :=
      Real.log_le_log (by positivity) (by exact_mod_cast hpow)
    rw [Real.log_pow] at this
    have := Real.log_two_gt_d9
    have hk0 : (0 : ℝ) ≤ k := by positivity
    nlinarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hL : 0 < Real.log N := by linarith
  -- upper bound for badPrimes
  have hbad : (badPrimes N : ℝ) ≤ N * (24 / (c ^ 4 * Real.log N ^ 3)) := by
    calc (badPrimes N : ℝ) ≤ ((((Finset.Icc 2 N).filter fun n => ¬ ES n).card : ℕ) : ℝ) := by
          exact_mod_cast badPrimes_le N
      _ ≤ N * Real.exp (-c * Real.log N ^ ((3 : ℝ) / 4)) := main_bound_full_ES' N hk
      _ ≤ N * (24 / (c ^ 4 * Real.log N ^ 3)) :=
          mul_le_mul_of_nonneg_left (exp_neg_le hc hL) (by positivity)
  have hL3 : ((k : ℝ) / 2) ^ 3 ≤ Real.log N ^ 3 := pow_le_pow_left₀ (by positivity) hlogN 3
  -- N ≤ 5 k π(N)
  have hcheb : (N : ℝ) ≤ 5 * k * Nat.primeCounting N := by
    have h := chebyshev_lower N
    rw [← hkdef] at h
    have : N ≤ 5 * k * Nat.primeCounting N := by nlinarith
    exact_mod_cast this
  have hπ : (0 : ℝ) < Nat.primeCounting N := by exact_mod_cast hπ1
  rw [div_le_div_iff₀ hπ hk0]
  have hc4 : 0 < c ^ 4 := by positivity
  -- badPrimes · k ≤ N · 24 k / (c⁴ (k/2)³) = 192 N / (c⁴ k²) ≤ 960 π / (c⁴ k) · ...
  calc (badPrimes N : ℝ) * k ≤ N * (24 / (c ^ 4 * Real.log N ^ 3)) * k :=
        mul_le_mul_of_nonneg_right hbad hk0.le
    _ ≤ N * (24 / (c ^ 4 * ((k : ℝ) / 2) ^ 3)) * k := by
        gcongr
    _ = N * (192 / (c ^ 4 * k ^ 2)) := by field_simp; ring
    _ ≤ (5 * k * Nat.primeCounting N) * (192 / (c ^ 4 * k ^ 2)) := by gcongr
    _ = 960 / c ^ 4 * Nat.primeCounting N / k := by field_simp; ring
    _ ≤ 960 / c ^ 4 * Nat.primeCounting N := div_le_self (by positivity) (by exact_mod_cast hk1)

/-- **Relative density 0 among primes**: `#{p ≤ N prime : ¬ ES p} / π(N) → 0` as `N → ∞`.
From Trybushnyi's Theorem A(a) at `K = 4` and Chebyshev's lower bound. -/
theorem primes_not_ES_density_zero :
    Tendsto (fun N : ℕ => (badPrimes N : ℝ) / (Nat.primeCounting N : ℝ)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun N : ℕ => (960 / MycU (2 ^ 32 * 4) ^ 4) / (Nat.log 2 N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp tendsto_log2)
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ hlim
  filter_upwards [tendsto_log2.eventually_ge_atTop (2 ^ 64)] with N hN
  exact ratio_le N hN

/-- The same as little-o: `#{p ≤ N prime : ¬ ES p} = o(π(N))`. -/
theorem primes_not_ES_isLittleO :
    (fun N : ℕ => (badPrimes N : ℝ)) =o[atTop] (fun N : ℕ => (Nat.primeCounting N : ℝ)) := by
  refine Asymptotics.isLittleO_of_tendsto (fun N h => ?_) primes_not_ES_density_zero
  have hπ : Nat.primeCounting N = 0 := by exact_mod_cast h
  have hle : badPrimes N ≤ Nat.primeCounting N := by
    unfold badPrimes
    rw [Nat.primeCounting, ← Nat.primesBelow_card_eq_primeCounting']
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    exact Nat.mem_primesBelow.2 ⟨hp.1, hp.2.1⟩
  have : badPrimes N = 0 := by omega
  simp [this]

end ESBridge

#print axioms ESBridge.ES_iff_MyRep
#print axioms ESBridge.chebyshev_lower
#print axioms ESBridge.primes_not_ES_density_zero
#print axioms ESBridge.primes_not_ES_isLittleO
