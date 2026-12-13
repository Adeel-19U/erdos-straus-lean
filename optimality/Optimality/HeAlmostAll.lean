import Optimality.HalfSieve
import Optimality.CondA1

/-!
# Brief 73 (`notes/he-almost-all.md`) in Lean, with the sieve as an explicit `Prop` (Brief 76)

Notation as in `CondFamilies.lean` and `HalfSieve.lean`: `C(II, e, 1)` is `CondII e 1 p`, `C(I, e, 1)` is
`CondI e 1 p`, a hard prime is `HalfSieve.Hard p` (prime, in Mordell's classes mod 840), and
`HalfSieve.cnt T x = #{p ≤ x : p ∈ T}`.

1. **The reduction** (note §1.1). An odd `q` with `e ∣ q + 1` dividing `p + e` (resp. `e·p + 1`) is a
   divisor `≡ −1 (mod e)` of `N_II = (p + e)/4` (resp. `N_I = (e·p + 1)/4`), so `C(II, e, 1)` (resp.
   `C(I, e, 1)`) holds: `condII_of_dvd`, `condI_of_dvd` (and the divisor forms `condII_of_dvd_N`,
   `condI_of_dvd_N`). Contrapositive, `avoids_of_noA1`: if `S` consists of `e ≡ 3 (mod 4)` and the hard
   prime `p` has no `a = 1` condition at any `e ∈ S` (`NoA1 S p`), then `p` avoids the classes `0`, `−e`,
   `−e⁻¹` modulo every odd prime `q ≡ −1 (mod e)`, `q ≠ p`, `e ∈ S` (`Avoids S p`). The residue-class
   form (in `ZMod q`) is `avoidsZ_iff`.
2. **The sieve count as an explicit `Prop`** (`SieveHe S`, not an axiom, not proved here): the hard primes
   `p ≤ x` with `Avoids S p` number at most `C·x/(log x)^{1+2σ(S)}` for `x ≥ x₀`, with
   `σ(S) = Σ_{e∈S} 1/φ(e)` (`sigma`). This is Theorem 1 of Brief 73 at the sieve step
   (Halberstam–Richert upper-bound sieve of dimension `κ = 1 + 2σ(S)`, Mertens in progressions; paper).
   From it, `theorem1`: the same bound for the hard primes with no `a = 1` condition at any `e ∈ S`;
   `theorem1_density_zero`: these primes have density zero; `theorem1_little_o`: since the exponent is
   `> 1`, their count is `o(x/log x)` (i.e. `o(π(x))` by Chebyshev, which is not used in Lean).
3. **`e = 3`** (`S = {3}`, `σ = 1/2`, exponent `2`): `sigma_three`, `avoids_three_iff` (the classes mod
   primes `q ≡ 2 (mod 3)`), `theorem_e3` (no `a = 1` condition at `e = 3`) and `theorem_e3_any` (no
   condition `C(T, 3, a)` with any `a`; the two sets are equal by `cond_three_one`, `noCond3_iff`).

Labels: everything here is **Lean**; the content of `SieveHe S` is **paper** (Brief 73 §1.2–1.3).
-/

namespace ErdosStrausOptimality
namespace HeAlmostAll

open CondFamilies HalfSieve

/-! ### 1. The reduction -/

/-- An odd `q` with `4 ∣ X` and `q ∣ X` divides `X / 4`. -/
theorem dvd_div_four {q X : ℕ} (hq2 : q % 2 = 1) (h4 : 4 ∣ X) (hq : q ∣ X) : q ∣ X / 4 := by
  obtain ⟨N, rfl⟩ := h4
  rw [Nat.mul_div_cancel_left _ (by norm_num)]
  have hc : Nat.Coprime q 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact Nat.Coprime.pow_right 2 (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hq2)).symm
  exact hc.dvd_of_dvd_mul_left hq

/-- **Reduction, kind II, divisor form.** A divisor `q ≡ −1 (mod e)` of `(n + e)/4` gives `C(II, e, 1)`. -/
theorem condII_of_dvd_N {n e q : ℕ} (h4 : 4 ∣ n + e) (hq : e ∣ q + 1) (hqN : q ∣ (n + e) / 4) :
    CondII e 1 n :=
  ⟨h4, one_dvd _, q, by rwa [Nat.div_one], by rwa [Nat.add_comm]⟩

/-- **Reduction, kind I, divisor form.** A divisor `q ≡ −1 (mod e)` of `(e·n + 1)/4` gives `C(I, e, 1)`. -/
theorem condI_of_dvd_N {n e q : ℕ} (h4 : 4 ∣ e * n + 1) (hq : e ∣ q + 1)
    (hqN : q ∣ (e * n + 1) / 4) : CondI e 1 n :=
  ⟨h4, one_dvd _, q, by rwa [Nat.div_one], by rwa [Nat.add_comm]⟩

/-- **Reduction, kind II.** An odd `q ≡ −1 (mod e)` dividing `n + e` (with `4 ∣ n + e`) gives `C(II, e, 1)`. -/
theorem condII_of_dvd {n e q : ℕ} (h4 : 4 ∣ n + e) (hq2 : q % 2 = 1) (hq : e ∣ q + 1)
    (hqn : q ∣ n + e) : CondII e 1 n :=
  condII_of_dvd_N h4 hq (dvd_div_four hq2 h4 hqn)

/-- **Reduction, kind I.** An odd `q ≡ −1 (mod e)` dividing `e·n + 1` (with `4 ∣ e·n + 1`) gives
`C(I, e, 1)`. -/
theorem condI_of_dvd {n e q : ℕ} (h4 : 4 ∣ e * n + 1) (hq2 : q % 2 = 1) (hq : e ∣ q + 1)
    (hqn : q ∣ e * n + 1) : CondI e 1 n :=
  condI_of_dvd_N h4 hq (dvd_div_four hq2 h4 hqn)

/-- For `n ≡ 1`, `e ≡ 3 (mod 4)`: `4 ∣ n + e`. -/
theorem four_dvd_II {n e : ℕ} (hn : n % 4 = 1) (he : e % 4 = 3) : 4 ∣ n + e :=
  Nat.dvd_of_mod_eq_zero (by omega)

/-- For `n ≡ 1`, `e ≡ 3 (mod 4)`: `4 ∣ e·n + 1`. -/
theorem four_dvd_I {n e : ℕ} (hn : n % 4 = 1) (he : e % 4 = 3) : 4 ∣ e * n + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, Nat.mul_mod, hn, he]

theorem hard_mod4 {p : ℕ} (hp : Hard p) : p % 4 = 1 := by
  have := hp.mod24; omega

/-- No `a = 1` condition at any `e ∈ S`. -/
def NoA1 (S : Finset ℕ) (p : ℕ) : Prop := ∀ e ∈ S, ¬ CondII e 1 p ∧ ¬ CondI e 1 p

/-- `p` avoids the classes `0`, `−e`, `−e⁻¹` modulo every odd prime `q ≡ −1 (mod e)` with `q ≠ p`, for
every `e ∈ S` (stated with divisibility; `avoidsZ_iff` gives the residue-class form). -/
def Avoids (S : Finset ℕ) (p : ℕ) : Prop :=
  ∀ e ∈ S, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ p → e ∣ q + 1 →
    ¬ q ∣ p ∧ ¬ q ∣ p + e ∧ ¬ q ∣ e * p + 1

/-- **The contrapositive of the reduction.** For `S` of `e ≡ 3 (mod 4)`: a hard prime with no `a = 1`
condition at any `e ∈ S` avoids `0, −e, −e⁻¹` modulo every odd prime `q ≡ −1 (mod e)`, `q ≠ p`. -/
theorem avoids_of_noA1 {S : Finset ℕ} (hS : ∀ e ∈ S, e % 4 = 3) {p : ℕ} (hp : Hard p)
    (h : NoA1 S p) : Avoids S p := by
  intro e he q hq hq2 hqp heq
  have hq2' : q % 2 = 1 := Nat.odd_iff.mp (hq.eq_two_or_odd'.resolve_left hq2)
  have h4 := hard_mod4 hp
  refine ⟨fun hd => hqp ((Nat.prime_dvd_prime_iff_eq hq hp.1).mp hd), fun hd => ?_, fun hd => ?_⟩
  · exact (h e he).1 (condII_of_dvd (four_dvd_II h4 (hS e he)) hq2' heq hd)
  · exact (h e he).2 (condI_of_dvd (four_dvd_I h4 (hS e he)) hq2' heq hd)

/-! ### The residue-class form -/

/-- `q ∣ n + e ⟺ n ≡ −e (mod q)`. -/
theorem dvd_add_iff_zmod {q n e : ℕ} : q ∣ n + e ↔ (n : ZMod q) = -(e : ZMod q) := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, add_eq_zero_iff_eq_neg]

/-- For a prime `q ∤ e`: `q ∣ e·n + 1 ⟺ n ≡ −e⁻¹ (mod q)`. -/
theorem dvd_mul_add_one_iff_zmod {q n e : ℕ} [Fact q.Prime] (he : ¬ q ∣ e) :
    q ∣ e * n + 1 ↔ (n : ZMod q) = -(e : ZMod q)⁻¹ := by
  have he0 : (e : ZMod q) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · intro h
    have : (e : ZMod q) * n = -1 := eq_neg_of_add_eq_zero_left h
    field_simp
    linear_combination this
  · intro h
    rw [h]
    field_simp
    ring

/-- A prime `q` with `e ∣ q + 1` does not divide `e`. -/
theorem not_dvd_of_dvd_succ {q e : ℕ} (hq : q.Prime) (heq : e ∣ q + 1) : ¬ q ∣ e := fun h =>
  hq.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl q)).mp (h.trans heq)))

/-- `Avoids` in residue-class form: `p mod q ∉ {0, −e, −e⁻¹}`. -/
def AvoidsZ (S : Finset ℕ) (p : ℕ) : Prop :=
  ∀ e ∈ S, ∀ q : ℕ, (hq : q.Prime) → q ≠ 2 → q ≠ p → e ∣ q + 1 →
    have := Fact.mk hq
    (p : ZMod q) ≠ 0 ∧ (p : ZMod q) ≠ -(e : ZMod q) ∧ (p : ZMod q) ≠ -(e : ZMod q)⁻¹

theorem avoidsZ_iff {S : Finset ℕ} {p : ℕ} : AvoidsZ S p ↔ Avoids S p := by
  refine forall₂_congr fun e _ => forall_congr' fun q => ?_
  constructor
  · intro h hq h2 hqp heq
    have := Fact.mk hq
    obtain ⟨h0, h1, h3⟩ := h hq h2 hqp heq
    exact ⟨fun hd => h0 ((ZMod.natCast_eq_zero_iff _ _).mpr hd),
      fun hd => h1 (dvd_add_iff_zmod.mp hd),
      fun hd => h3 ((dvd_mul_add_one_iff_zmod (not_dvd_of_dvd_succ hq heq)).mp hd)⟩
  · intro h hq h2 hqp heq
    have := Fact.mk hq
    obtain ⟨h0, h1, h3⟩ := h hq h2 hqp heq
    exact ⟨fun hd => h0 ((ZMod.natCast_eq_zero_iff _ _).mp hd),
      fun hd => h1 (dvd_add_iff_zmod.mpr hd),
      fun hd => h3 ((dvd_mul_add_one_iff_zmod (not_dvd_of_dvd_succ hq heq)).mpr hd)⟩

/-! ### 2. The sieve count as an explicit `Prop`, and Theorem 1 -/

/-- `σ(S) = Σ_{e∈S} 1/φ(e)`. -/
noncomputable def sigma (S : Finset ℕ) : ℝ := ∑ e ∈ S, 1 / (e.totient : ℝ)

/-- `#{p ≤ x : p ∈ T} ≤ C·x/(log x)^κ` for some `C > 0` and all `x ≥ x₀`. -/
def UpperBound (κ : ℝ) (T : Set ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → cnt T x ≤ C * x / Real.log x ^ κ

theorem UpperBound.mono {κ : ℝ} {T U : Set ℕ} (h : T ⊆ U) (hU : UpperBound κ U) :
    UpperBound κ T := by
  obtain ⟨C, hC, x₀, hx⟩ := hU
  exact ⟨C, hC, x₀, fun x hx' => (cnt_mono h x).trans (hx x hx')⟩

/-- **The sieve input of Brief 73's Theorem 1** (§1.2–1.3: an upper-bound sieve of dimension
`κ = 1 + 2σ(S)` with trivial remainders, Halberstam–Richert; Mertens in progressions to the fixed moduli
`e ∈ S`). The hard primes `p ≤ x` avoiding `0, −e, −e⁻¹` modulo every odd prime `q ≡ −1 (mod e)`, `e ∈ S`,
number `≤ C·x/(log x)^{1+2σ(S)}`. A hypothesis, not an axiom; not proved in Lean. -/
def SieveHe (S : Finset ℕ) : Prop := UpperBound (1 + 2 * sigma S) {p | Hard p ∧ Avoids S p}

/-- **Theorem 1 of Brief 73, given the sieve input.** For a finite set `S` of `e ≡ 3 (mod 4)`: the hard
primes `p ≤ x` with no `C(II, e, 1)` and no `C(I, e, 1)` for any `e ∈ S` number `≪ x/(log x)^{1+2σ(S)}`. -/
theorem theorem1 {S : Finset ℕ} (hS : ∀ e ∈ S, e % 4 = 3) (h : SieveHe S) :
    UpperBound (1 + 2 * sigma S) {p | Hard p ∧ NoA1 S p} := by
  refine UpperBound.mono ?_ h
  intro p hp
  exact ⟨hp.1, avoids_of_noA1 hS hp.1 hp.2⟩

theorem sigma_nonneg (S : Finset ℕ) : 0 ≤ sigma S :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- `C/(log x)^κ → 0` for `κ > 0`. -/
theorem tendsto_const_div_log_rpow {κ C : ℝ} (hκ : 0 < κ) :
    Filter.Tendsto (fun x : ℕ => C / Real.log x ^ κ) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℕ => Real.log x ^ κ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hκ).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  simpa [div_eq_mul_inv] using h1.inv_tendsto_atTop.const_mul C

/-- An upper bound with `κ > 0` gives density zero. -/
theorem UpperBound.density_zero {κ : ℝ} {T : Set ℕ} (hκ : 0 < κ) (h : UpperBound κ T) :
    Filter.Tendsto (fun x : ℕ => cnt T x / x) Filter.atTop (nhds 0) := by
  obtain ⟨C, -, x₀, hx⟩ := h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_log_rpow (C := C) hκ) ?_ ?_
  · exact Filter.Eventually.of_forall fun x => div_nonneg (by unfold cnt; positivity) (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop (max x₀ 1)] with x hx'
    have hx1 : (0 : ℝ) < x := by exact_mod_cast (le_of_max_le_right hx')
    rw [div_le_iff₀ hx1]
    calc cnt T x ≤ C * x / Real.log x ^ κ := hx x (le_of_max_le_left hx')
      _ = C / Real.log x ^ κ * x := by ring

/-- An upper bound with `κ > 1` gives `o(x / log x)`: `cnt T x · log x / x → 0`. -/
theorem UpperBound.little_o {κ : ℝ} {T : Set ℕ} (hκ : 1 < κ) (h : UpperBound κ T) :
    Filter.Tendsto (fun x : ℕ => cnt T x * Real.log x / x) Filter.atTop (nhds 0) := by
  obtain ⟨C, -, x₀, hx⟩ := h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_log_rpow (C := C) (sub_pos.mpr hκ)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with x hx'
    have hl : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx')
    exact div_nonneg (mul_nonneg (by unfold cnt; positivity) hl) (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop (max x₀ 3)] with x hx'
    have hx3 : (3 : ℝ) ≤ x := by exact_mod_cast (le_of_max_le_right hx')
    have hx1 : (0 : ℝ) < x := by linarith
    have hl : 0 < Real.log x := Real.log_pos (by linarith)
    have hpow : Real.log x ^ κ = Real.log x ^ (κ - 1) * Real.log x := by
      rw [← Real.rpow_add_one hl.ne']; ring_nf
    have hp1 : 0 < Real.log x ^ (κ - 1) := Real.rpow_pos_of_pos hl _
    have hb := hx x (le_of_max_le_left hx')
    rw [hpow] at hb
    rw [div_le_div_iff₀ hx1 hp1]
    calc cnt T x * Real.log x * Real.log x ^ (κ - 1)
        = cnt T x * (Real.log x ^ (κ - 1) * Real.log x) := by ring
      _ ≤ C * x / (Real.log x ^ (κ - 1) * Real.log x) * (Real.log x ^ (κ - 1) * Real.log x) :=
          mul_le_mul_of_nonneg_right hb (by positivity)
      _ = C * x := by field_simp

/-- **Density zero.** Given `SieveHe S`, the hard primes with no `a = 1` condition at any `e ∈ S` have
density zero. -/
theorem theorem1_density_zero {S : Finset ℕ} (hS : ∀ e ∈ S, e % 4 = 3) (h : SieveHe S) :
    Filter.Tendsto (fun x : ℕ => cnt {p | Hard p ∧ NoA1 S p} x / x) Filter.atTop (nhds 0) :=
  (theorem1 hS h).density_zero (by linarith [sigma_nonneg S])

/-- **Relative density zero among primes**, in the form `o(x/log x)`: given `SieveHe S` with `S` nonempty
(so the exponent `1 + 2σ(S)` is `> 1`). With Chebyshev's `π(x) ≫ x/log x` (not used here) this is `o(π(x))`. -/
theorem theorem1_little_o {S : Finset ℕ} (hS : ∀ e ∈ S, e % 4 = 3) (hne : S.Nonempty)
    (h : SieveHe S) :
    Filter.Tendsto (fun x : ℕ => cnt {p | Hard p ∧ NoA1 S p} x * Real.log x / x)
      Filter.atTop (nhds 0) := by
  refine (theorem1 hS h).little_o ?_
  obtain ⟨e, he⟩ := hne
  have hpos : 0 < sigma S := by
    have h3 := hS e he
    have ht : 0 < e.totient := Nat.totient_pos.mpr (by omega)
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (e.totient : ℝ))
      (Finset.single_le_sum (f := fun e : ℕ => 1 / (e.totient : ℝ))
        (fun _ _ => by positivity) he)
  linarith

/-! ### 3. The case `e = 3` -/

theorem sigma_three : sigma {3} = 1 / 2 := by
  simp [sigma, Nat.totient_prime Nat.prime_three]

/-- For `S = {3}`, `Avoids` says: modulo every prime `q ≡ 2 (mod 3)`, `q ≠ 2, p`, the prime `p` is not
`≡ 0`, `≡ −3` or `≡ −3⁻¹`. -/
theorem avoids_three_iff {p : ℕ} : Avoids {3} p ↔ ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ p → q % 3 = 2 →
    ¬ q ∣ p ∧ ¬ q ∣ p + 3 ∧ ¬ q ∣ 3 * p + 1 := by
  simp only [Avoids, Finset.mem_singleton, forall_eq]
  refine forall_congr' fun q => ?_
  have : 3 ∣ q + 1 ↔ q % 3 = 2 := by omega
  simp only [this]

/-- `SieveHe {3}` is the sieve bound with exponent `2`. -/
theorem sieveHe_three_iff :
    SieveHe {3} ↔ UpperBound 2 {p | Hard p ∧ Avoids {3} p} := by
  rw [SieveHe, sigma_three]; norm_num

/-- **`e = 3`, given the sieve input.** The hard primes `p ≤ x` with neither `C(II, 3, 1)` nor
`C(I, 3, 1)` number `≪ x/(log x)²`, i.e. `O(π(x)/log x)` (Brief 73, Corollary 2). -/
theorem theorem_e3 (h : SieveHe {3}) :
    UpperBound 2 {p | Hard p ∧ ¬ CondII 3 1 p ∧ ¬ CondI 3 1 p} := by
  have := theorem1 (S := {3}) (by simp) h
  rw [sigma_three] at this
  norm_num at this
  refine UpperBound.mono ?_ this
  intro p hp
  refine ⟨hp.1, ?_⟩
  simp only [NoA1, Finset.mem_singleton, forall_eq]
  exact hp.2

/-- At `e = 3`, for hard primes, "no `a = 1` condition" is "no condition `C(T, 3, a)` with any `a`"
(`cond_three_one`, Brief 65). -/
theorem noCond3_iff {p : ℕ} (hp : Hard p) :
    (¬ CondII 3 1 p ∧ ¬ CondI 3 1 p) ↔ ∀ a, ¬ CondII 3 a p ∧ ¬ CondI 3 a p := by
  constructor
  · rintro ⟨h2, h1⟩ a
    have := fun hc => (cond_three_one (a := a) hp.2 hc).elim h2 h1
    exact ⟨fun hc => this (Or.inl hc), fun hc => this (Or.inr hc)⟩
  · intro h; exact h 1

/-- **`e = 3` with any `a`, given the sieve input.** The hard primes `p ≤ x` with no condition
`C(II, 3, a)` or `C(I, 3, a)` for any `a` number `≪ x/(log x)²`; they have density zero. -/
theorem theorem_e3_any (h : SieveHe {3}) :
    UpperBound 2 {p | Hard p ∧ ∀ a, ¬ CondII 3 a p ∧ ¬ CondI 3 a p} ∧
    Filter.Tendsto (fun x : ℕ => cnt {p | Hard p ∧ ∀ a, ¬ CondII 3 a p ∧ ¬ CondI 3 a p} x *
      Real.log x / x) Filter.atTop (nhds 0) := by
  have hU : UpperBound 2 {p | Hard p ∧ ∀ a, ¬ CondII 3 a p ∧ ¬ CondI 3 a p} :=
    by
    refine UpperBound.mono ?_ (theorem_e3 h)
    intro p hp
    exact ⟨hp.1, hp.2 1⟩
  exact ⟨hU, hU.little_o (by norm_num)⟩

end HeAlmostAll
end ErdosStrausOptimality
