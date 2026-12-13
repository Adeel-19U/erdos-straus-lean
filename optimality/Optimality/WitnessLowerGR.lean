import Optimality.WitnessLower
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# Witness lower bounds from lower bounds for the least non-residue (Brief 86)

`leastNonRes_le_witness` (Brief 19): for a prime `p ≡ 1 (mod 4)`, every witness has a prime
factor `q ∣ a b` that is a non-residue mod `p`, so `n₂(p) ≤ q ≤ a b ≤ M`. This file turns a
lower bound for `n₂(p)` that holds for infinitely many primes `p ≡ 1 (mod 4)` into the same lower
bound for every witness of infinitely many **hard** primes (`p % 840 ∈ EXC`).

* `exc_iff_leastNonRes` (the bridge): for a prime `p ≡ 1 (mod 4)`,
  `p % 840 ∈ EXC ↔ 11 ≤ n₂(p)`. Mordell's six classes are exactly the primes `≡ 1 (mod 4)` for
  which `2, 3, 5, 7` are all squares. So any lower bound `n₂(p) ≥ f(p) ≥ 11` among primes
  `≡ 1 (mod 4)` lands in the hard classes automatically.
* `HypN2 f`: for every `X` there is a prime `p > X`, `p ≡ 1 (mod 4)`, with `f p ≤ n₂(p)`. An
  explicit `Prop`, not an axiom.
* `hard_witness_lower_of_hypN2`: `HypN2 f` and `f ≥ 11` eventually give infinitely many hard primes
  every witness of which has a non-residue prime factor `q ∣ a b` with `f p ≤ q ≤ a b ≤ M`.
* The three standard shapes, with `c > 0`:
  `HypN2Log c` (`n₂ ≥ c log p`; Fridlender–Salié, unconditional, via Linnik),
  `HypN2GR c` (`n₂ ≥ c log p log log log p`; Graham–Ringrose, unconditional),
  `HypN2Mont c` (`n₂ ≥ c log p log log p`; Montgomery, under GRH), each restricted to
  `p ≡ 1 (mod 4)`; `hard_witness_lower_log/GR/Mont` are the consequences.

Whether the three hypotheses hold with the restriction `p ≡ 1 (mod 4)` is a question about the
literature, answered in `notes/witness-lower-gr.md` (research-notes); it is **not** proved here.
-/

open Filter

namespace ErdosStrausOptimality

/-- `n₂(p)` as a total function: `leastNonRes p` for prime `p`, `0` otherwise. -/
noncomputable def n2 (p : ℕ) : ℕ :=
  if h : p.Prime then (haveI : Fact p.Prime := ⟨h⟩; leastNonRes p) else 0

theorem n2_eq {p : ℕ} [hp : Fact p.Prime] : n2 p = leastNonRes p := by
  simp [n2, hp.out]

/-! ### Mordell's classes are `n₂ ≥ 11` -/

/-- For odd primes `q < p` with `p ≡ 1 (mod 4)`: `(q/p) = (p mod q / q)`. -/
theorem legendre_flip {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp4 : p % 4 = 1) (hq2 : q ≠ 2) :
    legendreSym p q = legendreSym q ((p % q : ℕ) : ℤ) := by
  rw [← legendreSym.quadratic_reciprocity_one_mod_four hp4 hq2, legendreSym.mod q (p : ℤ),
    Int.natCast_mod]

theorem p_mod_eight_of_two {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (h : legendreSym p 2 ≠ -1) : p % 8 = 1 := by
  have hp2 : p ≠ 2 := by omega
  rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight] at h
  split_ifs at h with h1 h2 <;> omega

private theorem fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩
private theorem fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩
attribute [local instance] fact_prime_five fact_prime_seven

/-- A prime `q < p` with `(q/p) ≠ -1` is a residue: `(q/p) = 1`. -/
theorem legendre_one_of_ne {p q : ℕ} [Fact p.Prime] (hq : 0 < q) (hqp : q < p)
    (h : legendreSym p q ≠ -1) : legendreSym p q = 1 := by
  have h0 : ((q : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    intro hd; exact absurd (Nat.le_of_dvd hq hd) (by omega)
  rcases legendreSym.eq_one_or_neg_one p h0 with h1 | h1
  · exact h1
  · exact absurd h1 h

/-- **Mordell's classes, one direction.** A prime `p ≡ 1 (mod 4)` with `n₂(p) ≥ 11` (so
`2, 3, 5, 7` are squares mod `p`) is in Mordell's six classes mod 840. -/
theorem exc_of_leastNonRes {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1)
    (h11 : 11 ≤ leastNonRes p) : p % 840 ∈ EXC := by
  have hne : ∀ q : ℕ, q < 11 → legendreSym p (q : ℤ) ≠ -1 := fun q hq h =>
    absurd (leastNonRes_le h) (by omega)
  have hp8 : p % 8 = 1 := p_mod_eight_of_two hp4 (by simpa using hne 2 (by norm_num))
  have hp17 : 7 < p := by
    have := hp.out.two_le
    omega
  have h3 := legendre_flip (q := 3) hp4 (by norm_num) ▸
    legendre_one_of_ne (by norm_num) (by omega) (hne 3 (by norm_num))
  have h5 := legendre_flip (q := 5) hp4 (by norm_num) ▸
    legendre_one_of_ne (by norm_num) (by omega) (hne 5 (by norm_num))
  have h7 := legendre_flip (q := 7) hp4 (by norm_num) ▸
    legendre_one_of_ne (by norm_num) (by omega) (hne 7 (by norm_num))
  have r3 : p % 3 = 1 := by
    have : p % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases hr : p % 3 <;> first | (norm_num at h3; done) | simp
  have r5 : p % 5 = 1 ∨ p % 5 = 4 := by
    have : p % 5 < 5 := Nat.mod_lt _ (by norm_num)
    interval_cases hr : p % 5 <;> first | (norm_num at h5; done) | simp
  have r7 : p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4 := by
    have : p % 7 < 7 := Nat.mod_lt _ (by norm_num)
    interval_cases hr : p % 7 <;> first | (norm_num at h7; done) | simp
  simp only [EXC, List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- **Mordell's classes, the other direction.** Every prime in Mordell's six classes has
`n₂(p) ≥ 11`. -/
theorem leastNonRes_of_exc {p : ℕ} [hp : Fact p.Prime] (h : p % 840 ∈ EXC) :
    11 ≤ leastNonRes p := by
  simp only [EXC, List.mem_cons, List.not_mem_nil, or_false] at h
  have hp4 : p % 4 = 1 := by omega
  have hp2 : p ≠ 2 := by omega
  have hres : ∀ q : ℕ, q.Prime → q < 11 → legendreSym p (q : ℤ) = 1 := by
    intro q hq hq11
    interval_cases q <;> norm_num at hq
    · rw [Nat.cast_ofNat, legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
      have : p % 8 = 1 := by omega
      simp [this]
      omega
    · rw [legendre_flip hp4 (by norm_num), show p % 3 = 1 by omega]; norm_num
    · rw [legendre_flip hp4 (by norm_num)]
      rcases (show p % 5 = 1 ∨ p % 5 = 4 by omega) with h5 | h5 <;> rw [h5] <;> norm_num
    · rw [legendre_flip hp4 (by norm_num)]
      rcases (show p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4 by omega) with h7 | h7 | h7 <;>
        rw [h7] <;> norm_num
  by_contra hlt
  push Not at hlt
  have := hres _ (leastNonRes_prime hp2) hlt
  rw [leastNonRes_spec hp2] at this
  norm_num at this

/-- **Mordell's six classes are exactly `n₂(p) ≥ 11`** among primes `p ≡ 1 (mod 4)`. -/
theorem exc_iff_leastNonRes {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    p % 840 ∈ EXC ↔ 11 ≤ leastNonRes p :=
  ⟨leastNonRes_of_exc, exc_of_leastNonRes hp4⟩

/-! ### The hypothesis and the consequence -/

/-- **(N₂ f)**: for every `X` there is a prime `p > X`, `p ≡ 1 (mod 4)`, whose least quadratic
non-residue is at least `f p`. An explicit hypothesis, not an axiom. -/
def HypN2 (f : ℕ → ℝ) : Prop :=
  ∀ X : ℕ, ∃ p, X < p ∧ p.Prime ∧ p % 4 = 1 ∧ f p ≤ n2 p

/-- **Witness lower bound from (N₂ f).** If `HypN2 f` holds and `f ≥ 11` eventually, then there
are infinitely many hard primes `p` (`p % 840 ∈ EXC`) every witness `(k, a, b, c)` of which, for
every modulus `M > 0`, has a non-residue prime factor `q ∣ a b` with `f p ≤ q ≤ a b ≤ M`. -/
theorem hard_witness_lower_of_hypN2 {f : ℕ → ℝ} (hN2 : HypN2 f)
    (h11 : ∃ N : ℕ, ∀ p, N ≤ p → (11 : ℝ) ≤ f p) :
    Set.Infinite {p : ℕ | p.Prime ∧ p % 840 ∈ EXC ∧ ∀ (M : ℕ) (w : Wit), 0 < M →
      witOK (p % M) M w = true →
        ∃ q, q.Prime ∧ q ∣ w.2.1 * w.2.2.1 ∧ ¬ IsSquare (q : ZMod p) ∧ f p ≤ q ∧
          q ≤ w.2.1 * w.2.2.1 ∧ w.2.1 * w.2.2.1 ≤ M} := by
  obtain ⟨N, hN⟩ := h11
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨p, hXp, hp, hp4, hfp⟩ := hN2 (max n N)
  have : Fact p.Prime := ⟨hp⟩
  rw [n2_eq] at hfp
  have h11p : 11 ≤ leastNonRes p := by
    have := le_trans (hN p (by omega)) hfp
    exact_mod_cast this
  refine ⟨p, ⟨hp, exc_of_leastNonRes hp4 h11p, ?_⟩, by omega⟩
  rintro M ⟨k, a, b, c⟩ hM h
  obtain ⟨q, hq, hqd, hq1, hlq, hqab, habM⟩ := leastNonRes_le_witness hp4 hM h
  refine ⟨q, hq, hqd, (legendreSym.eq_neg_one_iff' p).mp hq1, ?_, hqab, habM⟩
  exact le_trans hfp (by exact_mod_cast hlq)

/-- The modulus form: every witness of these primes has modulus `M ≥ f p`. -/
theorem hard_modulus_lower_of_hypN2 {f : ℕ → ℝ} (hN2 : HypN2 f)
    (h11 : ∃ N : ℕ, ∀ p, N ≤ p → (11 : ℝ) ≤ f p) :
    Set.Infinite {p : ℕ | p.Prime ∧ p % 840 ∈ EXC ∧ ∀ (M : ℕ) (w : Wit), 0 < M →
      witOK (p % M) M w = true → f p ≤ w.2.1 * w.2.2.1 ∧ f p ≤ M} := by
  apply Set.Infinite.mono _ (hard_witness_lower_of_hypN2 hN2 h11)
  rintro p ⟨hp, hexc, hw⟩
  refine ⟨hp, hexc, fun M w hM h => ?_⟩
  obtain ⟨q, -, -, -, hfq, hqab, habM⟩ := hw M w hM h
  exact ⟨le_trans hfq (by exact_mod_cast hqab),
    le_trans hfq (by exact_mod_cast (le_trans hqab habM))⟩

/-! ### The three standard shapes -/

/-- Fridlender–Salié shape: `n₂(p) ≥ c log p` for infinitely many primes `p ≡ 1 (mod 4)`. -/
def HypN2Log (c : ℝ) : Prop := HypN2 (fun p => c * Real.log p)

/-- Graham–Ringrose shape: `n₂(p) ≥ c log p · log log log p` infinitely often, `p ≡ 1 (mod 4)`. -/
def HypN2GR (c : ℝ) : Prop :=
  HypN2 (fun p => c * Real.log p * Real.log (Real.log (Real.log p)))

/-- Montgomery (GRH) shape: `n₂(p) ≥ c log p · log log p` infinitely often, `p ≡ 1 (mod 4)`. -/
def HypN2Mont (c : ℝ) : Prop := HypN2 (fun p => c * Real.log p * Real.log (Real.log p))

theorem tendsto_log_nat : Tendsto (fun p : ℕ => Real.log p) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem eventually_ge_of_tendsto {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    ∃ N : ℕ, ∀ p, N ≤ p → (11 : ℝ) ≤ f p :=
  eventually_atTop.mp (hf.eventually_ge_atTop 11)

theorem hard_witness_lower_log {c : ℝ} (hc : 0 < c) (h : HypN2Log c) :
    Set.Infinite {p : ℕ | p.Prime ∧ p % 840 ∈ EXC ∧ ∀ (M : ℕ) (w : Wit), 0 < M →
      witOK (p % M) M w = true →
        c * Real.log p ≤ w.2.1 * w.2.2.1 ∧ c * Real.log p ≤ M} :=
  hard_modulus_lower_of_hypN2 h (eventually_ge_of_tendsto (tendsto_log_nat.const_mul_atTop hc))

theorem hard_witness_lower_GR {c : ℝ} (hc : 0 < c) (h : HypN2GR c) :
    Set.Infinite {p : ℕ | p.Prime ∧ p % 840 ∈ EXC ∧ ∀ (M : ℕ) (w : Wit), 0 < M →
      witOK (p % M) M w = true →
        c * Real.log p * Real.log (Real.log (Real.log p)) ≤ w.2.1 * w.2.2.1 ∧
        c * Real.log p * Real.log (Real.log (Real.log p)) ≤ M} := by
  apply hard_modulus_lower_of_hypN2 h
  apply eventually_ge_of_tendsto
  have t3 : Tendsto (fun p : ℕ => Real.log (Real.log (Real.log p))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_log_nat)
  exact (tendsto_log_nat.const_mul_atTop hc).atTop_mul_atTop₀ t3

theorem hard_witness_lower_Mont {c : ℝ} (hc : 0 < c) (h : HypN2Mont c) :
    Set.Infinite {p : ℕ | p.Prime ∧ p % 840 ∈ EXC ∧ ∀ (M : ℕ) (w : Wit), 0 < M →
      witOK (p % M) M w = true →
        c * Real.log p * Real.log (Real.log p) ≤ w.2.1 * w.2.2.1 ∧
        c * Real.log p * Real.log (Real.log p) ≤ M} := by
  apply hard_modulus_lower_of_hypN2 h
  apply eventually_ge_of_tendsto
  have t2 : Tendsto (fun p : ℕ => Real.log (Real.log p)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_log_nat
  exact (tendsto_log_nat.const_mul_atTop hc).atTop_mul_atTop₀ t2

end ErdosStrausOptimality
