import ErdosStraus.Congruence
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The integers without a solution have density zero

`card_not_ES_isLittleO`: the number of `n ≤ X` with no solution of `4/n = 1/x + 1/y + 1/z`
(`¬ ES n`) is `o(X)`. This is classical (Erdős 1950, Vaughan 1970 with much better bounds); the
point here is a short, self-contained Lean proof through one explicit family (Brief 15 §4(iv)).

1. **The family** (`witOK_family`, `ES_of_dvd`). If `n ≡ 1 (mod 4)` and `(n + 3)/4` has a divisor
   `q ≡ 2 (mod 3)`, then `(2, 1, q, 3)` is a Type II witness at modulus `4q`: `3 ∣ 1 + q` and
   `4q ∣ n + 3`. So `ES n` by `witOK_sound`. Together with `n ≢ 1 (mod 4)`, which is always solvable
   (`ES_of_mod4_ne_one`), every `n ≥ 1` without a solution has `n ≡ 1 (mod 4)` and `(n + 3)/4` free
   of prime factors `≡ 2 (mod 3)` (`not_ES_imp`).
2. **The sieve inequality** (`card_not_ES_le_sieve`). For any finite set `Q` of primes
   `≡ 2 (mod 3)`, with `P = ∏ Q`: `#{n ≤ X : ¬ ES n} ≤ φ(P) · ((X + 3)/4 / P + 1) + 1`, and
   `φ(P)/P = ∏_{q ∈ Q} (1 - 1/q)`.
3. **The divergence** (`not_summable_prime_mod_three_eq_two`): `∑ 1/q` over primes `q ≡ 2 (mod 3)`
   diverges. Mathlib has the divergence of `∑ Λ(q)/q` over such primes and the lower bound
   `∑ Λ(n)/n^x ≥ (1/2)/(x - 1) - C` (from Dirichlet's theorem); the bound `log q ≤ q^t / t` turns
   a convergent `∑ 1/q` into an upper bound `K + ε/(x - 1)` with `ε` as small as we like, a
   contradiction.
4. Hence `∏ (1 - 1/q) ≤ exp(-∑ 1/q)` can be made as small as we like, and the sieve inequality
   gives `o(X)`.
-/

open Filter Topology

namespace ErdosStrausDensity

/-! ### 1. The family -/

/-- **The family of Brief 15 §4(iv).** If `n ≡ 1 (mod 4)` and `q ≡ 2 (mod 3)` divides `(n + 3)/4`,
then `(2, 1, q, 3)` is a Type II witness for `n` at modulus `4q`. -/
theorem witOK_family {n q : ℕ} (hn : n % 4 = 1) (hq : q % 3 = 2) (hdvd : q ∣ (n + 3) / 4) :
    witOK (n % (4 * q)) (4 * q) (2, 1, q, 3) = true := by
  have hq0 : 0 < q := by omega
  obtain ⟨d, hd⟩ := hdvd
  have h4 : n + 3 = 4 * q * d := by rw [Nat.mul_assoc]; omega
  have h1 : (1 + q) % 3 = 0 := by omega
  have h2 : (n % (4 * q) + 3) % (4 * 1 * q) = 0 := by
    rw [Nat.mul_one, Nat.mod_add_mod, h4, Nat.mul_mod_right]
  simp [witOK, Wit.modulus, hq0, h1, h2]

/-- The family gives a solution. -/
theorem ES_of_dvd {n q : ℕ} (hn : n % 4 = 1) (hq : q % 3 = 2) (hdvd : q ∣ (n + 3) / 4) : ES n :=
  witOK_sound (by omega) (witOK_family hn hq hdvd)

/-- Every positive `n ≢ 1 (mod 4)` has a solution: witnesses mod 4 for `n ≡ 2, 3`, and
`x = y = z = 3n/4` for `n ≡ 0`. -/
theorem ES_of_mod4_ne_one {n : ℕ} (hn : 0 < n) (h : n % 4 ≠ 1) : ES n := by
  have : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : n % 4
  · obtain ⟨k, rfl⟩ : 4 ∣ n := Nat.dvd_of_mod_eq_zero hr
    refine ⟨3 * k, 3 * k, 3 * k, by omega, by omega, by omega, by ring⟩
  · exact absurd rfl h
  · exact witOK_sound (M := 4) (w := (2, 1, 1, 2)) hn (by rw [hr]; decide)
  · exact witOK_sound (M := 4) (w := (2, 1, 1, 1)) hn (by rw [hr]; decide)

/-- A positive `n` without a solution is `≡ 1 (mod 4)` and `(n + 3)/4` has no divisor
`≡ 2 (mod 3)` (equivalently, no prime factor `≡ 2 (mod 3)`). -/
theorem not_ES_imp {n : ℕ} (hn : 0 < n) (h : ¬ ES n) :
    n % 4 = 1 ∧ ∀ q, q % 3 = 2 → ¬ q ∣ (n + 3) / 4 := by
  have h4 : n % 4 = 1 := by
    by_contra h'; exact h (ES_of_mod4_ne_one hn h')
  exact ⟨h4, fun q hq hd => h (ES_of_dvd h4 hq hd)⟩

/-- The family for primes, as stated in Brief 20: every prime `p ≡ 1 (mod 4)` such that
`(p + 3)/4` has a prime factor `q ≡ 2 (mod 3)` has the Type II witness `(1, q, 3)`. -/
theorem ES_prime_family {p q : ℕ} (_hp : p.Prime) (hp4 : p % 4 = 1) (_hq : q.Prime)
    (hq3 : q % 3 = 2) (hdvd : q ∣ (p + 3) / 4) :
    witOK (p % (4 * q)) (4 * q) (2, 1, q, 3) = true ∧ ES p :=
  ⟨witOK_family hp4 hq3 hdvd, ES_of_dvd hp4 hq3 hdvd⟩

/-! ### 2. The sieve inequality -/

open Finset in
/-- **Sieve inequality.** For any finite set `Q` of primes `≡ 2 (mod 3)`, with `P = ∏ Q`, at most
`φ(P) · ((X + 3)/4 / P + 1) + 1` integers `n ≤ X` have no solution (the `+ 1` is `n = 0`).
Proof: `n ↦ (n + 3)/4` is injective on the `n ≡ 1 (mod 4)` and, by `not_ES_imp`, sends each
`1 ≤ n ≤ X` without a solution to an `m ∈ [1, (X + 3)/4]` coprime to `P`. -/
theorem card_not_ES_le_sieve (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q % 3 = 2) (X : ℕ) :
    open Classical in
    #{n ∈ range (X + 1) | ¬ ES n} ≤
      Nat.totient (∏ q ∈ Q, q) * ((X + 3) / 4 / (∏ q ∈ Q, q) + 1) + 1 := by
  classical
  set P := ∏ q ∈ Q, q with hP
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun q hq => (hQ q hq).1.ne_zero
  have hsub : ({n ∈ range (X + 1) | ¬ ES n} : Finset ℕ) ⊆
      insert 0 ({n ∈ Icc 1 X | ¬ ES n} : Finset ℕ) := by
    intro n hn
    simp only [mem_filter, mem_range] at hn
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · simp only [mem_insert, mem_filter, mem_Icc]; right; exact ⟨⟨h, by omega⟩, hn.2⟩
  have hinj : #({n ∈ Icc 1 X | ¬ ES n} : Finset ℕ) ≤
      #({m ∈ Ico 1 (1 + (X + 3) / 4) | P.Coprime m} : Finset ℕ) := by
    refine card_le_card_of_injOn (fun n => (n + 3) / 4) ?_ ?_
    · intro n hn
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hn
      obtain ⟨⟨h1, hX⟩, hES⟩ := hn
      obtain ⟨h4, hq⟩ := not_ES_imp (by omega) hES
      simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq]
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · have := Nat.div_le_div_right (c := 4) (show n + 3 ≤ X + 3 by omega); omega
      · exact Nat.Coprime.prod_left fun q hqQ =>
          ((hQ q hqQ).1.coprime_iff_not_dvd).2 (hq q (hQ q hqQ).2)
    · intro n hn n' hn' h
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hn hn'
      have := (not_ES_imp (by omega) hn.2).1
      have := (not_ES_imp (by omega) hn'.2).1
      simp only at h; omega
  calc #({n ∈ range (X + 1) | ¬ ES n} : Finset ℕ)
      ≤ #(insert 0 ({n ∈ Icc 1 X | ¬ ES n} : Finset ℕ)) := card_le_card hsub
    _ ≤ #({n ∈ Icc 1 X | ¬ ES n} : Finset ℕ) + 1 := card_insert_le _ _
    _ ≤ Nat.totient P * ((X + 3) / 4 / P + 1) + 1 :=
        Nat.add_le_add_right (hinj.trans (Nat.Ico_filter_coprime_le 1 _ hP0)) 1

/-- `φ(P) · P = P · ∏ (q - 1)` for `P` the product of a finite set of primes, so
`φ(P)/P = ∏ (1 - 1/q)`. -/
theorem totient_prod_primes (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    ((Nat.totient (∏ q ∈ Q, q) : ℕ) : ℝ) / (∏ q ∈ Q, q : ℕ) = ∏ q ∈ Q, (1 - 1 / (q : ℝ)) := by
  have h := Nat.totient_mul_prod_primeFactors (∏ q ∈ Q, q)
  rw [Nat.primeFactors_prod hQ] at h
  have hpos : ∀ q ∈ Q, (0 : ℝ) < q := fun q hq => by exact_mod_cast (hQ q hq).pos
  have hP : (0 : ℝ) < ((∏ q ∈ Q, q : ℕ) : ℝ) := by
    push_cast; exact Finset.prod_pos hpos
  rw [div_eq_iff hP.ne']
  have h' : ((Nat.totient (∏ q ∈ Q, q) : ℕ) : ℝ) * (∏ q ∈ Q, (q : ℝ)) =
      (∏ q ∈ Q, (q : ℝ)) * ∏ q ∈ Q, ((q : ℝ) - 1) := by
    have := congrArg (fun k : ℕ => (k : ℝ)) h
    push_cast at this
    rwa [Finset.prod_congr rfl fun q hq => Nat.cast_sub (R := ℝ) (hQ q hq).one_le,
      Nat.cast_one] at this
  have hprod : (∏ q ∈ Q, (q : ℝ)) ≠ 0 := (Finset.prod_pos hpos).ne'
  push_cast
  rw [← Finset.prod_mul_distrib]
  have e : ∏ q ∈ Q, ((1 - 1 / (q : ℝ)) * q) = ∏ q ∈ Q, ((q : ℝ) - 1) :=
    Finset.prod_congr rfl fun q hq => by field_simp [(hpos q hq).ne']
  rw [e]
  have := mul_right_cancel₀ hprod (h'.trans (mul_comm _ _))
  exact this

/-! ### 3. The divergence of `∑ 1/q` over primes `q ≡ 2 (mod 3)` -/

/-- The tail of a summable nonnegative sequence over `n > N` is as small as we like. -/
theorem exists_tail_le {f : ℕ → ℝ} (hf : Summable f) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∑' n, (if N < n then f n else 0) ≤ ε := by
  have ht := hf.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 ht) ε hε
  refine ⟨N, ?_⟩
  have hsplit : ∀ n, f n = (if N < n then f n else 0) + (if N < n then 0 else f n) := by
    intro n; split_ifs <;> simp
  have hfin : Summable (fun n => if N < n then (0 : ℝ) else f n) :=
    summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun n hn => by
      simp only [Finset.mem_range] at hn; simp [show N < n by omega]
  have htl : Summable (fun n => if N < n then f n else 0) := by
    have := hf.sub hfin
    refine this.congr fun n => ?_
    split_ifs <;> simp
  have e1 : ∑' n, f n = ∑' n, (if N < n then f n else 0) + ∑' n, (if N < n then 0 else f n) := by
    rw [← htl.tsum_add hfin]; exact tsum_congr hsplit
  have e2 : ∑' n, (if N < n then (0 : ℝ) else f n) = ∑ n ∈ Finset.range (N + 1), f n := by
    rw [tsum_eq_sum (s := Finset.range (N + 1)) fun n hn => by
      simp only [Finset.mem_range] at hn; simp [show N < n by omega]]
    exact Finset.sum_congr rfl fun n hn => by
      simp only [Finset.mem_range] at hn; simp [show ¬ N < n by omega]
  have := hN (N + 1) (by omega)
  rw [Real.dist_eq] at this
  have := (abs_lt.1 this).1
  linarith

/-- `(n : ZMod 3) = 2 ↔ n % 3 = 2`. -/
theorem natCast_zmod3_eq_two (n : ℕ) : (n : ZMod 3) = 2 ↔ n % 3 = 2 := by
  rw [show (2 : ZMod 3) = ((2 : ℕ) : ZMod 3) by rfl, ZMod.natCast_eq_natCast_iff']

open ArithmeticFunction ArithmeticFunction.vonMangoldt in
/-- **Divergence.** `∑ 1/q` over the primes `q ≡ 2 (mod 3)` diverges. From Mathlib's lower bound
`∑ Λ(n)/n^x ≥ (1/2)/(x - 1) - C` for `n ≡ 2 (mod 3)`, `1 < x ≤ 2` (the analytic input of its
proof of Dirichlet's theorem): if `∑ 1/q` converged, choose `N` with tail `∑_{q > N} 1/q ≤ 1/8`;
then, writing `x = 1 + t` and using `log q ≤ q^t / t`, the same sum is at most
`D + K_N + (1/8)/t` (`D`: prime powers; `K_N`: terms `n ≤ N`), which fails for small `t`. -/
theorem not_summable_prime_mod_three_eq_two :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ n % 3 = 2 then 1 / (n : ℝ) else 0) := by
  intro hS
  set f : ℕ → ℝ := fun n => if n.Prime ∧ n % 3 = 2 then 1 / (n : ℝ) else 0 with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => by simp only [hf]; split_ifs <;> positivity
  have ha : IsUnit (2 : ZMod 3) := by decide
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound ha
  set g : ℕ → ℝ := residueClass (2 : ZMod 3) with hg
  have hg0 : ∀ n, 0 ≤ g n := residueClass_nonneg _
  have hns := summable_residueClass_non_primes_div (2 : ZMod 3)
  set D := ∑' n : ℕ, (if n.Prime then 0 else g n) / n
  obtain ⟨N, hN⟩ := exists_tail_le hS (show (0 : ℝ) < 1 / 8 by norm_num)
  set T := ∑' n, (if N < n then f n else 0)
  set K := ∑ n ∈ Finset.range (N + 1), g n / n
  have htl : Summable (fun n => if N < n then f n else 0) :=
    hS.of_nonneg_of_le (fun n => by split_ifs <;> simp [hf0]) (fun n => by
      split_ifs <;> simp [hf0])
  have hfin : Summable (fun n : ℕ => if n ≤ N then g n / n else 0) :=
    summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun n hn => by
      simp only [Finset.mem_range] at hn; simp [show ¬ n ≤ N by omega]
  have htot : (Nat.totient 3 : ℝ)⁻¹ = 1 / 2 := by
    rw [Nat.totient_prime Nat.prime_three]; norm_num
  -- the upper bound, for `x = 1 + t`, `0 < t ≤ 1`
  have upper : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∑' n : ℕ, g n / (n : ℝ) ^ (1 + t) ≤ D + K + T / t := by
    intro t ht0 ht1
    set U : ℕ → ℝ := fun n => (if n.Prime then 0 else g n) / n + (if n ≤ N then g n / n else 0) +
      (if N < n then f n else 0) / t
    have hU : Summable U := (hns.add hfin).add (htl.div_const t)
    have hterm : ∀ n : ℕ, g n / (n : ℝ) ^ (1 + t) ≤ U n := by
      intro n
      have e1 : 0 ≤ (if n.Prime then 0 else g n) / n := by split_ifs <;> positivity [hg0 n]
      have e2 : 0 ≤ (if n ≤ N then g n / n else 0) := by split_ifs <;> positivity [hg0 n]
      have e3 : 0 ≤ (if N < n then f n else 0) / t := by split_ifs <;> positivity [hf0 n]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [hg, residueClass_apply_zero, zero_div]
        exact add_nonneg (add_nonneg e1 e2) e3
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hnpos : (0 : ℝ) < n := by linarith
      have hle : g n / (n : ℝ) ^ (1 + t) ≤ g n / n := by
        apply div_le_div_of_nonneg_left (hg0 n) hnpos
        calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (n : ℝ) ^ (1 + t) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      simp only [U]
      by_cases hp : n.Prime
      · by_cases hnN : n ≤ N
        · simp only [hp, hnN, ite_true]; simp only [show ¬ N < n by omega, ite_false]
          simp only [zero_div, zero_add, add_zero]; exact hle
        · simp only [hp, hnN, ite_true, ite_false, show N < n by omega, zero_div, zero_add]
          by_cases hm : (n : ZMod 3) = 2
          · have hgn : g n = Real.log n := by
              simp only [hg, residueClass, Set.indicator_of_mem (show n ∈ {n : ℕ | (n : ZMod 3) = 2}
                from hm), vonMangoldt_apply_prime hp]
            have hfn : f n = 1 / n := by
              simp only [hf, hp, (natCast_zmod3_eq_two n).1 hm, and_self, ite_true]
            rw [hgn, hfn]
            have hlog := Real.log_le_rpow_div hnpos.le ht0
            have hpow : (n : ℝ) ^ (1 + t) = n * (n : ℝ) ^ t := by
              rw [Real.rpow_add hnpos, Real.rpow_one]
            have hnt : 0 < (n : ℝ) ^ t := Real.rpow_pos_of_pos hnpos t
            rw [hpow, div_le_div_iff₀ (by positivity) ht0]
            calc Real.log n * t ≤ (n : ℝ) ^ t / t * t := by
                  exact mul_le_mul_of_nonneg_right hlog ht0.le
              _ = (n : ℝ) ^ t := by field_simp
              _ = 1 / n * (n * (n : ℝ) ^ t) := by field_simp
          · have hgn : g n = 0 := by
              simp only [hg, residueClass]
              exact Set.indicator_of_notMem (show n ∉ {n : ℕ | (n : ZMod 3) = 2} from hm) _
            rw [hgn, zero_div]; exact div_nonneg (hf0 n) ht0.le
      · simp only [hp, ite_false]
        linarith
    have hL : Summable (fun n : ℕ => g n / (n : ℝ) ^ (1 + t)) :=
      hU.of_nonneg_of_le (fun n => by positivity [hg0 n]) hterm
    calc ∑' n : ℕ, g n / (n : ℝ) ^ (1 + t) ≤ ∑' n, U n := hL.tsum_le_tsum hterm hU
      _ = D + K + T / t := by
        simp only [U]
        rw [(hns.add hfin).tsum_add (htl.div_const t), hns.tsum_add hfin, tsum_div_const]
        congr 2
        rw [tsum_eq_sum (s := Finset.range (N + 1)) fun n hn => by
          simp only [Finset.mem_range] at hn; simp [show ¬ n ≤ N by omega]]
        exact Finset.sum_congr rfl fun n hn => by
          simp only [Finset.mem_range] at hn; simp [show n ≤ N by omega]
  -- the contradiction
  set B := C + D + K
  set t : ℝ := 1 / (8 * (|B| + 1)) with ht
  have hB : 0 < |B| + 1 := by positivity
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one (by positivity)]; linarith [abs_nonneg B]
  have hlow := hC (x := 1 + t) ⟨by linarith, by linarith⟩
  rw [htot, show 1 + t - 1 = t by ring] at hlow
  have hup := upper t ht0 ht1
  have hT : T / t ≤ 1 / 8 / t := div_le_div_of_nonneg_right hN ht0.le
  have e : 1 / 2 / t - 1 / 8 / t = 3 * (|B| + 1) := by
    rw [ht]; field_simp; ring
  linarith [le_abs_self B]

/-! ### 4. Density zero -/

/-- The product `∏ (1 - 1/q)` over finite sets of primes `q ≡ 2 (mod 3)` gets as small as we like:
it is at most `exp(-∑ 1/q)`, and the sum is unbounded by `not_summable_prime_mod_three_eq_two`. -/
theorem exists_primes_prod_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Finset ℕ, (∀ q ∈ Q, q.Prime ∧ q % 3 = 2) ∧ ∏ q ∈ Q, (1 - 1 / (q : ℝ)) < ε := by
  classical
  set f : ℕ → ℝ := fun n => if n.Prime ∧ n % 3 = 2 then 1 / (n : ℝ) else 0 with hf
  have hf0 : 0 ≤ f := fun n => by simp only [hf]; split_ifs <;> positivity
  obtain ⟨u, hu⟩ : ∃ u : Finset ℕ, -Real.log ε < ∑ n ∈ u, f n := by
    by_contra h
    push Not at h
    exact not_summable_prime_mod_three_eq_two (summable_of_sum_le hf0 h)
  refine ⟨u.filter (fun n => n.Prime ∧ n % 3 = 2), fun q hq => (Finset.mem_filter.1 hq).2, ?_⟩
  set Q := u.filter (fun n => n.Prime ∧ n % 3 = 2)
  have hsum : ∑ n ∈ u, f n = ∑ q ∈ Q, 1 / (q : ℝ) := by
    simp only [hf, Q]; rw [Finset.sum_filter]
  have hle : ∏ q ∈ Q, (1 - 1 / (q : ℝ)) ≤ ∏ q ∈ Q, Real.exp (-(1 / (q : ℝ))) := by
    apply Finset.prod_le_prod₀
    · intro q hq
      have h2 : (2 : ℝ) ≤ q := by exact_mod_cast ((Finset.mem_filter.1 hq).2.1).two_le
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · intro q _
      linarith [Real.add_one_le_exp (-(1 / (q : ℝ)))]
  rw [← Real.exp_sum, Finset.sum_neg_distrib, ← hsum] at hle
  calc ∏ q ∈ Q, (1 - 1 / (q : ℝ)) ≤ Real.exp (-∑ n ∈ u, f n) := hle
    _ < Real.exp (Real.log ε) := Real.exp_lt_exp.2 (by linarith)
    _ = ε := Real.exp_log hε

open Finset in
/-- **Density zero, explicit form.** For every `ε > 0`, eventually at most `ε X` integers `n ≤ X`
have no solution. -/
theorem card_not_ES_eventually_le {ε : ℝ} (hε : 0 < ε) :
    open Classical in
    ∀ᶠ X : ℕ in atTop, (#{n ∈ range (X + 1) | ¬ ES n} : ℝ) ≤ ε * X := by
  classical
  obtain ⟨Q, hQ, hprod⟩ := exists_primes_prod_lt (show 0 < ε / 2 by positivity)
  set P := ∏ q ∈ Q, q with hP
  set φP := Nat.totient P
  have hPpos : (0 : ℝ) < P := by
    rw [hP]; push_cast; exact Finset.prod_pos fun q hq => by exact_mod_cast (hQ q hq).1.pos
  have hr : (φP : ℝ) / P < ε / 2 := by
    rw [totient_prod_primes Q fun q hq => (hQ q hq).1]; exact hprod
  have hr' : (φP : ℝ) ≤ ε / 2 * P := by
    rw [div_lt_iff₀ hPpos] at hr; linarith
  set L : ℝ := φP + 1 + ε
  filter_upwards [eventually_ge_atTop ⌈2 * L / ε⌉₊] with X hX
  have hX' : 2 * L / ε ≤ X := (Nat.le_ceil _).trans (by exact_mod_cast hX)
  have hXL : 2 * L ≤ ε * X := by rw [div_le_iff₀ hε] at hX'; linarith
  have hsieve := card_not_ES_le_sieve Q (fun q hq => hQ q hq) X
  have hc : (#{n ∈ range (X + 1) | ¬ ES n} : ℝ) ≤ φP * (((X + 3) / 4 / P : ℕ) : ℝ) + φP + 1 := by
    have := (Nat.cast_le (α := ℝ)).2 hsieve
    push_cast at this; linarith
  have hd1 : (((X + 3) / 4 / P : ℕ) : ℝ) ≤ (((X + 3) / 4 : ℕ) : ℝ) / P := Nat.cast_div_le
  have hd2 : (((X + 3) / 4 : ℕ) : ℝ) ≤ ((X : ℝ) + 3) / 4 := by
    have := Nat.cast_div_le (α := ℝ) (m := X + 3) (n := 4); push_cast at this; exact this
  have hφ0 : (0 : ℝ) ≤ φP := Nat.cast_nonneg _
  have h1 : (φP : ℝ) * (((X + 3) / 4 / P : ℕ) : ℝ) ≤ ε / 2 * (((X : ℝ) + 3) / 4) := by
    calc (φP : ℝ) * (((X + 3) / 4 / P : ℕ) : ℝ)
        ≤ φP * ((((X + 3) / 4 : ℕ) : ℝ) / P) := mul_le_mul_of_nonneg_left hd1 hφ0
      _ = (φP / P) * (((X + 3) / 4 : ℕ) : ℝ) := by ring
      _ ≤ (ε / 2) * (((X : ℝ) + 3) / 4) :=
          mul_le_mul hr.le hd2 (Nat.cast_nonneg _) (by positivity)
  nlinarith

open Finset in
/-- **The integers without a solution have density zero**:
`#{n ≤ X : ¬ ES n} / X → 0`. (Classical: Erdős 1950, Vaughan 1970; here through the single family
of `witOK_family` and Dirichlet's theorem for `q ≡ 2 (mod 3)`.) -/
theorem density_not_ES_zero :
    open Classical in
    Tendsto (fun X : ℕ => (#{n ∈ range (X + 1) | ¬ ES n} : ℝ) / X) atTop (𝓝 0) := by
  classical
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun X => lt_of_lt_of_le ha (by positivity), ?_⟩
  intro a ha
  filter_upwards [card_not_ES_eventually_le (show 0 < a / 2 by positivity),
    eventually_ge_atTop 1] with X hX hX1
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1
  rw [div_lt_iff₀ hXpos]
  nlinarith

end ErdosStrausDensity

#print axioms ErdosStrausDensity.witOK_family
#print axioms ErdosStrausDensity.card_not_ES_le_sieve
#print axioms ErdosStrausDensity.not_summable_prime_mod_three_eq_two
#print axioms ErdosStrausDensity.density_not_ES_zero
