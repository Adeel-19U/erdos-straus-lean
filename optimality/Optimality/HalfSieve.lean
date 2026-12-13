import Optimality.CondFamilies
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Brief 57's Lemmas A and B (`notes/half-sieve.md`) in Lean

Fix `e ≡ 3 (mod 4)` (prime or not) and write `χ(n) = jacobiSym n e`; `χ(−1) = −1`.
`AllR e n` says every prime factor `q` of `n` has `χ(q) = +1`.

1. **Lemma A** (`lemmaA`): if `n > 0` and `AllR e n`, there are no `a, b` dividing `n` with
   `e ∣ a + b` (`a·b ∣ n` is a special case). Proof: `χ(a) = χ(b) = 1`, but `b ≡ −a (mod e)` gives
   `χ(b) = χ(−1)χ(a) = −1`.
   Applied to `N₂ = (p + e)/4` and `N₁ = (e·p + 1)/4`: `noKind2_of_allR`, `noKind1_of_allR`,
   `noWitnessWith_of_allR` (no `witOK` witness of that kind using `e`, at any modulus).
2. **Lemma B** (`lemmaB`, parity): for `n > 0` coprime to `e`, `χ(n) = (−1)^{Ω_P(n)}` with
   `Ω_P(n)` the number of prime factors (with multiplicity) having `χ = −1`. Also `χ(N₂) = χ(p)`
   (`jacobi_N2`) and `χ(N₁) = 1` (`jacobi_N1`).
3. **`prop3` via Lemma A.** Every prime factor `q` of `(e + 1)/4` has `χ(q) = 1` (quadratic
   reciprocity, `allR_quarter`). So `noWitness_of_cofactors` (the algebra behind `prop3`) also follows
   from Lemma A: `noWitness_of_cofactors'`, whose cofactors only need `χ = +1` on their prime factors
   (`noWitness_of_cofactors_allR`), not primality `≡ 1 (mod e)`.
4. **Theorems 1 and 2 of Brief 57, conditional on the sieve** (`theorem1`, `theorem2`). The
   half-dimensional sieve lower bound (Bombieri–Vinogradov + the β-sieve; not in Mathlib) enters only
   as the explicit hypothesis `SieveKind2 e` / `SieveKind1 e`, a `Prop` (not an axiom), as `HypH` does
   in `prop3`. From it: the same lower bound `≫ x/(log x)^{3/2}` for hard primes `p ≤ x` with no
   kind-2 (resp. kind-1) witness using `e`, and infinitely many such primes.
-/

namespace ErdosStrausOptimality
namespace HalfSieve

open CondFamilies

/-! ### Lemma A -/

/-- Every prime factor `q` of `n` has Jacobi symbol `(q/e) = +1`. -/
def AllR (e n : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ n → jacobiSym q e = 1

/-- Under `AllR e n`, every divisor `m` of `n > 0` has `(m/e) = 1`. -/
theorem jacobi_of_dvd {e n m : ℕ} (hn : 0 < n) (hR : AllR e n) (hm : m ∣ n) :
    jacobiSym m e = 1 := by
  induction m using Nat.recOnMul with
  | zero => exact absurd (Nat.eq_zero_of_zero_dvd hm) hn.ne'
  | one => simp
  | prime p hp => exact hR p hp hm
  | mul a b iha ihb =>
    rw [Nat.cast_mul, jacobiSym.mul_left, iha (dvd_trans (Dvd.intro _ rfl) hm),
      ihb (dvd_trans (Dvd.intro_left _ rfl) hm), one_mul]

/-- **Lemma A.** If `e ≡ 3 (mod 4)`, `n > 0` and every prime factor of `n` has `(q/e) = +1`, then no
divisors `a, b` of `n` have `e ∣ a + b`. -/
theorem lemmaA {e n a b : ℕ} (he : e % 4 = 3) (hn : 0 < n) (hR : AllR e n)
    (ha : a ∣ n) (hb : b ∣ n) : ¬ e ∣ a + b := by
  intro h
  have hJa := jacobi_of_dvd hn hR ha
  have hJb := jacobi_of_dvd hn hR hb
  have hodd : Odd e := Nat.odd_iff.mpr (by omega)
  have hd : (e : ℤ) ∣ -(a : ℤ) - b := by
    have : (e : ℤ) ∣ ((a + b : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h
    rw [show -(a : ℤ) - b = -((a + b : ℕ) : ℤ) by push_cast; ring]
    exact (dvd_neg).mpr this
  have hmod : (b : ℤ) % e = (-(a : ℤ)) % e := (Int.modEq_iff_dvd.mpr hd).eq
  have := jacobiSym.mod_left' hmod
  rw [hJb, show (-(a : ℤ)) = -1 * a by ring, jacobiSym.mul_left, hJa,
    jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_three_mod_four he] at this
  norm_num at this

/-- Lemma A in the form used for witnesses: `a·b ∣ n` and `e ∣ a + b` are incompatible. -/
theorem lemmaA_mul {e n a b : ℕ} (he : e % 4 = 3) (hn : 0 < n) (hR : AllR e n)
    (hab : a * b ∣ n) : ¬ e ∣ a + b :=
  lemmaA he hn hR (dvd_trans (Dvd.intro _ rfl) hab) (dvd_trans (Dvd.intro_left _ rfl) hab)

/-- No kind-2 witness `(2, a, b, e)` for `p`, at any modulus. -/
def NoKind2With (p e : ℕ) : Prop := ∀ M a b, ¬ witOK (p % M) M (2, a, b, e) = true

/-- No kind-1 witness `(1, a, b, c)` with `c·e = a + b` for `p`, at any modulus. -/
def NoKind1With (p e : ℕ) : Prop :=
  ∀ M a b c, c * e = a + b → ¬ witOK (p % M) M (1, a, b, c) = true

/-- **Lemma A, kind 2.** If `e ≡ 3 (mod 4)`, `4 ∣ p + e` and every prime factor `q` of
`(p + e)/4` has `(q/e) = 1`, then `p` has no kind-2 witness using `e`. -/
theorem noKind2_of_allR {p e : ℕ} (he : e % 4 = 3) (h4 : 4 ∣ p + e)
    (hR : AllR e ((p + e) / 4)) : NoKind2With p e := by
  intro M a b h
  obtain ⟨-, -, hdiv, hab⟩ := typeII_of_witOK h
  obtain ⟨N, hN⟩ := h4
  have hN' : (p + e) / 4 = N := by omega
  rw [hN'] at hR
  rw [hN, show 4 * a * b = 4 * (a * b) by ring] at hab
  exact lemmaA_mul he (by omega) hR (Nat.dvd_of_mul_dvd_mul_left (by norm_num) hab) hdiv

/-- **Lemma A, kind 1.** If `e ≡ 3 (mod 4)` and every prime factor `q` of `(e·p + 1)/4` has
`(q/e) = 1`, then `p` has no kind-1 witness using `e`. -/
theorem noKind1_of_allR {p e : ℕ} (he : e % 4 = 3) (hR : AllR e ((e * p + 1) / 4)) :
    NoKind1With p e := by
  intro M a b c hce h
  obtain ⟨-, -, hab⟩ := typeI_dvd h hce
  obtain ⟨N, hN⟩ : 4 ∣ e * p + 1 := dvd_trans ⟨a * b, by ring⟩ hab
  have hN' : (e * p + 1) / 4 = N := by omega
  rw [hN'] at hR
  rw [hN, show 4 * a * b = 4 * (a * b) by ring] at hab
  exact lemmaA_mul he (by omega) hR (Nat.dvd_of_mul_dvd_mul_left (by norm_num) hab)
    ⟨c, by rw [← hce, Nat.mul_comm]⟩

/-- Both kinds: `NoWitnessWith p e` (as in `CondFamilies`). -/
theorem noWitnessWith_of_allR {p e : ℕ} (he : e % 4 = 3) (h4 : 4 ∣ p + e)
    (h2 : AllR e ((p + e) / 4)) (h1 : AllR e ((e * p + 1) / 4)) : NoWitnessWith p e :=
  ⟨noKind2_of_allR he h4 h2, noKind1_of_allR he h1⟩

/-! ### Lemma B (parity) -/

/-- `Ω_P(n)`: the prime factors of `n`, with multiplicity, with `(q/e) = −1`. -/
def omegaP (e n : ℕ) : ℕ := (n.primeFactorsList.filter fun q => jacobiSym q e = -1).length

theorem jacobi_list_prod {e : ℕ} : ∀ l : List ℕ, (∀ q ∈ l, jacobiSym q e ≠ 0) →
    jacobiSym (l.prod : ℕ) e = (-1) ^ (l.filter fun q => jacobiSym q e = -1).length
  | [], _ => by simp [jacobiSym.one_left]
  | q :: l, h => by
    rw [List.prod_cons, Nat.cast_mul, jacobiSym.mul_left,
      jacobi_list_prod l (fun r hr => h r (List.mem_cons_of_mem _ hr))]
    rcases jacobiSym.trichotomy q e with h0 | h1 | h2
    · exact absurd h0 (h q List.mem_cons_self)
    · simp [h1]
    · simp [h2, pow_succ, mul_comm]

/-- **Lemma B (parity).** For `n > 0` coprime to `e`, `(n/e) = (−1)^{Ω_P(n)}`. -/
theorem lemmaB {e n : ℕ} (hn : 0 < n) (hcop : Nat.Coprime n e) :
    jacobiSym n e = (-1) ^ omegaP e n := by
  have h := jacobi_list_prod (e := e) n.primeFactorsList fun q hq h0 => by
    have hqn : q ∣ n := Nat.dvd_of_mem_primeFactorsList hq
    have hq1 : Nat.Coprime q e := Nat.Coprime.coprime_dvd_left hqn hcop
    rw [jacobiSym.eq_zero_iff] at h0
    exact h0.2 (by rw [Int.gcd_natCast_natCast]; exact hq1)
  rwa [Nat.prod_primeFactorsList hn.ne'] at h

/-- `(4/e) = 1` for odd `e`. -/
theorem jacobi_four {e : ℕ} (hodd : Odd e) : jacobiSym 4 e = 1 := by
  have hg : Int.gcd 2 e = 1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, Int.gcd_natCast_natCast]
    exact (Nat.coprime_two_left.mpr hodd)
  rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
  exact jacobiSym.sq_one' hg

/-- `χ(N₂) = χ(p)` where `4·N₂ = p + e`. -/
theorem jacobi_N2 {p e : ℕ} (hodd : Odd e) (h4 : 4 ∣ p + e) :
    jacobiSym ((p + e) / 4 : ℕ) e = jacobiSym p e := by
  obtain ⟨N, hN⟩ := h4
  have hN' : (p + e) / 4 = N := by omega
  rw [hN']
  have h1 : jacobiSym ((p + e : ℕ) : ℤ) e = jacobiSym p e :=
    jacobiSym.mod_left' (by push_cast; simp)
  rw [hN, Nat.cast_mul, jacobiSym.mul_left, show ((4 : ℕ) : ℤ) = 4 by rfl, jacobi_four hodd,
    one_mul] at h1
  exact h1

/-- `χ(N₁) = 1` where `4·N₁ = e·p + 1`. -/
theorem jacobi_N1 {p e : ℕ} (hodd : Odd e) (h4 : 4 ∣ e * p + 1) :
    jacobiSym ((e * p + 1) / 4 : ℕ) e = 1 := by
  obtain ⟨N, hN⟩ := h4
  have hN' : (e * p + 1) / 4 = N := by omega
  rw [hN']
  have h1 : jacobiSym ((e * p + 1 : ℕ) : ℤ) e = jacobiSym 1 e :=
    jacobiSym.mod_left' (by push_cast; simp)
  rw [hN, Nat.cast_mul, jacobiSym.mul_left, show ((4 : ℕ) : ℤ) = 4 by rfl, jacobi_four hodd,
    one_mul, jacobiSym.one_left] at h1
  exact h1

/-! ### `prop3`'s algebra from Lemma A -/

/-- Every prime factor of `(e + 1)/4` has `(q/e) = 1`, for `e ≡ 3 (mod 4)` (quadratic reciprocity:
`e ≡ −1 (mod q)`; for `q = 2`, `e ≡ 7 (mod 8)`). -/
theorem allR_quarter {e : ℕ} (he : e % 4 = 3) : AllR e ((e + 1) / 4) := by
  intro q hq hdvd
  have hodd : Odd e := Nat.odd_iff.mpr (by omega)
  obtain ⟨s, hs⟩ : ∃ s, e + 1 = 4 * s := ⟨(e + 1) / 4, by omega⟩
  have hs' : (e + 1) / 4 = s := by omega
  rw [hs'] at hdvd
  rcases hq.eq_two_or_odd' with rfl | hqo
  · obtain ⟨u, hu⟩ := hdvd
    rw [show ((2 : ℕ) : ℤ) = 2 by rfl, jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
    have h7 : e % 8 = 7 := by omega
    simp [h7, show e % 2 = 1 by omega]
  · have hqe : q ∣ e + 1 := dvd_trans hdvd ⟨4, by rw [hs]; ring⟩
    have hmod : (e : ℤ) % q = (-1 : ℤ) % q := by
      have : (q : ℤ) ∣ (-1 : ℤ) - e := by
        have : (q : ℤ) ∣ ((e + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hqe
        rw [show (-1 : ℤ) - e = -((e + 1 : ℕ) : ℤ) by push_cast; ring]
        exact (dvd_neg).mpr this
      exact (Int.modEq_iff_dvd.mpr this).eq
    have hJ : jacobiSym e q = ZMod.χ₄ q := by
      rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one hqo]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hqo) with h1 | h3
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 hodd, hJ, ZMod.χ₄_nat_one_mod_four h1]
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four h3 he, hJ,
        ZMod.χ₄_nat_three_mod_four h3]
      norm_num

/-- `AllR` is multiplicative. -/
theorem allR_mul {e m n : ℕ} (hm : AllR e m) (hn : AllR e n) : AllR e (m * n) := by
  intro q hq hdvd
  rcases (Nat.Prime.dvd_mul hq).mp hdvd with h | h
  · exact hm q hq h
  · exact hn q hq h

/-- A prime `f ≡ 1 (mod e)` has `AllR e f`. -/
theorem allR_prime_one {e f : ℕ} (hf : f.Prime) (hfe : f % e = 1) : AllR e f := by
  intro q hq hdvd
  rw [(Nat.prime_dvd_prime_iff_eq hq hf).mp hdvd]
  have he1 : 1 < e := by
    rcases e with _ | _ | e
    · rw [Nat.mod_zero] at hfe; exact absurd hfe hf.ne_one
    · rw [Nat.mod_one] at hfe; exact absurd hfe (by norm_num)
    · omega
  have hm : f % e = 1 % e := by rw [hfe, Nat.mod_eq_of_lt he1]
  have hz : (f : ℤ) % e = (1 : ℤ) % e := by exact_mod_cast hm
  rw [jacobiSym.mod_left' hz, jacobiSym.one_left]

/-- **Generalised cofactor lemma.** `e ≡ 3 (mod 4)`, `p + e = 4·s·f` and `e·p + 1 = 4·s·g` with
`s = (e+1)/4` and the prime factors of `f` and `g` all in `R`: then no witness using `e`. -/
theorem noWitness_of_cofactors_allR {e p f g : ℕ} (he : e % 4 = 3)
    (h2 : p + e = 4 * ((e + 1) / 4 * f)) (h1 : e * p + 1 = 4 * ((e + 1) / 4 * g))
    (hf : AllR e f) (hg : AllR e g) : NoWitnessWith p e := by
  refine noWitnessWith_of_allR he ⟨_, h2⟩ ?_ ?_
  · rw [h2, Nat.mul_div_cancel_left _ (by norm_num)]; exact allR_mul (allR_quarter he) hf
  · rw [h1, Nat.mul_div_cancel_left _ (by norm_num)]; exact allR_mul (allR_quarter he) hg

/-- **`noWitness_of_cofactors` (the algebra of `prop3`) re-proved from Lemma A**, same statement. -/
theorem noWitness_of_cofactors' {e K t : ℕ} (he : e % 4 = 3) (heK : e ∣ K) (hK : 0 < K)
    (ht : 0 < t) (hf : (1 + K * t).Prime) (hg : (1 + e * K * t).Prime) :
    NoWitnessWith (1 + (e + 1) * K * t) e := by
  obtain ⟨s, hs⟩ : ∃ s, e + 1 = 4 * s := ⟨(e + 1) / 4, by omega⟩
  have hs' : (e + 1) / 4 = s := by omega
  have heK' : e ≤ K := Nat.le_of_dvd hK heK
  have hKt : K ≤ K * t := Nat.le_mul_of_pos_right K ht
  have h1 : 1 % e = 1 := Nat.mod_eq_of_lt (by omega)
  have hfe : (1 + K * t) % e = 1 := by
    obtain ⟨j, rfl⟩ := heK
    rw [show 1 + e * j * t = 1 + e * (j * t) by ring, Nat.add_mul_mod_self_left, h1]
  have hge : (1 + e * K * t) % e = 1 := by
    rw [show 1 + e * K * t = 1 + e * (K * t) by ring, Nat.add_mul_mod_self_left, h1]
  refine noWitness_of_cofactors_allR he (f := 1 + K * t) (g := 1 + e * K * t) ?_ ?_
    (allR_prime_one hf hfe) (allR_prime_one hg hge)
  · rw [hs', show 1 + (e + 1) * K * t + e = (e + 1) * (1 + K * t) by ring, hs]; ring
  · rw [hs', show e * (1 + (e + 1) * K * t) + 1 = (e + 1) * (1 + e * K * t) by ring, hs]; ring

/-! ### Theorems 1 and 2 of Brief 57, with the sieve as an explicit hypothesis -/

/-- A hard prime: prime and in Mordell's classes mod 840. -/
def Hard (p : ℕ) : Prop := p.Prime ∧ p % 840 ∈ EXC

theorem Hard.mod24 {p : ℕ} (h : Hard p) : p % 24 = 1 := by
  have hr : ∀ r ∈ EXC, r % 24 = 1 := by decide
  rw [← Nat.mod_mod_of_dvd p (show 24 ∣ 840 by norm_num)]
  exact hr _ h.2

/-- The counting function `#{p ≤ x : p ∈ S}` (as a real). -/
noncomputable def cnt (S : Set ℕ) (x : ℕ) : ℝ := ({p | p ≤ x ∧ p ∈ S}.ncard : ℝ)

/-- `#{p ≤ x : p ∈ S} ≥ c·x/(log x)^{3/2}` for some `c > 0` and all large `x`. -/
def LowerBound32 (S : Set ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → c * x / Real.log x ^ (3 / 2 : ℝ) ≤ cnt S x

/-- **The sieve input of Theorem 1** (Brief 57 §2, Steps 1–7: half-dimensional β-sieve at level
`x^{1/2}(log x)^{−B}` from Bombieri–Vinogradov). A hypothesis, not an axiom; not proved in Lean. -/
def SieveKind2 (e : ℕ) : Prop := LowerBound32 {p | Hard p ∧ AllR e ((p + e) / 4)}

/-- **The sieve input of Theorem 2** (the same with `(e·p + 1)/4`). -/
def SieveKind1 (e : ℕ) : Prop := LowerBound32 {p | Hard p ∧ AllR e ((e * p + 1) / 4)}

theorem cnt_mono {S T : Set ℕ} (h : S ⊆ T) (x : ℕ) : cnt S x ≤ cnt T x := by
  unfold cnt
  exact_mod_cast Set.ncard_le_ncard
    (show {p | p ≤ x ∧ p ∈ S} ⊆ {p | p ≤ x ∧ p ∈ T} from fun p hp => ⟨hp.1, h hp.2⟩)
    ((Set.finite_Iic x).subset fun p hp => hp.1)

theorem LowerBound32.mono {S T : Set ℕ} (h : S ⊆ T) (hS : LowerBound32 S) : LowerBound32 T := by
  obtain ⟨c, hc, x₀, hx⟩ := hS
  exact ⟨c, hc, x₀, fun x hx' => (hx x hx').trans (cnt_mono h x)⟩

/-- `x/(log x)^{3/2} → ∞`. -/
theorem tendsto_div_log32 :
    Filter.Tendsto (fun x : ℝ => x / Real.log x ^ (3 / 2 : ℝ)) Filter.atTop Filter.atTop := by
  have ho := isLittleO_log_rpow_rpow_atTop (3 / 2 : ℝ) (show (0 : ℝ) < 1 by norm_num)
  have h0 := ho.tendsto_div_nhds_zero
  have hpos : ∀ᶠ x : ℝ in Filter.atTop, 0 < Real.log x ^ (3 / 2 : ℝ) / x ^ (1 : ℝ) := by
    filter_upwards [Filter.eventually_gt_atTop (Real.exp 1)] with x hx
    have hx0 : 0 < x := lt_trans (Real.exp_pos 1) hx
    have hl : 1 < Real.log x := by
      rw [Real.lt_log_iff_exp_lt hx0]; exact hx
    positivity
  have h := (Filter.Tendsto.inv_tendsto_nhdsGT_zero
    (tendsto_nhdsWithin_iff.mpr ⟨h0, hpos⟩))
  refine h.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with x hx
  simp only [Pi.inv_apply, Real.rpow_one, inv_div]

/-- A lower bound `≫ x/(log x)^{3/2}` forces infinitely many elements. -/
theorem LowerBound32.infinite {S : Set ℕ} (h : LowerBound32 S) : S.Infinite := by
  obtain ⟨c, hc, x₀, hx⟩ := h
  intro hfin
  have hT : Filter.Tendsto (fun x : ℕ => c * ((x : ℝ) / Real.log x ^ (3 / 2 : ℝ)))
      Filter.atTop Filter.atTop :=
    (tendsto_div_log32.const_mul_atTop hc).comp tendsto_natCast_atTop_atTop
  obtain ⟨x, hx1, hx2⟩ := ((hT.eventually_gt_atTop (S.ncard : ℝ)).and
    (Filter.eventually_ge_atTop x₀)).exists
  have hle : cnt S x ≤ S.ncard := by
    unfold cnt
    exact_mod_cast Set.ncard_le_ncard (show {p | p ≤ x ∧ p ∈ S} ⊆ S from fun p hp => hp.2) hfin
  have := hx x hx2
  rw [mul_div_assoc] at this
  linarith

/-- **Theorem 1 of Brief 57, given the sieve input.** For `e ≡ 3 (mod 4)`: hard primes `p ≤ x` with
no kind-2 witness using `e` number `≫ x/(log x)^{3/2}`; in particular there are infinitely many. -/
theorem theorem1 {e : ℕ} (he : e % 4 = 3) (hS : SieveKind2 e) :
    LowerBound32 {p | Hard p ∧ NoKind2With p e} ∧ {p | Hard p ∧ NoKind2With p e}.Infinite := by
  have hsub : {p | Hard p ∧ AllR e ((p + e) / 4)} ⊆ {p | Hard p ∧ NoKind2With p e} := by
    rintro p ⟨hp, hR⟩
    refine ⟨hp, noKind2_of_allR he ?_ hR⟩
    have := hp.mod24
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hL := hS.mono hsub
  exact ⟨hL, hL.infinite⟩

/-- **Theorem 2 of Brief 57, given the sieve input.** The same for kind 1 and `(e·p + 1)/4`. -/
theorem theorem2 {e : ℕ} (he : e % 4 = 3) (hS : SieveKind1 e) :
    LowerBound32 {p | Hard p ∧ NoKind1With p e} ∧ {p | Hard p ∧ NoKind1With p e}.Infinite := by
  have hsub : {p | Hard p ∧ AllR e ((e * p + 1) / 4)} ⊆ {p | Hard p ∧ NoKind1With p e} :=
    fun p ⟨hp, hR⟩ => ⟨hp, noKind1_of_allR he hR⟩
  have hL := hS.mono hsub
  exact ⟨hL, hL.infinite⟩

end HalfSieve
end ErdosStrausOptimality
