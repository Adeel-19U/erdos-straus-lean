import Optimality.SquareBarrier

/-!
# The corrected main term M* in Lean (Brief 135)

Brief 131 (`notes/es-scout.md` on `research-notes`) splits the divisor count behind (H_e),
`S_e(N) = #{d ∣ N : d ≡ −1 (mod e)}`, for a prime `e ≡ 3 (mod 4)` with `e ∤ N`, by characters mod `e`:
`S_e = M_e + Err_e`, where the principal and the real (Legendre) character give the main term
`M_e(N) = (τ(N) − J_e(N))/(e − 1)`, `J_e(N) = Σ_{d ∣ N} (d/e)`, and `Err_e` is the non-real characters.
To stay in `ℤ` we work with the numerator `Mnum e N = τ(N) − J_e(N) = (e − 1)·M_e(N)`.

This file proves the three structural facts about the main term (the decomposition `S = M + Err` itself,
with the non-real characters, is **not** formalised here):

1. **The real-character count.** `J_le_tau`: `J_e(N) ≤ τ(N)` always; `J_eq_tau_iff`: equality iff every
   divisor has `(d/e) = 1`; `J_eq_tau_iff_prime`: iff every *prime* `q ∣ N` has `(q/e) = 1` (multiplicativity
   of the Jacobi symbol). `S_eq_zero_of_J_eq_tau` / `S_eq_zero_of_Mnum_eq_zero`: for `e ≡ 3 (mod 4)`,
   `M_e = 0 ⇒ S_e = 0` (a divisor `≡ −1` would have symbol `(−1/e) = −1`). For prime `e ∤ N`,
   `Mnum_eq_two_mul_card`: `τ − J = 2·#{d ∣ N : (d/e) = −1}`.
2. **Squares** (`mstar_square`, the main-term form of `square_wall`): for `e ≡ 3 (mod 4)` prime to `s`,
   `J_e = τ` for `N = (s² + e)/4` and for `N = (e·s² + 1)/4` whenever these are integers. So `M* ≡ 0` on
   squares: the main term passes the square test of `claude/CORE.md` §10.
3. **Admissible e** (`mstar_pos_of_admissible`): for `p ≡ 1 (mod 8)` (every prime in Mordell's classes
   `EXC`) and `e ≡ 3 (mod 4)` with `(e/p) = −1`, the odd part of `N = (p + e)/4` has `(·/e) = −1`, so
   `J_e(N) < τ(N)`, i.e. `M_e(N) > 0`. The proof is reciprocity (CORE §7): `(y/e) = (−e/y) = (p/y) = (y/p)`
   and `(N/p) = (e/p) = −1`. Nothing here uses that `p` is prime; primality enters through the *existence*
   of an admissible `e` (for `p = s²`, `(e/s²) ∈ {0, 1}`, so no `e` is admissible: consistent with (2)).

Labels: everything here is **Lean**. That `S_e` tracks `M*` on hard primes is **computed** (Brief 131);
that it does so for every large prime (the Err conjecture) is open.
-/

namespace ErdosStrausOptimality
namespace MStar

open SquareBarrier

/-! ### Definitions -/

/-- The Jacobi-weighted divisor sum `J_e(N) = Σ_{d ∣ N} (d/e)`. -/
def J (e N : ℕ) : ℤ := ∑ d ∈ N.divisors, jacobiSym d e

/-- The number of divisors `τ(N)`, as an integer. -/
def tau (N : ℕ) : ℤ := (N.divisors.card : ℤ)

/-- The main-term numerator `(e − 1)·M_e(N) = τ(N) − J_e(N)`. -/
def Mnum (e N : ℕ) : ℤ := tau N - J e N

/-- The divisor count `S_e(N) = #{d ∣ N : d ≡ −1 (mod e)}`. -/
def S (e N : ℕ) : ℕ := (N.divisors.filter (fun d => e ∣ d + 1)).card

/-! ### 1. The real-character count -/

theorem tau_sub_J (e N : ℕ) : tau N - J e N = ∑ d ∈ N.divisors, (1 - jacobiSym d e) := by
  unfold tau J
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem one_sub_jacobi_nonneg (d e : ℕ) : 0 ≤ 1 - jacobiSym d e := by
  rcases jacobiSym.trichotomy d e with h | h | h <;> rw [h] <;> norm_num

/-- `J_e(N) ≤ τ(N)`, i.e. `M_e(N) ≥ 0`. -/
theorem J_le_tau (e N : ℕ) : J e N ≤ tau N := by
  have := tau_sub_J e N
  have : 0 ≤ ∑ d ∈ N.divisors, (1 - jacobiSym d e) :=
    Finset.sum_nonneg fun d _ => one_sub_jacobi_nonneg d e
  linarith

theorem Mnum_nonneg (e N : ℕ) : 0 ≤ Mnum e N := by
  have := J_le_tau e N; unfold Mnum; linarith

/-- `J_e(N) = τ(N)` iff every divisor `d ∣ N` has `(d/e) = 1`. -/
theorem J_eq_tau_iff {e N : ℕ} : J e N = tau N ↔ ∀ d ∈ N.divisors, jacobiSym d e = 1 := by
  have h := tau_sub_J e N
  constructor
  · intro hJ d hd
    have h0 : ∑ d ∈ N.divisors, (1 - jacobiSym d e) = 0 := by rw [← h, hJ, sub_self]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun d _ => one_sub_jacobi_nonneg d e).mp h0 d hd
    linarith
  · intro hall
    have h0 : ∑ d ∈ N.divisors, (1 - jacobiSym d e) = 0 :=
      Finset.sum_eq_zero fun d hd => by rw [hall d hd, sub_self]
    linarith

/-- **Multiplicativity**: for `N ≠ 0`, `J_e(N) = τ(N)` iff every prime `q ∣ N` has `(q/e) = 1`. -/
theorem J_eq_tau_iff_prime {e N : ℕ} (hN : N ≠ 0) :
    J e N = tau N ↔ ∀ q, q.Prime → q ∣ N → jacobiSym q e = 1 := by
  rw [J_eq_tau_iff]
  constructor
  · intro h q _ hq
    exact h q (Nat.mem_divisors.mpr ⟨hq, hN⟩)
  · intro h d hd
    have hdN := (Nat.mem_divisors.mp hd).1
    have key : ∀ m, m ∣ N → jacobiSym m e = 1 := by
      intro m
      induction m using Nat.recOnMul with
      | zero => intro h0; exact absurd (Nat.eq_zero_of_zero_dvd h0) hN
      | one => intro _; simp
      | prime q hq => exact h q hq
      | mul a b iha ihb =>
        intro hab
        have ha := iha (Nat.dvd_trans (Dvd.intro b rfl) hab)
        have hb := ihb (Nat.dvd_trans (Dvd.intro_left a rfl) hab)
        push_cast
        rw [jacobiSym.mul_left, ha, hb, one_mul]
    exact key d hdN

theorem Mnum_eq_zero_iff {e N : ℕ} : Mnum e N = 0 ↔ J e N = tau N := by
  unfold Mnum; constructor <;> intro h <;> linarith

/-- For `e ≡ 3 (mod 4)`, a divisor `d ≡ −1 (mod e)` has `(d/e) = −1`. -/
theorem jacobi_of_dvd_succ {e d : ℕ} (he : e % 4 = 3) (hd : e ∣ d + 1) : jacobiSym d e = -1 := by
  have heo : Odd e := Nat.odd_iff.mpr (by omega)
  have hm : (d : ℤ) ≡ -1 [ZMOD e] := by
    apply Int.modEq_iff_dvd.mpr
    obtain ⟨t, ht⟩ := hd
    exact ⟨-t, by
      have : ((d + 1 : ℕ) : ℤ) = ((e * t : ℕ) : ℤ) := by rw [ht]
      push_cast at this; linear_combination -this⟩
  rw [jacobiSym.mod_left' hm, jacobiSym.at_neg_one heo, ZMod.χ₄_nat_three_mod_four he]

/-- **`M_e = 0 ⇒ S_e = 0`** (in the form `J_e = τ`): if every divisor of `N` has `(d/e) = 1`, then no
divisor is `≡ −1 (mod e)`. -/
theorem no_divisor_of_J_eq_tau {e N : ℕ} (he : e % 4 = 3) (hJ : J e N = tau N) :
    ∀ d ∈ N.divisors, ¬ e ∣ d + 1 := by
  intro d hd hed
  have h1 := J_eq_tau_iff.mp hJ d hd
  rw [jacobi_of_dvd_succ he hed] at h1
  norm_num at h1

theorem S_eq_zero_of_J_eq_tau {e N : ℕ} (he : e % 4 = 3) (hJ : J e N = tau N) : S e N = 0 := by
  unfold S
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact no_divisor_of_J_eq_tau he hJ

/-- **`M_e = 0 ⇒ S_e = 0`** for `e ≡ 3 (mod 4)`. -/
theorem S_eq_zero_of_Mnum_eq_zero {e N : ℕ} (he : e % 4 = 3) (hM : Mnum e N = 0) : S e N = 0 :=
  S_eq_zero_of_J_eq_tau he (Mnum_eq_zero_iff.mp hM)

/-- A divisor with `(d/e) ≠ 1` makes the main term positive: `J_e < τ`, `M_e > 0`. -/
theorem J_lt_tau_of_divisor {e N d : ℕ} (hd : d ∈ N.divisors) (hJd : jacobiSym d e ≠ 1) :
    J e N < tau N := by
  rcases lt_or_eq_of_le (J_le_tau e N) with h | h
  · exact h
  · exact absurd (J_eq_tau_iff.mp h d hd) hJd

/-- For prime `e ∤ N`: `τ(N) − J_e(N) = 2·#{d ∣ N : (d/e) = −1}`; so `(e − 1)·M_e` is even and counts the
divisors that are non-residues mod `e`. -/
theorem Mnum_eq_two_mul_card {e N : ℕ} (he : e.Prime) (heN : ¬ e ∣ N) :
    Mnum e N = 2 * ((N.divisors.filter (fun d : ℕ => jacobiSym (d : ℤ) e = -1)).card : ℤ) := by
  unfold Mnum
  rw [tau_sub_J, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hde : ¬ e ∣ d := fun h => heN (Nat.dvd_trans h (Nat.mem_divisors.mp hd).1)
  have hne : jacobiSym d e ≠ 0 := by
    apply jacobiSym.ne_zero
    show Int.gcd ((d : ℕ) : ℤ) ((e : ℕ) : ℤ) = 1
    rw [Int.gcd_natCast_natCast]
    exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd he).mpr hde)
  rcases jacobiSym.trichotomy d e with h | h | h
  · exact absurd h hne
  · simp [h]
  · simp [h]

/-! ### 2. Squares: `J_e = τ`, i.e. `M* ≡ 0` -/

theorem sq_mod_eight_of_odd {s : ℕ} (hs : s % 2 = 1) : s ^ 2 % 8 = 1 := by
  rw [Nat.pow_mod]
  have : s % 8 < 8 := Nat.mod_lt _ (by norm_num)
  interval_cases h' : s % 8 <;> omega

/-- Type II analogue of `jacobi_eq_one_of_dvd`: for `e ≡ 3 (mod 4)`, `x ∣ s² + e` with `gcd(s, x) = 1`
(and `e ≡ 7 (mod 8)` if `x` is even), `(x/e) = 1`. -/
theorem jacobi_eq_one_of_dvd_II {s e x : ℕ} (he : e % 4 = 3) (h8 : 2 ∣ x → e % 8 = 7) (hx : 0 < x)
    (hcop : Nat.Coprime s x) (hdiv : x ∣ s ^ 2 + e) : jacobiSym x e = 1 := by
  have heo : Odd e := Nat.odd_iff.mpr (by omega)
  obtain ⟨k, y, hy, hxy⟩ := Nat.exists_eq_two_pow_mul_odd hx.ne'
  rw [hxy]; push_cast
  rw [jacobiSym.mul_left, jacobiSym.pow_left]
  have h2 : jacobiSym 2 e ^ k = 1 := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk, pow_zero]
    · have he8 : e % 8 = 7 := h8 (by
        rw [hxy]; exact Dvd.dvd.mul_right (dvd_pow_self 2 hk.ne') _)
      rw [jacobiSym.at_two heo, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [show e % 2 = 1 by omega, he8]
  have hyx : y ∣ x := Dvd.intro_left _ hxy.symm
  have hyd : y ∣ s ^ 2 + e := Nat.dvd_trans hyx hdiv
  have hcy : Nat.Coprime s y := Nat.Coprime.coprime_dvd_right hyx hcop
  have hy1 : jacobiSym y e = 1 := by
    rw [jacobi_recip_three he hy]
    have hd : (y : ℤ) ∣ (s : ℤ) ^ 2 - (-(e : ℤ)) := by
      obtain ⟨t, ht⟩ := hyd
      exact ⟨t, by
        have : ((s ^ 2 + e : ℕ) : ℤ) = ((y * t : ℕ) : ℤ) := by rw [ht]
        push_cast at this
        linear_combination this⟩
    rw [jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr hd)]
    apply jacobiSym.sq_one'
    show Int.gcd ((s : ℕ) : ℤ) (y : ℤ) = 1
    rw [Int.gcd_natCast_natCast]; exact hcy
  rw [h2, hy1, one_mul]

/-- **Type II square, main term**: for `e ≡ 3 (mod 4)` with `gcd(s, e) = 1` and `4 ∣ s² + e`,
`J_e((s² + e)/4) = τ((s² + e)/4)`. -/
theorem J_eq_tau_typeII_square {s e : ℕ} (he : e % 4 = 3) (hse : Nat.Coprime s e)
    (h4 : 4 ∣ s ^ 2 + e) : J e ((s ^ 2 + e) / 4) = tau ((s ^ 2 + e) / 4) := by
  rw [J_eq_tau_iff]
  intro d hd
  obtain ⟨hdN, hN0⟩ := Nat.mem_divisors.mp hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => by subst h; exact hN0 (Nat.eq_zero_of_zero_dvd hdN))
  have h4d : 4 * d ∣ s ^ 2 + e := by
    obtain ⟨t, ht⟩ := hdN
    exact ⟨t, by rw [mul_assoc, ← ht]; exact (Nat.mul_div_cancel' h4).symm⟩
  have hdiv : d ∣ s ^ 2 + e := Nat.dvd_trans (Dvd.intro_left 4 rfl) h4d
  have hcop : Nat.Coprime s (s ^ 2 + e) := by
    have : s ^ 2 + e = e + s * s := by ring
    rw [this, Nat.coprime_add_mul_left_right]; exact hse
  have hs : s % 2 = 1 := by
    rcases Nat.even_or_odd s with ⟨t, rfl⟩ | hs
    · have : (t + t) ^ 2 + e = 4 * (t ^ 2) + e := by ring
      rw [this] at h4; omega
    · exact Nat.odd_iff.mp hs
  have hs8 := sq_mod_eight_of_odd hs
  refine jacobi_eq_one_of_dvd_II he (fun h2 => ?_) hd0 (Nat.Coprime.coprime_dvd_right hdiv hcop) hdiv
  have : 8 ∣ s ^ 2 + e := Nat.dvd_trans (by
    obtain ⟨u, hu⟩ := h2; exact ⟨u, by rw [hu]; ring⟩) h4d
  omega

/-- **Type I square, main term**: for `e ≡ 3 (mod 4)` and `4 ∣ e·s² + 1`,
`J_e((e·s² + 1)/4) = τ((e·s² + 1)/4)` (no coprimality needed). -/
theorem J_eq_tau_typeI_square {s e : ℕ} (he : e % 4 = 3) (h4 : 4 ∣ e * s ^ 2 + 1) :
    J e ((e * s ^ 2 + 1) / 4) = tau ((e * s ^ 2 + 1) / 4) := by
  rw [J_eq_tau_iff]
  intro d hd
  obtain ⟨hdN, hN0⟩ := Nat.mem_divisors.mp hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => by subst h; exact hN0 (Nat.eq_zero_of_zero_dvd hdN))
  have h4d : 4 * d ∣ e * s ^ 2 + 1 := by
    obtain ⟨t, ht⟩ := hdN
    exact ⟨t, by rw [mul_assoc, ← ht]; exact (Nat.mul_div_cancel' h4).symm⟩
  have hdiv : d ∣ e * s ^ 2 + 1 := Nat.dvd_trans (Dvd.intro_left 4 rfl) h4d
  have hs : s % 2 = 1 := by
    rcases Nat.even_or_odd s with ⟨t, rfl⟩ | hs
    · have : e * (t + t) ^ 2 + 1 = 4 * (e * t ^ 2) + 1 := by ring
      rw [this] at h4; omega
    · exact Nat.odd_iff.mp hs
  have hs8 := sq_mod_eight_of_odd hs
  have hes : (e * s ^ 2) % 8 = e % 8 := by rw [Nat.mul_mod, hs8, Nat.mul_one, Nat.mod_mod]
  refine jacobi_eq_one_of_dvd he (fun h2 => ?_) hd0 hdiv
  have : 8 ∣ e * s ^ 2 + 1 := Nat.dvd_trans (by
    obtain ⟨u, hu⟩ := h2; exact ⟨u, by rw [hu]; ring⟩) h4d
  omega

/-- **`mstar_square`** (the main-term form of `square_wall`). For `s` prime to 210 and a prime
`e ≡ 3 (mod 4)` with `e ∤ s`: `s²` lies in Mordell's classes mod 840, and `J_e = τ` (so `M_e = 0` and
`S_e = 0`) both for `N = (s² + e)/4` and for `N = (e·s² + 1)/4` whenever they are integers. -/
theorem mstar_square {s e : ℕ} (hs : Nat.Coprime s 210) (he : e.Prime) (he4 : e % 4 = 3)
    (hes : ¬ e ∣ s) :
    s ^ 2 % 840 ∈ EXC ∧
    (4 ∣ s ^ 2 + e → Mnum e ((s ^ 2 + e) / 4) = 0 ∧ S e ((s ^ 2 + e) / 4) = 0) ∧
    (4 ∣ e * s ^ 2 + 1 → Mnum e ((e * s ^ 2 + 1) / 4) = 0 ∧ S e ((e * s ^ 2 + 1) / 4) = 0) := by
  have hse : Nat.Coprime s e := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd he).mpr hes)
  refine ⟨sq_mod_840_mem_EXC hs, fun h4 => ?_, fun h4 => ?_⟩
  · have hJ := J_eq_tau_typeII_square he4 hse h4
    exact ⟨Mnum_eq_zero_iff.mpr hJ, S_eq_zero_of_J_eq_tau he4 hJ⟩
  · have hJ := J_eq_tau_typeI_square (s := s) he4 h4
    exact ⟨Mnum_eq_zero_iff.mpr hJ, S_eq_zero_of_J_eq_tau he4 hJ⟩

/-! ### 3. Admissible `e`: `M_e > 0` -/

/-- For `p ≡ 1 (mod 8)` and `e ≡ 3 (mod 4)` with `(e/p) = −1`, the odd part `y` of `N = (p + e)/4` is a
divisor with `(y/e) = −1`. Reciprocity (CORE §7): `(y/e) = (−e/y) = (p/y) = (y/p)` and `(y/p) = (N/p) =
(4N/p) = (e/p)`. -/
theorem exists_divisor_jacobi_neg {p e : ℕ} (hp8 : p % 8 = 1) (he : e % 4 = 3)
    (hadm : jacobiSym e p = -1) : ∃ d ∈ ((p + e) / 4).divisors, jacobiSym d e = -1 := by
  set N := (p + e) / 4 with hNdef
  have h4N : 4 * N = p + e := by rw [hNdef]; omega
  have hN0 : N ≠ 0 := by omega
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  obtain ⟨k, y, hy, hNy⟩ := Nat.exists_eq_two_pow_mul_odd hN0
  have hyN : y ∣ N := Dvd.intro_left _ hNy.symm
  refine ⟨y, Nat.mem_divisors.mpr ⟨hyN, hN0⟩, ?_⟩
  -- (N/p) = −1
  have hNp : jacobiSym N p = -1 := by
    have hm : ((4 * N : ℕ) : ℤ) ≡ (e : ℤ) [ZMOD p] := by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-1, by rw [h4N]; push_cast; ring⟩
    have h1 := jacobiSym.mod_left' hm
    rw [hadm] at h1
    have h4 : jacobiSym 4 p = 1 := by
      have h := jacobiSym.sq_one' (a := 2) (b := p) (by
        show Int.gcd ((2 : ℕ) : ℤ) (p : ℤ) = 1
        rw [Int.gcd_natCast_natCast]
        exact Nat.coprime_two_left.mpr hpo)
      simpa using h
    push_cast at h1
    rw [jacobiSym.mul_left, h4, one_mul] at h1
    exact h1
  -- (y/p) = −1, since (2/p) = 1
  have hyp : jacobiSym y p = -1 := by
    have h2p : jacobiSym 2 p = 1 := by
      rw [jacobiSym.at_two hpo, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [show p % 2 = 1 by omega, hp8]
    rw [hNy] at hNp; push_cast at hNp
    rw [jacobiSym.mul_left, jacobiSym.pow_left, h2p, one_pow, one_mul] at hNp
    exact hNp
  -- (y/e) = (−e/y) = (p/y) = (y/p)
  rw [jacobi_recip_three he hy]
  have hyd : y ∣ p + e := Nat.dvd_trans hyN ⟨4, by omega⟩
  have hm : (p : ℤ) ≡ -(e : ℤ) [ZMOD y] := by
    apply Int.modEq_iff_dvd.mpr
    obtain ⟨t, ht⟩ := hyd
    exact ⟨-t, by
      have : ((p + e : ℕ) : ℤ) = ((y * t : ℕ) : ℤ) := by rw [ht]
      push_cast at this; linear_combination -this⟩
  rw [← jacobiSym.mod_left' hm, jacobiSym.quadratic_reciprocity_one_mod_four (by omega) hy]
  exact hyp

/-- **`M_e > 0` at an admissible `e`**, for every `p ≡ 1 (mod 8)`: `J_e((p + e)/4) < τ((p + e)/4)`. -/
theorem mstar_pos_of_mod_eight {p e : ℕ} (hp8 : p % 8 = 1) (he : e % 4 = 3)
    (hadm : jacobiSym e p = -1) :
    J e ((p + e) / 4) < tau ((p + e) / 4) ∧ 0 < Mnum e ((p + e) / 4) := by
  obtain ⟨d, hd, hJd⟩ := exists_divisor_jacobi_neg hp8 he hadm
  have h := J_lt_tau_of_divisor hd (by rw [hJd]; norm_num)
  exact ⟨h, by unfold Mnum; linarith⟩

/-- Every residue in Mordell's classes `EXC` mod 840 is `≡ 1 (mod 8)`. -/
theorem mod_eight_of_EXC {p : ℕ} (h : p % 840 ∈ EXC) : p % 8 = 1 := by
  have h8 : p % 8 = p % 840 % 8 := (Nat.mod_mod_of_dvd p (by norm_num : 8 ∣ 840)).symm
  rw [h8]
  simp only [EXC, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h <;> rw [h]

/-- **`mstar_pos_of_admissible`.** For a hard prime `p` (`p mod 840` in Mordell's classes) and an
`e ≡ 3 (mod 4)` with `(e/p) = −1` (Legendre symbol, as `p` is prime): `N = (p + e)/4` has `J_e(N) < τ(N)`,
i.e. `M_e(N) > 0`. (Primality of `p` is not used by the proof; it is what makes admissible `e` exist.) -/
theorem mstar_pos_of_admissible {p e : ℕ} [Fact p.Prime] (hexc : p % 840 ∈ EXC) (he : e % 4 = 3)
    (hadm : legendreSym p e = -1) :
    J e ((p + e) / 4) < tau ((p + e) / 4) ∧ 0 < Mnum e ((p + e) / 4) := by
  rw [jacobiSym.legendreSym.to_jacobiSym] at hadm
  exact mstar_pos_of_mod_eight (mod_eight_of_EXC hexc) he (by exact_mod_cast hadm)

end MStar
end ErdosStrausOptimality
