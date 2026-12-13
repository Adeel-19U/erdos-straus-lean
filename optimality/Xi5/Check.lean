import Mathlib.Data.Nat.ModEq
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# The three checkers and their soundness

This file defines three Boolean checkers, one per parameter type of `notes/frontier-theory.md`
§5.1 (ab, B, ad), and proves what each one rules out. Here `P` is the 17-part 17^j of a family
modulus. The checkers are run by `decide +kernel` in the generated files `Xi5/L*.lean`; nothing
about the data needs to be trusted, because each soundness lemma holds for all inputs.

* `abTwo P a t τ` (and the earlier `abOne P a t τ τ'`): no solution of the **ab core** at (a, t):
  c, e ≥ 1 with 4atce = 4a²t + Pe + P and P ∣ e + τ (`abTwo_sound`, `abOne_sound`).
* `bOne P T m d`: no solution of the **B core** with min(a, w) = m:
  4adw = Pg + 1, g ∣ a + w, P ∣ τ + 4a²d, τ ∈ T (`bCore_false`).
* `adOne P K x y`: no solution of the **ad core** at (x, y) with 17^k = K:
  a₁(4d₁xy) = x + y + a₁K (`adOne_sound`).

The generated files run the copies of these checkers written in the kernel's primitive `Nat`
operations (`abTwoF`, `limABF`, `adQF`, `adLimF`; Brief 53), through `boxCheck_sound_of`; each copy
is proved equal to the readable checker.
For type B, most of the box is checked one m at a time for all d at once (`bRow`, `bRows_sound`
in `Cores.lean`; Brief 70).

The loops are `allBelow`, a plain `Nat.rec`, and `boxCheck`, which runs a check over a box of
pairs (a, t), t below a bound depending on a. `Box` and its merge lemmas let the generated files
cut the work into kernel checks of bounded size.
-/

namespace Xi5

/-! ## Loops -/

/-- `allBelow n p` is `p 0 && … && p (n - 1)`. -/
def allBelow (n : ℕ) (p : ℕ → Bool) : Bool := Nat.rec true (fun i r => p i && r) n

theorem allBelow_spec {n : ℕ} {p : ℕ → Bool} (h : allBelow n p = true) : ∀ i < n, p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have e : allBelow (n + 1) p = (p n && allBelow n p) := rfl
    rw [e, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact ih h.2 i hi
    · exact hi ▸ h.1

/-- A property of all pairs in a box `a0 ≤ a < a1`, `t0 ≤ t < t1`. -/
def Box (q : ℕ → ℕ → Prop) (a0 a1 t0 t1 : ℕ) : Prop :=
  ∀ a t, a0 ≤ a → a < a1 → t0 ≤ t → t < t1 → q a t

theorem Box.mergeT {q : ℕ → ℕ → Prop} {a0 a1 t0 t1 t2 : ℕ} (h1 : Box q a0 a1 t0 t1)
    (h2 : Box q a0 a1 t1 t2) : Box q a0 a1 t0 t2 := by
  intro a t ha0 ha1 ht0 ht2
  by_cases ht : t < t1
  · exact h1 a t ha0 ha1 ht0 ht
  · exact h2 a t ha0 ha1 (by omega) ht2

theorem Box.mergeA {q : ℕ → ℕ → Prop} {a0 a1 a2 t0 t1 : ℕ} (h1 : Box q a0 a1 t0 t1)
    (h2 : Box q a1 a2 t0 t1) : Box q a0 a2 t0 t1 := by
  intro a t ha0 ha2 ht0 ht1
  by_cases ha : a < a1
  · exact h1 a t ha0 ha ht0 ht1
  · exact h2 a t (by omega) ha2 ht0 ht1

/-- Run `q a t` for `a0 ≤ a < a1` and `t0 ≤ t < min t1 (lim a)`. -/
def boxCheck (lim : ℕ → ℕ) (q : ℕ → ℕ → Bool) (a0 a1 t0 t1 : ℕ) : Bool :=
  allBelow (a1 - a0) fun i => allBelow (min t1 (lim (a0 + i)) - t0) fun s => q (a0 + i) (t0 + s)

theorem boxCheck_sound {lim : ℕ → ℕ} {q : ℕ → ℕ → Bool} {a0 a1 t0 t1 : ℕ}
    (h : boxCheck lim q a0 a1 t0 t1 = true) :
    Box (fun a t => t < lim a → q a t = true) a0 a1 t0 t1 := by
  intro a t ha0 ha1 ht0 ht1 hl
  have h1 := allBelow_spec h (a - a0) (by omega)
  rw [Nat.add_sub_cancel' ha0] at h1
  have h2 := allBelow_spec h1 (t - t0) (by have := Nat.lt_min.mpr ⟨ht1, hl⟩; omega)
  rwa [Nat.add_sub_cancel' ht0] at h2

/-- `boxCheck_sound` for a faster checker: `lim'` and `q'` agree with `lim` and `q` everywhere
(they are typically the same functions written with the kernel's primitive `Nat` operations), and
the conclusion is stated for `lim` and `q`. -/
theorem boxCheck_sound_of {lim lim' : ℕ → ℕ} {q q' : ℕ → ℕ → Bool} {a0 a1 t0 t1 : ℕ}
    (hl : ∀ a, lim' a = lim a) (hq : ∀ a t, q' a t = q a t)
    (h : boxCheck lim' q' a0 a1 t0 t1 = true) :
    Box (fun a t => t < lim a → q a t = true) a0 a1 t0 t1 := by
  intro a t ha0 ha1 ht0 ht1 hl'
  rw [← hq]
  exact boxCheck_sound h a t ha0 ha1 ht0 ht1 (by rw [hl]; exact hl')

/-! ## A residue lemma -/

/-- If P ∣ y + z then y mod P is the residue of −z. -/
theorem mod_of_dvd_add {P y z : ℕ} (hP : 0 < P) (h : P ∣ y + z) : y % P = (P - z % P) % P := by
  have hs : y % P < P := Nat.mod_lt _ hP
  have hr : z % P < P := Nat.mod_lt _ hP
  have h0 : (y % P + z % P) % P = 0 := by rw [← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd h
  have hq := Nat.div_add_mod (y % P + z % P) P
  rw [h0, Nat.add_zero] at hq
  have hq2 : (y % P + z % P) / P < 2 := by
    by_contra hc
    have : P * 2 ≤ P * ((y % P + z % P) / P) := Nat.mul_le_mul_left _ (by omega)
    omega
  interval_cases hk : (y % P + z % P) / P
  · rw [Nat.mul_zero] at hq
    have hz : z % P = 0 := by omega
    rw [hz, Nat.sub_zero, Nat.mod_self]; omega
  · rw [Nat.mul_one] at hq
    rw [Nat.mod_eq_of_lt (by omega : P - z % P < P)]; omega

/-- From P ∣ x + τy and ττ' ≡ 1 (mod P): P ∣ y + τ'x. -/
theorem dvd_swap_inv {P x y τ τ' : ℕ} (hinv : τ * τ' % P = 1 % P) (h : P ∣ x + τ * y) :
    P ∣ y + τ' * x := by
  have h1 : 1 * y ≡ τ * τ' * y [MOD P] := Nat.ModEq.mul_right y (Nat.ModEq.symm hinv)
  have h2 : y + τ' * x ≡ τ' * (x + τ * y) [MOD P] := by
    have := Nat.ModEq.add_right (τ' * x) h1
    rw [Nat.one_mul] at this
    refine this.trans ?_
    rw [show τ * τ' * y + τ' * x = τ' * (x + τ * y) by ring]
  exact (h2.dvd_iff dvd_rfl).mpr (Dvd.dvd.mul_left h _)

end Xi5
