import Erdos7.SZForm

/-!
# Brief 108 (2), partial: the prime-set side of the Simpson–Zeilberger closed form

Simpson–Zeilberger (Acta Arith. 59 (1991), Thm 3): for `n = ∏ p^{a_p}` and `s_p = ∑_{1 ≤ e ≤ a_p} p^{-e}`,
`Z_{D(n)}(t) = ∑_{Q ⊆ primes(n)} T_{|Q|}(-t) ∏_{p ∈ Q} s_p`, where `T_k(x) = ∑_j S(k, j) x^j` is the Touchard
(Bell) polynomial. At `t = 1`, `T_k(-1) = B̃(k) = ∑_j (-1)^j S(k, j)` (complementary Bell numbers).
(The brief's form `∑_k B̃(k) t^k e_k(s)` agrees with this at `t = 1` only; e.g. for `n = 945`, `t = 1/2` it gives
`4457/7560` against the true `4091/7560`, computed.)

Here, over an arbitrary finite index set `P` (the primes) with weights `s`:
* `cT t k = T_k(-t)`, defined by the Touchard recurrence `T_{k+1}(x) = x ∑_j C(k, j) T_j(x)`;
* `GP P s t = ∑_{Q ⊆ P} cT t |Q| ∏_{q ∈ Q} s q` (the closed form);
* `GP_insert`: **the recursion the closed form satisfies** when a prime `p` is added:
  `GP (P ∪ {p}) = GP P - t s_p ∑_{Q ⊆ P} cT t |Q| ∏_{Q} s ∏_{P ∖ Q} (1 + s)`.
* `cT1_eq_stirling`: `cT 1 k = ∑_j (-1)^j S(k, j)` for `k ≤ 12` (by `decide`), enough for `n₂` (12 primes).

What is **not** done (see the Brief 108 report): the divisor side, that `Z_{D(n)}` obeys the same recursion
(clique expansion on the multiples of `p`, `Z_clique_expand`, plus `∑_{d ∣ m, (d, r) = 1} 1/d = ∏ (1 + s_q)`),
hence the closed form itself and `Z_{D(n₂)}(1) = -5084520936787/2480911597008999`.
-/

namespace Erdos7

open Finset

noncomputable section

set_option linter.unusedSectionVars false

/-- `cT t k = T_k(-t)`, the Touchard polynomial at `-t`, by `T_{k+1}(x) = x ∑_{j ≤ k} C(k, j) T_j(x)`. -/
def cT (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => -t * ∑ j : Fin (k + 1), (k.choose j : ℝ) * cT t j
decreasing_by exact j.isLt

theorem cT_zero (t : ℝ) : cT t 0 = 1 := by rw [cT]

theorem cT_succ (t : ℝ) (k : ℕ) :
    cT t (k + 1) = -t * ∑ j ∈ range (k + 1), (k.choose j : ℝ) * cT t j := by
  rw [cT, Fin.sum_univ_eq_sum_range (fun j => (k.choose j : ℝ) * cT t j)]

variable {α : Type*} [DecidableEq α]

/-- The closed form over a set `P` of primes with weights `s`: `∑_{Q ⊆ P} T_{|Q|}(-t) ∏_{q ∈ Q} s q`. -/
def GP (P : Finset α) (s : α → ℝ) (t : ℝ) : ℝ := ∑ Q ∈ P.powerset, cT t Q.card * ∏ q ∈ Q, s q

/-- Exchange of summation:
`∑_{Q ⊆ P} h(|Q|) ∏_Q s ∏_{P∖Q} (1 + s) = ∑_{S ⊆ P} ∏_S s ∑_{Q ⊆ S} h(|Q|)`. -/
theorem sum_powerset_prod_one_add (s : α → ℝ) (P : Finset α) : ∀ h : ℕ → ℝ,
    ∑ Q ∈ P.powerset, h Q.card * (∏ q ∈ Q, s q) * ∏ q ∈ P \ Q, (1 + s q) =
      ∑ S ∈ P.powerset, (∏ q ∈ S, s q) * ∑ Q ∈ S.powerset, h Q.card := by
  induction P using Finset.induction_on with
  | empty => intro h; simp
  | insert a P haP ih =>
    intro h
    have hL : ∀ Q ∈ P.powerset, h Q.card * (∏ q ∈ Q, s q) * ∏ q ∈ insert a P \ Q, (1 + s q) =
        (1 + s a) * (h Q.card * (∏ q ∈ Q, s q) * ∏ q ∈ P \ Q, (1 + s q)) := by
      intro Q hQ
      have haQ : a ∉ Q := fun h' => haP (mem_powerset.mp hQ h')
      rw [Finset.insert_sdiff_of_notMem _ haQ, prod_insert (fun h' => haP (mem_sdiff.mp h').1)]
      ring
    have hL' : ∀ Q ∈ P.powerset,
        h (insert a Q).card * (∏ q ∈ insert a Q, s q) * ∏ q ∈ insert a P \ insert a Q, (1 + s q) =
        s a * ((h ∘ Nat.succ) Q.card * (∏ q ∈ Q, s q) * ∏ q ∈ P \ Q, (1 + s q)) := by
      intro Q hQ
      have haQ : a ∉ Q := fun h' => haP (mem_powerset.mp hQ h')
      rw [card_insert_of_notMem haQ, prod_insert haQ, Finset.insert_sdiff_insert,
        Finset.sdiff_insert_of_notMem haP]
      simp only [Function.comp_apply]
      ring
    have hR : ∀ S ∈ P.powerset, (∏ q ∈ insert a S, s q) * ∑ Q ∈ (insert a S).powerset, h Q.card =
        s a * ((∏ q ∈ S, s q) * ∑ Q ∈ S.powerset, h Q.card) +
          s a * ((∏ q ∈ S, s q) * ∑ Q ∈ S.powerset, (h ∘ Nat.succ) Q.card) := by
      intro S hS
      have haS : a ∉ S := fun h' => haP (mem_powerset.mp hS h')
      rw [prod_insert haS, sum_powerset_insert haS]
      have : ∀ Q ∈ S.powerset, h (insert a Q).card = (h ∘ Nat.succ) Q.card := by
        intro Q hQ
        rw [card_insert_of_notMem (fun h' => haS (mem_powerset.mp hQ h'))]
        rfl
      rw [sum_congr rfl this]
      ring
    rw [sum_powerset_insert haP, sum_powerset_insert haP, sum_congr rfl hL, sum_congr rfl hL',
      sum_congr rfl hR, ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, ih h, ih (h ∘ Nat.succ)]
    ring

/-- `∑_{Q ⊆ S} cT t |Q| = ∑_j C(|S|, j) cT t j`, so `cT t (|S| + 1) = -t ∑_{Q ⊆ S} cT t |Q|`. -/
theorem cT_succ_card (t : ℝ) (S : Finset α) : cT t (S.card + 1) = -t * ∑ Q ∈ S.powerset, cT t Q.card := by
  rw [cT_succ, Finset.sum_powerset_apply_card]
  simp only [nsmul_eq_mul]

/-- **The recursion of the closed form** (adding a prime `p ∉ P`):
`GP (P ∪ {p}) = GP P - t s_p ∑_{Q ⊆ P} cT t |Q| ∏_Q s ∏_{P∖Q} (1 + s)`. This is the identity that
`Z_{D(p^a m)} = Z_{D(m)} - t ∑_{u ∈ D(p^a m), p ∣ u} (1/u) Z_{D(m) ∩ cop(u)}` (clique expansion,
`Z_clique_expand`) becomes after grouping the divisors of `m` by their prime support. -/
theorem GP_insert (s : α → ℝ) (t : ℝ) {p : α} {P : Finset α} (hp : p ∉ P) :
    GP (insert p P) s t =
      GP P s t - t * s p * ∑ Q ∈ P.powerset, cT t Q.card * (∏ q ∈ Q, s q) * ∏ q ∈ P \ Q, (1 + s q) := by
  unfold GP
  rw [sum_powerset_insert hp, sum_powerset_prod_one_add s P (cT t)]
  have : ∀ Q ∈ P.powerset, cT t (insert p Q).card * ∏ q ∈ insert p Q, s q =
      -t * s p * ((∏ q ∈ Q, s q) * ∑ R ∈ Q.powerset, cT t R.card) := by
    intro Q hQ
    have hpQ : p ∉ Q := fun h' => hp (mem_powerset.mp hQ h')
    rw [card_insert_of_notMem hpQ, prod_insert hpQ, cT_succ_card]
    ring
  rw [sum_congr rfl this, ← mul_sum]
  ring

/-! ## `cT 1 k` and the complementary Bell numbers -/

/-- `cT` at `t = 1`, over `ℤ`. -/
def cTZ : ℕ → ℤ
  | 0 => 1
  | k + 1 => -∑ j : Fin (k + 1), (k.choose j : ℤ) * cTZ j
decreasing_by exact j.isLt

theorem cT_one_eq_cTZ (k : ℕ) : cT 1 k = cTZ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => rw [cT_zero, cTZ]; simp
    | succ k =>
      rw [cT, cTZ]
      push_cast
      simp only [neg_mul, one_mul, neg_inj]
      exact sum_congr rfl fun j _ => by rw [ih j (by omega)]

/-- The complementary Bell numbers `B̃(k) = ∑_j (-1)^j S(k, j)`. -/
def compBell (k : ℕ) : ℤ := ∑ j ∈ range (k + 1), (-1) ^ j * (Nat.stirlingSecond k j : ℤ)

/-- `cT 1 k = B̃(k)` for `k ≤ 12` (kernel computation; `n₂` has 12 prime factors). -/
theorem cTZ_eq_compBell : ∀ k < 13, cTZ k = compBell k := by decide +kernel

end

end Erdos7
