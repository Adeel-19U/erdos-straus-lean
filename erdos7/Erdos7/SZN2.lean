import Erdos7.SZDiv

/-!
# Brief 118 (2): `Z_{D(n₂)}(1)` and Brief 101's original counterexample to McNew–Setty's Lemma 4.10

`n₂ = 3⁵·7²·11·13·17·19·23·29·31·37·41·43`. By the closed form (`Z_divisorsGtOne`),
`Z_{D(n₂)}(1) = ∑_{Q ⊆ primes(n₂)} cT(1, |Q|) ∏_{q ∈ Q} s(q)`. The sum over the 4096 subsets is evaluated by a
list recursion (`gpQ`, include/exclude one prime at a time) in exact rational arithmetic by `decide +kernel`
(no `Finset.powerset`, no `native_decide`):

`Z_{D(n₂)}(1) = -5084520936787/2480911597008999` (`Z_Dn2`).

Then `not_MSLemma410_n2`: Brief 101's original `V = D(80) ∪ D(n₂)` refutes Lemma 4.10 for sets.
-/

namespace Erdos7

open Finset

noncomputable section

/-! ## Subset sums by list recursion -/

/-- `gpF c [x₁, …, x_r] = ∑_{Q ⊆ {1..r}} c(|Q|) ∏_{i ∈ Q} x_i`. -/
def gpF (c : ℕ → ℝ) : List ℝ → ℝ
  | [] => c 0
  | x :: xs => gpF c xs + x * gpF (fun k => c (k + 1)) xs

theorem sum_powerset_list (s : ℕ → ℝ) : ∀ (l : List ℕ), l.Nodup → ∀ c : ℕ → ℝ,
    ∑ Q ∈ l.toFinset.powerset, c Q.card * ∏ q ∈ Q, s q = gpF c (l.map s) := by
  intro l
  induction l with
  | nil => intro _ c; simp [gpF]
  | cons a l ih =>
    intro hnd c
    have ha : a ∉ l.toFinset := by simpa using (List.nodup_cons.mp hnd).1
    rw [List.toFinset_cons, sum_powerset_insert ha, List.map_cons, gpF, ← ih (List.nodup_cons.mp hnd).2,
      ← ih (List.nodup_cons.mp hnd).2, mul_sum]
    congr 1
    refine sum_congr rfl fun Q hQ => ?_
    have haQ : a ∉ Q := fun h => ha (mem_powerset.mp hQ h)
    rw [card_insert_of_notMem haQ, prod_insert haQ]
    ring

/-- The same recursion over `ℚ`, with the coefficients `c` given as a list. -/
def gpQ : List ℚ → List ℚ → ℚ
  | cs, [] => cs.headD 0
  | cs, x :: xs => gpQ cs xs + x * gpQ cs.tail xs

theorem gpF_cast : ∀ (xs cs : List ℚ) (c : ℕ → ℝ), (∀ k ≤ xs.length, c k = (cs.getD k 0 : ℝ)) →
    gpF c (xs.map (fun x : ℚ => (x : ℝ))) = (gpQ cs xs : ℝ) := by
  intro xs
  induction xs with
  | nil =>
    intro cs c h
    simp only [List.map_nil, gpF, gpQ]
    rw [h 0 (le_refl _)]
    cases cs <;> simp
  | cons x xs ih =>
    intro cs c h
    simp only [List.map_cons, gpF, gpQ]
    rw [ih cs c (fun k hk => h k (by simp; omega)),
      ih cs.tail _ (fun k hk => by rw [h (k + 1) (by simp; omega)]; cases cs <;> simp)]
    push_cast
    ring

/-! ## `n₂` -/

/-- `n₂ = 3⁵·7²·11·13·17·19·23·29·31·37·41·43`, written as nested `p^e * m` for the factorisation lemmas. -/
def n2 : ℕ := 3 ^ 5 * (7 ^ 2 * (11 ^ 1 * (13 ^ 1 * (17 ^ 1 * (19 ^ 1 * (23 ^ 1 * (29 ^ 1 * (31 ^ 1 *
  (37 ^ 1 * (41 ^ 1 * (43 ^ 1 * 1)))))))))))

theorem n2_eq : n2 = 741792567505690701 := by norm_num [n2]

/-- The primes of `n₂`. -/
def l2 : List ℕ := [3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

set_option simprocs false in
theorem pf_n2 : n2.primeFactors = l2.toFinset := by
  unfold n2 l2
  simp (disch := norm_num) only [pf_decomp, Nat.primeFactors_one, List.toFinset_cons, List.toFinset_nil]

set_option simprocs false in
theorem fact_n2 (q : ℕ) : n2.factorization q =
    (if q = 3 then 5 else 0) + ((if q = 7 then 2 else 0) + ((if q = 11 then 1 else 0) +
    ((if q = 13 then 1 else 0) + ((if q = 17 then 1 else 0) + ((if q = 19 then 1 else 0) +
    ((if q = 23 then 1 else 0) + ((if q = 29 then 1 else 0) + ((if q = 31 then 1 else 0) +
    ((if q = 37 then 1 else 0) + ((if q = 41 then 1 else 0) + ((if q = 43 then 1 else 0) + 0))))))))))) := by
  unfold n2
  simp (disch := norm_num) only [fact_decomp, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply]

/-- The weights `s_{n₂}(q)`, as rationals, in the order of `l2`. -/
def w2 : List ℚ := [121 / 243, 8 / 49, 1 / 11, 1 / 13, 1 / 17, 1 / 19, 1 / 23, 1 / 29, 1 / 31, 1 / 37, 1 / 41,
  1 / 43]

theorem map_sD_n2 : l2.map (sD n2) = w2.map (fun x : ℚ => (x : ℝ)) := by
  simp only [l2, w2, List.map_cons, List.map_nil, sD, fact_n2]
  norm_num [Finset.sum_range_succ]

/-- `cT(1, k)` for `k ≤ 12`, as a list. -/
def cs12 : List ℚ := (List.range 13).map fun k => (cTZ k : ℚ)

theorem cs12_spec : ∀ k < 13, cs12.getD k 0 = (cTZ k : ℚ) := by decide +kernel

/-- The exact value of the closed form for `n₂` at `t = 1` (kernel computation). -/
theorem gpQ_n2 : gpQ cs12 w2 = -5084520936787 / 2480911597008999 := by decide +kernel

/-- **`Z_{D(n₂)}(1) = -5084520936787/2480911597008999 < 0`** (Simpson–Zeilberger closed form + exact evaluation). -/
theorem Z_Dn2 : Z id (divisorsGtOne n2) 1 = -5084520936787 / 2480911597008999 := by
  have hn : 0 < n2 := by rw [n2_eq]; norm_num
  rw [Z_divisorsGtOne 1 hn, GP, pf_n2, sum_powerset_list _ l2 (by decide) (fun k => cT 1 k), map_sD_n2,
    gpF_cast w2 cs12 _ (fun k hk => by
      rw [cs12_spec k (by simp [w2] at hk; omega), cT_one_eq_cTZ]; push_cast; rfl), gpQ_n2]
  push_cast
  ring

/-- **Brief 101's original counterexample, certified:** `V = D(80) ∪ D(n₂)` refutes McNew–Setty's Lemma 4.10
for sets (`D(80)` covers `ℤ` with `a80`; `Z_V(1) = (-11/80) · Z_{D(n₂)}(1) > 0`). -/
theorem not_MSLemma410_n2 : ¬ MSLemma410 := by
  have hpos : ∀ n : ℕ, ∀ d ∈ divisorsGtOne n, 1 < d := fun n d hd =>
    Nat.lt_of_le_of_ne (Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hd)) (Ne.symm (Finset.ne_of_mem_erase hd))
  refine not_MSLemma410_of (divisorsGtOne 80) (divisorsGtOne n2) a80 (hpos 80) (hpos n2) ?_ cover80 ?_
  · intro x hx y hy
    have h80 : Nat.Coprime 80 n2 := by rw [n2_eq]; decide
    exact Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hx))
      (Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hy)) h80)
  · rw [Z_D80, Z_Dn2]; norm_num

end

end Erdos7
