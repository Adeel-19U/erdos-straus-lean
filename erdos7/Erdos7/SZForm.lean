import Erdos7.ZCert

/-!
# Brief 108: the product formula for `Z`, and McNew–Setty's Lemma 4.10 (for sets) refuted

`Z m W t = ∑_{I ⊆ W pairwise coprime} ∏_{i ∈ I} (-t / m i)` is defined in `Erdos7/Shearer.lean`.

* `Z_union_coprime`: **product formula.** If every modulus of `A` is coprime to every modulus of `B` (and
  `A`, `B` are disjoint), then `Z_{A ∪ B} = Z_A · Z_B`.
* `Z_clique`: if the moduli of `W` are pairwise *non*-coprime, `Z_W(t) = 1 - t ∑_{i ∈ W} 1 / m i`.
* `Z_clique_expand`: for a clique `U ⊆ W`, `Z_W = Z_{W∖U} - ∑_{u ∈ U} (t/u) Z_{(W∖U) ∩ cop(u)}`.
* `MSLemma410`: McNew–Setty, arXiv:2507.23041, Lemma 4.10, stated for arbitrary finite sets `V` of distinct
  moduli `> 1` and arbitrary classes: the proportion of `[0, lcm V)` covered is at most `1 - Z_V(1)`, i.e.
  `lcm V · Z_V(1) ≤ #{x < lcm V avoiding every class}`.
* `not_MSLemma410_of`: any covering set `A` together with a set `B` coprime to it with `Z_A(1) Z_B(1) > 0`
  refutes it (the covered proportion is `1`, the bound `1 - Z_A Z_B < 1`).
* `cover80`, `Z_D80`: `D(80) = {2,4,5,8,10,16,20,40,80}` covers `ℤ` with `0(2) 1(4) 3(5) 3(8) 1(10) 7(16) 15(20)
  7(40) 79(80)`, and `Z_{D(80)}(1) = -11/80`.
* `not_MSLemma410`: **Lemma 4.10 for sets is false** (Brief 101's counterexample, in the variant below).

The counterexample is Brief 101's (`notes/e7/l410.md`): `V = D(80) ∪ B` with `B` coprime to `10` and
`Z_B(1) < 0`. Brief 101 takes `B = D(n₂)`, `n₂ = 3⁵·7²·11·13·…·43`; that needs `Z_{D(n₂)}(1) < 0`, which needs the
Simpson–Zeilberger closed form (`Erdos7/SZClosed.lean`, if present). Here `B = B₃ = {3k : 1 ≤ k ≤ 339, (k, 10) = 1}`
(136 moduli), a clique, with `Z_{B₃}(1) = 1 - ∑ 1/b < 0` by an exact rational computation. No `native_decide`.
-/

namespace Erdos7

open Finset

noncomputable section

set_option linter.unusedSectionVars false

variable {ι : Type*} [DecidableEq ι] {m : ι → ℕ}

/-! ## The product formula -/

theorem copSet_union_of_coprime {v : ι} {A B : Finset ι} (hB : ∀ j ∈ B, Nat.Coprime (m j) (m v)) :
    copSet m v (A ∪ B) = copSet m v A ∪ B := by
  ext u
  simp only [copSet, mem_filter, mem_union]
  constructor
  · rintro ⟨h | h, hc⟩
    · exact Or.inl ⟨h, hc⟩
    · exact Or.inr h
  · rintro (⟨h, hc⟩ | h)
    · exact ⟨Or.inl h, hc⟩
    · exact ⟨Or.inr h, hB u h⟩

/-- **Product formula.** If `A` and `B` are disjoint and every modulus of `A` is coprime to every modulus of
`B`, then `Z_{A ∪ B}(t) = Z_A(t) · Z_B(t)` (Brief 108 (1)). -/
theorem Z_union_coprime (B : Finset ι) (t : ℝ) : ∀ A : Finset ι, Disjoint A B →
    (∀ i ∈ A, ∀ j ∈ B, Nat.Coprime (m i) (m j)) → Z m (A ∪ B) t = Z m A t * Z m B t := by
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
    intro hd hc
    rcases A.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp [Z_empty]
    have hvB : v ∉ B := Finset.disjoint_left.mp hd hv
    set A' := A.erase v
    have hA' : A' ⊂ A := Finset.erase_ssubset hv
    have hd' : Disjoint A' B := Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hd
    have hc' : ∀ i ∈ A', ∀ j ∈ B, Nat.Coprime (m i) (m j) :=
      fun i hi j hj => hc i (Finset.mem_of_mem_erase hi) j hj
    have hC : copSet m v A' ⊂ A := lt_of_le_of_lt (copSet_subset v A') hA'
    have hdC : Disjoint (copSet m v A') B := Finset.disjoint_of_subset_left (copSet_subset v A') hd'
    have hcC : ∀ i ∈ copSet m v A', ∀ j ∈ B, Nat.Coprime (m i) (m j) :=
      fun i hi j hj => hc' i (copSet_subset v A' hi) j hj
    have hvAB : v ∉ A' ∪ B := by
      simp only [mem_union, not_or]; exact ⟨Finset.notMem_erase v A, hvB⟩
    have hins : A ∪ B = insert v (A' ∪ B) := by
      rw [← Finset.insert_union, Finset.insert_erase hv]
    rw [hins, Z_insert hvAB, copSet_union_of_coprime (fun j hj => (hc v hv j hj).symm),
      ih A' hA' hd' hc', ih _ hC hdC hcC, Z_erase hv]
    ring

/-! ## Cliques -/

/-- `Z` of a set of pairwise non-coprime moduli: `Z_W(t) = 1 - t ∑ 1 / m i`. -/
theorem Z_clique (t : ℝ) (W : Finset ι) (hW : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → ¬ Nat.Coprime (m i) (m j)) :
    Z m W t = 1 - t * ∑ i ∈ W, (1 : ℝ) / m i := by
  induction W using Finset.induction_on with
  | empty => simp [Z_empty]
  | insert v W hvW ih =>
    have hW' : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → ¬ Nat.Coprime (m i) (m j) :=
      fun i hi j hj => hW i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    have hC : copSet m v W = ∅ := by
      rw [copSet, Finset.filter_eq_empty_iff]
      intro u hu
      exact hW u (mem_insert_of_mem hu) v (mem_insert_self _ _) (fun e => hvW (e ▸ hu))
    rw [Z_insert hvW, hC, Z_empty, ih hW', sum_insert hvW]
    ring

/-- **Clique expansion.** If `U ⊆ W` and the moduli of `U` are pairwise non-coprime, then a pairwise coprime
subset of `W` meets `U` at most once:
`Z_W(t) = Z_{W∖U}(t) - ∑_{u ∈ U} (t / m u) Z_{(W∖U) ∩ cop(u)}(t)`. -/
theorem Z_clique_expand (t : ℝ) (U : Finset ι)
    (hU : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ¬ Nat.Coprime (m i) (m j)) :
    ∀ W : Finset ι, U ⊆ W →
      Z m W t = Z m (W \ U) t - ∑ u ∈ U, t / m u * Z m (copSet m u (W \ U)) t := by
  induction U using Finset.induction_on with
  | empty => intro W _; simp
  | insert v U hvU ih =>
    intro W hUW
    have hU' : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ¬ Nat.Coprime (m i) (m j) :=
      fun i hi j hj => hU i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    have hvW : v ∈ W := hUW (mem_insert_self _ _)
    have hUW' : U ⊆ W.erase v := fun u hu =>
      Finset.mem_erase.mpr ⟨fun e => hvU (e ▸ hu), hUW (mem_insert_of_mem hu)⟩
    have hdiff : W.erase v \ U = W \ insert v U := by
      ext x; simp only [mem_sdiff, Finset.mem_erase, mem_insert]; tauto
    have hcop : copSet m v (W.erase v) = copSet m v (W \ insert v U) := by
      ext x
      simp only [copSet, mem_filter, Finset.mem_erase, mem_sdiff, mem_insert, not_or]
      constructor
      · rintro ⟨⟨hxv, hxW⟩, hc⟩
        refine ⟨⟨hxW, hxv, fun hxU => ?_⟩, hc⟩
        exact hU x (mem_insert_of_mem hxU) v (mem_insert_self _ _) hxv hc
      · rintro ⟨⟨hxW, hxv, -⟩, hc⟩
        exact ⟨⟨hxv, hxW⟩, hc⟩
    rw [Z_erase hvW, ih hU' _ hUW', hdiff, hcop, sum_insert hvU]
    ring

/-! ## McNew–Setty's Lemma 4.10, for sets -/

/-- **McNew–Setty, Lemma 4.10 (arXiv:2507.23041), stated for sets.** For every finite set `V` of distinct moduli
`> 1` and every choice of classes `a d (mod d)`, the proportion of integers covered is at most `1 - Z_V(1)`;
equivalently, at least `lcm V · Z_V(1)` of `0, …, lcm V - 1` avoid every class. (Shearer's bound,
`card_avoid_ge`, gives this when `Z_W(1) > 0` for all `W ⊆ V`; Brief 101 showed it fails in general.) -/
def MSLemma410 : Prop :=
  ∀ (V : Finset ℕ), (∀ d ∈ V, 1 < d) → ∀ (a : ℕ → ℤ),
    ((V.lcm id : ℕ) : ℝ) * Z id V 1 ≤ cntAvoid id a (V.lcm id) V

theorem disjoint_of_coprime {A B : Finset ℕ} (hA : ∀ d ∈ A, 1 < d)
    (hcop : ∀ x ∈ A, ∀ y ∈ B, Nat.Coprime x y) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  have := hcop x hxA x hxB
  rw [Nat.coprime_self] at this
  exact (hA x hxA).ne' this

/-- **The refutation scheme.** If the classes on `A` cover every integer, every element of `A` is coprime to every
element of `B`, and `Z_A(1) · Z_B(1) > 0`, then Lemma 4.10 fails for `V = A ∪ B` (covered proportion `1`, bound
`1 - Z_A(1) Z_B(1) < 1`). -/
theorem not_MSLemma410_of (A B : Finset ℕ) (a : ℕ → ℤ) (hA : ∀ d ∈ A, 1 < d) (hB : ∀ d ∈ B, 1 < d)
    (hcop : ∀ x ∈ A, ∀ y ∈ B, Nat.Coprime x y) (hcov : ∀ x : ℕ, ∃ d ∈ A, InClass d (a d) x)
    (hZ : 0 < Z id A 1 * Z id B 1) : ¬ MSLemma410 := by
  intro h
  set V := A ∪ B
  have hV : ∀ d ∈ V, 1 < d := by
    intro d hd; rcases mem_union.mp hd with h | h
    · exact hA d h
    · exact hB d h
  have hle := h V hV a
  have hZV : Z id V 1 = Z id A 1 * Z id B 1 :=
    Z_union_coprime (m := id) B 1 A (disjoint_of_coprime hA hcop) hcop
  have hL : 0 < V.lcm id := lcm_pos (m := id) fun u hu => Nat.lt_trans Nat.zero_lt_one (hV u hu)
  have h0 : cntAvoid id a (V.lcm id) V = 0 := by
    unfold cntAvoid
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    obtain ⟨d, hd, hdx⟩ := hcov x
    exact hx d (mem_union_left _ hd) hdx
  rw [h0, hZV] at hle
  have : (0 : ℝ) < ((V.lcm id : ℕ) : ℝ) * (Z id A 1 * Z id B 1) := mul_pos (by exact_mod_cast hL) hZ
  push_cast at hle
  linarith

/-! ## The covering `D(80)` -/

/-- The classes `0(2) 1(4) 3(5) 3(8) 1(10) 7(16) 15(20) 7(40) 79(80)`. -/
def a80 (d : ℕ) : ℤ :=
  if d = 2 then 0 else if d = 4 then 1 else if d = 5 then 3 else if d = 8 then 3 else if d = 10 then 1 else
  if d = 16 then 7 else if d = 20 then 15 else if d = 40 then 7 else if d = 80 then 79 else 0

theorem divisorsGtOne_80 : divisorsGtOne 80 = ([2, 4, 5, 8, 10, 16, 20, 40, 80] : List ℕ).toFinset := by
  decide

/-- **`D(80)` covers `ℤ`** with the classes `a80` (checked on one period, `0, …, 79`). -/
theorem cover80 : ∀ x : ℕ, ∃ d ∈ divisorsGtOne 80, InClass d (a80 d) x := by
  have key : ∀ y < 80, ∃ d ∈ ([2, 4, 5, 8, 10, 16, 20, 40, 80] : List ℕ), InClass d (a80 d) y := by
    unfold InClass Int.ModEq a80; decide
  intro x
  obtain ⟨d, hd, hy⟩ := key (x % 80) (Nat.mod_lt _ (by norm_num))
  have hd80 : d ∣ 80 := by fin_cases hd <;> norm_num
  refine ⟨d, by rw [divisorsGtOne_80]; exact List.mem_toFinset.mpr hd, ?_⟩
  exact ((inClass_periodic (a80 d) hd80).mod x).mpr hy

/-- `Z_{D(80)}(t) = 1 - 106 (t/80) + 1200 (t/80)²`; at `t = 1`, `-11/80`. -/
theorem Z_D80 : Z id (divisorsGtOne 80) 1 = -11 / 80 := by
  rw [divisorsGtOne_80, zpF_spec 80 (by norm_num) 9 _ (by decide) (by decide) (by decide) 1]
  have : zpF 80 9 [2, 4, 5, 8, 10, 16, 20, 40, 80] = [1, -106, 1200] := by decide
  rw [this]
  simp only [evalL_cons, evalL_nil]
  norm_num

/-! ## The clique `B₃` -/

/-- `B₃ = {3k : 1 ≤ k ≤ 339, gcd(k, 10) = 1}` (136 moduli, all divisible by `3`, all coprime to `10`). -/
@[irreducible] def B3 : Finset ℕ := (((List.range 340).filter fun k => 0 < k && Nat.gcd k 10 == 1).map (3 * ·)).toFinset

theorem mem_B3 {b : ℕ} (hb : b ∈ B3) : ∃ k, 0 < k ∧ Nat.Coprime k 10 ∧ b = 3 * k := by
  unfold B3 at hb
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hb
  obtain ⟨k, ⟨-, hk0, hk⟩, rfl⟩ := hb
  exact ⟨k, hk0, hk, rfl⟩

/-- The reciprocal sum of `B₃` exceeds `1` (exact rational arithmetic). -/
theorem B3_recip_sum : (1 : ℚ) < ∑ b ∈ B3, (1 : ℚ) / b := by decide +kernel

theorem Z_B3_neg : Z id B3 1 < 0 := by
  rw [Z_clique (m := id) 1 B3]
  · have h := B3_recip_sum
    have : (1 : ℝ) < ∑ b ∈ B3, (1 : ℝ) / (id b : ℕ) := by
      have e : (∑ b ∈ B3, (1 : ℝ) / (id b : ℕ)) = ((∑ b ∈ B3, (1 : ℚ) / b : ℚ) : ℝ) := by
        push_cast; rfl
      rw [e]; exact_mod_cast h
    linarith
  · intro i hi j hj _ hc
    obtain ⟨k, -, -, rfl⟩ := mem_B3 hi
    obtain ⟨l, -, -, rfl⟩ := mem_B3 hj
    have h3 : 3 ∣ Nat.gcd (3 * k) (3 * l) := Nat.dvd_gcd ⟨k, rfl⟩ ⟨l, rfl⟩
    rw [show (3 * k).gcd (3 * l) = 1 from Nat.Coprime.gcd_eq_one hc] at h3
    norm_num at h3

/-- Every element of `D(80)` is coprime to every element of `B₃`. -/
theorem coprime_D80_B3 : ∀ x ∈ divisorsGtOne 80, ∀ y ∈ B3, Nat.Coprime x y := by
  intro x hx y hy
  obtain ⟨k, -, hk, rfl⟩ := mem_B3 hy
  have hx80 : Nat.Coprime x (3 * k) := by
    rw [divisorsGtOne_80] at hx
    have h3 : ∀ x ∈ ([2, 4, 5, 8, 10, 16, 20, 40, 80] : List ℕ), Nat.Coprime x 3 := by decide
    have hxk : Nat.Coprime x k := by
      have h10 : ∀ x ∈ ([2, 4, 5, 8, 10, 16, 20, 40, 80] : List ℕ), x ∣ 10 ^ 4 := by decide
      exact Nat.Coprime.coprime_dvd_left (h10 x (List.mem_toFinset.mp hx)) (Nat.Coprime.pow_left 4 hk.symm)
    exact Nat.Coprime.mul_right (h3 x (List.mem_toFinset.mp hx)) hxk
  exact hx80

/-- **McNew–Setty's Lemma 4.10 is false for sets** (Brief 101's counterexample, with the clique `B₃` in place of
`D(n₂)`): `V = D(80) ∪ B₃` is covered by the classes `a80` on `D(80)`, yet
`Z_V(1) = Z_{D(80)}(1) · Z_{B₃}(1) = (-11/80) · Z_{B₃}(1) > 0`. -/
theorem not_MSLemma410 : ¬ MSLemma410 := by
  refine not_MSLemma410_of (divisorsGtOne 80) B3 a80 ?_ ?_ coprime_D80_B3 cover80 ?_
  · intro d hd; exact Nat.lt_of_le_of_ne (Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hd))
      (Ne.symm (Finset.ne_of_mem_erase hd))
  · intro d hd; obtain ⟨k, hk0, -, rfl⟩ := mem_B3 hd; omega
  · rw [Z_D80]; have := Z_B3_neg; nlinarith

end

end Erdos7
