import Mathlib

/-!
# Core lemmas of Berger–Felzenbaum–Fraenkel 1987, condition II (Brief 107)

Source: M. A. Berger, A. Felzenbaum, A. S. Fraenkel, *Necessary condition for the existence of an incongruent
covering system with odd moduli II*, Acta Arith. 48 (1987) 73–79 ("BFF II"). The proof is written out, checked and
completed (gap G1) in `notes/e7/bff.md` on the branch `research-notes` (Brief 105); section and equation numbers
below refer to that note and to BFF II §2. **Erdős Problem 7 is open; nothing in this file proves anything about it.**
This file contains the parts of BFF II that do not depend on BFF I's per-`n` machinery; the assembly into condition II
comes later.

* **Forest lemma** (BFF II, Lemma; note §6): `forest_union_card`. For sets `S_v` on the vertices of a forest,
  `|⋃ S_v| ≤ Σ |S_v| − Σ_{uv ∈ E} |S_u ∩ S_v|`, stated with `+` in `ℕ`. A forest is given by a *parent function*
  (`par v = some u` with `u < v`, edge `u v`; `none` for a root). Every finite forest has such a description (root
  each component and number vertices in breadth-first order), and every parent function describes a forest.
  `fig1_union_card` is the instance for BFF II's Figure 1 (the 9-edge tree on the 10 pairs from `{1,…,5}`),
  with the edge list checked against the figure (`fig1_edges`, `fig1_disjoint`, `fig1E_spec`).
* **Product sets and (★)** (note §3–§6, eqs. II.2.9–2.19): for a product set `𝒮 = ∏ T_i` and a set `R(I)` of
  points whose `I`-pattern lies in a set `C` (a union of blocks with index set `I`):
  `card_filter_restr` (`|R(I) ∩ 𝒮| = c_I · ∏_{i ∉ I} |T_i|`), `card_image_restr` (the number of blocks of a product
  set is `∏_{i ∈ I} |T_i|`), `card_filter_restr_eq` (`|R(I) ∩ 𝒮| = |𝒮| · u_I`), `uI_le` (**(★)**:
  `u_I ≤ α(I) / ∏_{i ∈ I} y_i`), and `card_filter_restr_pair` (`|R(I₁) ∩ R(I₂) ∩ 𝒮| = |𝒮| u_{I₁} u_{I₂}` for disjoint
  `I₁, I₂`, used in (†)).
* **Block counts α(I)** (eq. II.2.9, note §3): `sum_Icc_pow` (`Σ_{k=a}^{s} p^{s−k} = (p^{s+1−a} − 1)/(p − 1)`),
  `alpha_prod` (the sum over all moduli `∏_{i∈I} p_i^{k_i}`, `a_i ≤ k_i ≤ s_i`, of their block counts
  `∏ p_i^{s_i−k_i}` is `∏_{i∈I} (p_i^{s_i+1−a_i} − 1)/(p_i − 1)`), and the slab and ratio identities
  `y_one_eq`, `y_eq`, `wbar_eq`, `zbar_eq`, `zbar_one_eq` (eqs. II.2.13–2.17).
* **G1** (note §7): `multilinear_le`. `F(u) = Σ_v u_v − Σ_{ab ∈ E} u_a u_b` satisfies `F(u) ≤ F(ū)` on the box
  `0 ≤ u ≤ ū` whenever every vertex has neighbour sum `Σ_{b ∼ v} ū_b ≤ 1` (the condition missing from BFF II's
  "Assumption"). `fig1_neighbour_le_one` checks that condition for Figure 1 from `z₁ ≤ 1/3` and `z_i ≤ 1/2`
  (`i = 2..5`), and `zbar_one_le_third`, `zbar_le_half` give these for `p₁ ≥ 3` and `p₂, …, p₅ ≥ 5`, i.e.
  `3 ∉ {p₂, …, p₅}` (note §7); `fig1_F_le` puts them together.

All proofs are ours; the mathematics is BFF's (with G1 filled as in the note).
-/

namespace Erdos7

open Finset

set_option linter.unusedSectionVars false

/-! ## 1. The forest lemma (BFF II, Lemma; note §6) -/

section Forest

variable {α : Type*} [DecidableEq α]

/-- The size of the intersection of `S v` with the set of its parent (`0` for a root). -/
def parentInter (S : ℕ → Finset α) (par : ℕ → Option ℕ) (v : ℕ) : ℕ :=
  match par v with
  | none => 0
  | some u => (S u ∩ S v).card

/-- **Forest lemma** (BFF II, Lemma; `notes/e7/bff.md` §6). For sets `S 0, …, S (k-1)` on the vertices of a forest
given by a parent function (`par v = some u` with `u < v`),
`|⋃ S_v| + Σ_{edges uv} |S_u ∩ S_v| ≤ Σ |S_v|`, i.e. `|⋃ S_v| ≤ Σ|S_v| − Σ_E |S_u ∩ S_v|`. Credit: BFF 1987. -/
theorem forest_union_card (S : ℕ → Finset α) (par : ℕ → Option ℕ)
    (hpar : ∀ v u, par v = some u → u < v) (k : ℕ) :
    ((range k).biUnion S).card + ∑ v ∈ range k, parentInter S par v ≤ ∑ v ∈ range k, (S v).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [range_add_one, biUnion_insert, sum_insert notMem_range_self, sum_insert notMem_range_self]
    have h1 := card_union_add_card_inter (S k) ((range k).biUnion S)
    have h2 : parentInter S par k ≤ (S k ∩ (range k).biUnion S).card := by
      unfold parentInter
      cases h : par k with
      | none => exact Nat.zero_le _
      | some u =>
        apply card_le_card
        intro x hx
        rw [mem_inter] at hx ⊢
        exact ⟨hx.2, mem_biUnion.2 ⟨u, mem_range.2 (hpar k u h), hx.1⟩⟩
    omega

/-- The vertices of BFF II's Figure 1 (pairs from `{1,…,5}`), in a breadth-first order of the tree. -/
def fig1Vert : List (Finset ℕ) :=
  [{1, 2}, {4, 5}, {3, 4}, {3, 5}, {1, 3}, {2, 4}, {2, 5}, {1, 5}, {2, 3}, {1, 4}]

/-- The parent function of Figure 1 in the order `fig1Vert`. -/
def fig1Par : ℕ → Option ℕ
  | 1 => some 0 | 2 => some 0 | 3 => some 0 | 4 => some 1 | 5 => some 4 | 6 => some 4
  | 7 => some 5 | 8 => some 7 | 9 => some 8 | _ => none

theorem fig1Par_lt : ∀ v u, fig1Par v = some u → u < v := by
  intro v u h
  match v, h with
  | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h | 8, h | 9, h =>
    simp only [fig1Par, Option.some.injEq] at h; omega

/-- The edges of the tree `(fig1Par, fig1Vert)`, as pairs of pairs. -/
def fig1EdgeList : List (Finset ℕ × Finset ℕ) :=
  (List.range 10).filterMap fun v => (fig1Par v).map fun u => (fig1Vert.getD u ∅, fig1Vert.getD v ∅)

/-- The edges are exactly those of BFF II's Figure 1 (read from the page image, note §8):
`{1,2}–{4,5}, {1,2}–{3,4}, {1,2}–{3,5}, {1,3}–{4,5}, {1,3}–{2,4}, {1,3}–{2,5}, {1,4}–{2,3}, {1,5}–{2,4},
{1,5}–{2,3}` (each unordered edge listed once, in some orientation). -/
theorem fig1_edges :
    fig1EdgeList = [({1, 2}, {4, 5}), ({1, 2}, {3, 4}), ({1, 2}, {3, 5}), ({4, 5}, {1, 3}), ({1, 3}, {2, 4}),
      ({1, 3}, {2, 5}), ({2, 4}, {1, 5}), ({1, 5}, {2, 3}), ({2, 3}, {1, 4})] := by decide

/-- Every edge of Figure 1 joins disjoint pairs, and every vertex is a 2-subset of `{1,…,5}`. -/
theorem fig1_disjoint : (∀ e ∈ fig1EdgeList, Disjoint e.1 e.2) ∧
    (∀ I ∈ fig1Vert, I.card = 2 ∧ I ⊆ {1, 2, 3, 4, 5}) ∧ fig1Vert.Nodup := by decide

/-- The forest lemma on Figure 1. -/
theorem fig1_union_card (S : ℕ → Finset α) :
    ((range 10).biUnion S).card + ∑ v ∈ range 10, parentInter S fig1Par v ≤ ∑ v ∈ range 10, (S v).card :=
  forest_union_card S fig1Par fig1Par_lt 10

end Forest

/-! ## 2. Product sets, blocks and (★) (note §3–§6, eqs. II.2.9–2.19)

Points are functions `x : ι → β` (`ι` the primes of `N`, `β ⊇ ℤ/p_i^{s_i}`; by CRT, note §1). A product set is
`Fintype.piFinset T`. The `I`-pattern of `x` is `restr d I x` (coordinates outside `I` replaced by a dummy `d`); a
union of blocks with index set `I` is `{x : restr d I x ∈ C}`. -/

section Product

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

/-- The `I`-pattern of a point: its coordinates in `I`, and the dummy `d` elsewhere. -/
def restr (d : β) (I : Finset ι) (x : ι → β) : ι → β := fun i => if i ∈ I then x i else d

/-- The block set of a product set: its `I`-patterns form the product of `T_i` (`i ∈ I`) and `{d}`. -/
theorem image_restr (d : β) (I : Finset ι) (T : ι → Finset β) (hT : ∀ i, (T i).Nonempty) :
    (Fintype.piFinset T).image (restr d I) = Fintype.piFinset fun i => if i ∈ I then T i else {d} := by
  classical
  ext z
  simp only [mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    by_cases hi : i ∈ I <;> simp [restr, hi, hx i]
  · intro hz
    refine ⟨fun i => if i ∈ I then z i else (hT i).choose, fun i => ?_, funext fun i => ?_⟩
    · by_cases hi : i ∈ I
      · simpa [hi] using hz i
      · simpa [hi] using (hT i).choose_spec
    · by_cases hi : i ∈ I
      · simp [restr, hi]
      · have := hz i; simp only [hi, ite_false, mem_singleton] at this; simp [restr, hi, this]

/-- **Number of blocks** (note §3). A product set with projections `T_i` splits into `∏_{i∈I} |T_i|` blocks with
index set `I`. (A class `a (mod ∏_{i∈I} p_i^{k_i})` has `|T_i| = p_i^{s_i − k_i}` for `i ∈ I`.) -/
theorem card_image_restr (d : β) (I : Finset ι) (T : ι → Finset β) (hT : ∀ i, (T i).Nonempty) :
    ((Fintype.piFinset T).image (restr d I)).card = ∏ i ∈ I, (T i).card := by
  rw [image_restr d I T hT, Fintype.card_piFinset]
  rw [← prod_mul_prod_compl I]
  have h2 : ∏ i ∈ Iᶜ, ((if i ∈ I then T i else {d}) : Finset β).card = 1 := by
    apply prod_eq_one; intro i hi; rw [mem_compl] at hi; simp [hi]
  rw [h2, mul_one]
  apply prod_congr rfl; intro i hi; simp [hi]

/-- The fibre of `restr d I` over a pattern of a product set is a product set. -/
theorem filter_restr_eq (d : β) (I : Finset ι) (T : ι → Finset β) {c : ι → β}
    (hc : c ∈ (Fintype.piFinset T).image (restr d I)) :
    (Fintype.piFinset T).filter (fun x => restr d I x = c) =
      Fintype.piFinset fun i => if i ∈ I then {c i} else T i := by
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hc
  rw [Fintype.mem_piFinset] at hy
  ext x
  simp only [mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨hx, he⟩ i
    by_cases hi : i ∈ I
    · have := congrFun he i; simp only [restr, hi, ite_true] at this; simp [hi, this, restr]
    · simpa [hi] using hx i
  · intro hx
    refine ⟨fun i => ?_, funext fun i => ?_⟩
    · by_cases hi : i ∈ I
      · have := hx i; simp only [hi, ite_true, mem_singleton] at this
        rw [this]; simpa [restr, hi] using hy i
      · simpa [hi] using hx i
    · by_cases hi : i ∈ I
      · have := hx i; simp only [hi, ite_true, mem_singleton] at this; simp [restr, hi, this]
      · simp [restr, hi]

theorem card_fibre (d : β) (I : Finset ι) (T : ι → Finset β) {c : ι → β}
    (hc : c ∈ (Fintype.piFinset T).image (restr d I)) :
    ((Fintype.piFinset T).filter (fun x => restr d I x = c)).card = ∏ i ∈ Iᶜ, (T i).card := by
  rw [filter_restr_eq d I T hc, Fintype.card_piFinset, ← prod_mul_prod_compl I]
  have h1 : ∏ i ∈ I, ((if i ∈ I then {c i} else T i) : Finset β).card = 1 := by
    apply prod_eq_one; intro i hi; simp [hi]
  rw [h1, one_mul]
  apply prod_congr rfl; intro i hi; rw [mem_compl] at hi; simp [hi]

/-- **`|R(I) ∩ 𝒮| = c_I · ∏_{i ∉ I} |T_i|`** (note §5, eq. II.2.15), where `c_I` counts the patterns in `C` that lie
in `𝒮`. -/
theorem card_filter_restr (d : β) (I : Finset ι) (T : ι → Finset β) (C : Finset (ι → β)) :
    ((Fintype.piFinset T).filter (fun x => restr d I x ∈ C)).card =
      (C ∩ (Fintype.piFinset T).image (restr d I)).card * ∏ i ∈ Iᶜ, (T i).card := by
  rw [card_eq_sum_card_fiberwise (f := restr d I) (t := C ∩ (Fintype.piFinset T).image (restr d I))]
  · rw [card_eq_sum_ones (C ∩ _), sum_mul, one_mul]
    apply sum_congr rfl
    intro c hc
    rw [mem_inter] at hc
    rw [filter_filter, ← card_fibre d I T hc.2]
    congr 1
    apply filter_congr
    intro x _
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hc.1, h⟩
  · intro x hx
    simp only [mem_coe, mem_filter] at hx ⊢
    exact mem_inter.2 ⟨hx.2, mem_image_of_mem _ hx.1⟩

/-- `u_I`: the proportion of `I`-patterns of `𝒮` that lie in `C` (note §5). -/
noncomputable def uI (d : β) (I : Finset ι) (T : ι → Finset β) (C : Finset (ι → β)) : ℚ :=
  ((C ∩ (Fintype.piFinset T).image (restr d I)).card : ℚ) / ∏ i ∈ I, ((T i).card : ℚ)

/-- **`|R(I) ∩ 𝒮| = |𝒮| · u_I`** (note §5, the equality in (★); eq. II.2.16). -/
theorem card_filter_restr_eq (d : β) (I : Finset ι) (T : ι → Finset β) (C : Finset (ι → β))
    (hT : ∀ i, (T i).Nonempty) :
    (((Fintype.piFinset T).filter (fun x => restr d I x ∈ C)).card : ℚ) =
      ((Fintype.piFinset T).card : ℚ) * uI d I T C := by
  have hpos : (0 : ℚ) < ∏ i ∈ I, ((T i).card : ℚ) :=
    prod_pos fun i _ => by exact_mod_cast (hT i).card_pos
  rw [card_filter_restr, uI, Fintype.card_piFinset, ← prod_mul_prod_compl I]
  push_cast
  field_simp

/-- **(★)** (note §5, eq. II.2.17): if at most `α` patterns are available (`|C| ≤ α`) and `|T_i| ≥ y_i > 0`, then
`u_I ≤ α / ∏_{i∈I} y_i =: ū_I`. -/
theorem uI_le (d : β) (I : Finset ι) (T : ι → Finset β) (C : Finset (ι → β)) {α : ℚ} (y : ι → ℚ)
    (hC : (C.card : ℚ) ≤ α) (hy : ∀ i ∈ I, 0 < y i) (hyT : ∀ i ∈ I, y i ≤ (T i).card) :
    uI d I T C ≤ α / ∏ i ∈ I, y i := by
  have hy0 : 0 < ∏ i ∈ I, y i := prod_pos hy
  have hyle : ∏ i ∈ I, y i ≤ ∏ i ∈ I, ((T i).card : ℚ) :=
    prod_le_prod₀ (fun i hi => (hy i hi).le) hyT
  have hc : ((C ∩ (Fintype.piFinset T).image (restr d I)).card : ℚ) ≤ α :=
    le_trans (by exact_mod_cast card_le_card inter_subset_left) hC
  unfold uI
  calc ((C ∩ (Fintype.piFinset T).image (restr d I)).card : ℚ) / ∏ i ∈ I, ((T i).card : ℚ)
      ≤ ((C ∩ (Fintype.piFinset T).image (restr d I)).card : ℚ) / ∏ i ∈ I, y i :=
        div_le_div_of_nonneg_left (by positivity) hy0 hyle
    _ ≤ α / ∏ i ∈ I, y i := div_le_div_of_nonneg_right hc hy0.le

/-- Fixing the coordinates in `I₁` does not change the `I₂`-patterns when `I₁, I₂` are disjoint. -/
theorem image_restr_fix (d : β) {I₁ I₂ : Finset ι} (h : Disjoint I₁ I₂) (T : ι → Finset β)
    (hT : ∀ i, (T i).Nonempty) (c : ι → β) :
    (Fintype.piFinset (fun i => if i ∈ I₁ then {c i} else T i)).image (restr d I₂) =
      (Fintype.piFinset T).image (restr d I₂) := by
  have hT' : ∀ i, ((if i ∈ I₁ then {c i} else T i) : Finset β).Nonempty := by
    intro i; split_ifs; exacts [singleton_nonempty _, hT i]
  rw [image_restr d I₂ _ hT', image_restr d I₂ T hT]
  congr 1; funext i
  by_cases h2 : i ∈ I₂
  · have h1 : i ∉ I₁ := fun h1 => disjoint_left.1 h h1 h2
    simp [h1, h2]
  · simp [h2]

/-- **Exact pair intersection** (note §6): for disjoint index sets,
`|R(I₁) ∩ R(I₂) ∩ 𝒮| = c_{I₁} c_{I₂} ∏_{i ∉ I₁ ∪ I₂} |T_i|`. -/
theorem card_filter_restr_pair (d : β) {I₁ I₂ : Finset ι} (h : Disjoint I₁ I₂) (T : ι → Finset β)
    (hT : ∀ i, (T i).Nonempty) (C₁ C₂ : Finset (ι → β)) :
    ((Fintype.piFinset T).filter (fun x => restr d I₁ x ∈ C₁ ∧ restr d I₂ x ∈ C₂)).card =
      (C₁ ∩ (Fintype.piFinset T).image (restr d I₁)).card *
        (C₂ ∩ (Fintype.piFinset T).image (restr d I₂)).card * ∏ i ∈ (I₁ ∪ I₂)ᶜ, (T i).card := by
  set K := C₁ ∩ (Fintype.piFinset T).image (restr d I₁)
  rw [card_eq_sum_card_fiberwise (f := restr d I₁) (t := K)]
  · rw [card_eq_sum_ones K, sum_mul, sum_mul, one_mul]
    apply sum_congr rfl
    intro c hc
    rw [mem_inter] at hc
    rw [filter_filter]
    have hfib : (Fintype.piFinset T).filter
        (fun x => (restr d I₁ x ∈ C₁ ∧ restr d I₂ x ∈ C₂) ∧ restr d I₁ x = c) =
        (Fintype.piFinset (fun i => if i ∈ I₁ then {c i} else T i)).filter
          (fun x => restr d I₂ x ∈ C₂) := by
      rw [← filter_restr_eq d I₁ T hc.2, filter_filter]
      apply filter_congr
      intro x _
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h3, h2⟩; exact ⟨⟨h3 ▸ hc.1, h2⟩, h3⟩
    rw [hfib, card_filter_restr, image_restr_fix d h T hT c]
    congr 1
    have : (I₁ ∪ I₂)ᶜ = I₂ᶜ.filter (fun i => i ∉ I₁) := by
      ext i; simp [mem_compl, mem_filter]; tauto
    rw [this, prod_filter]
    apply prod_congr rfl
    intro i _
    by_cases h1 : i ∈ I₁ <;> simp [h1]
  · intro x hx
    simp only [mem_coe, mem_filter] at hx ⊢
    exact mem_inter.2 ⟨hx.2.1, mem_image_of_mem _ hx.1⟩

/-- **(†) pair term** (note §6): `|R(I₁) ∩ R(I₂) ∩ 𝒮| = |𝒮| · u_{I₁} · u_{I₂}` for disjoint `I₁, I₂`. -/
theorem card_filter_restr_pair_eq (d : β) {I₁ I₂ : Finset ι} (h : Disjoint I₁ I₂) (T : ι → Finset β)
    (hT : ∀ i, (T i).Nonempty) (C₁ C₂ : Finset (ι → β)) :
    (((Fintype.piFinset T).filter (fun x => restr d I₁ x ∈ C₁ ∧ restr d I₂ x ∈ C₂)).card : ℚ) =
      ((Fintype.piFinset T).card : ℚ) * uI d I₁ T C₁ * uI d I₂ T C₂ := by
  have hp : ∀ J : Finset ι, (0 : ℚ) < ∏ i ∈ J, ((T i).card : ℚ) :=
    fun J => prod_pos fun i _ => by exact_mod_cast (hT i).card_pos
  have hsplit : ∏ i, ((T i).card : ℚ) =
      (∏ i ∈ I₁, ((T i).card : ℚ)) * (∏ i ∈ I₂, ((T i).card : ℚ)) * ∏ i ∈ (I₁ ∪ I₂)ᶜ, ((T i).card : ℚ) := by
    rw [← prod_union h, prod_mul_prod_compl]
  rw [card_filter_restr_pair d h T hT, uI, uI, Fintype.card_piFinset]
  push_cast
  rw [hsplit]
  have := hp I₁; have := hp I₂
  field_simp

end Product

/-! ## 3. Block counts α(I) and the variables `w̄, z̄, y` (eq. II.2.9, II.2.13–2.17; note §3–§5) -/

section Alpha

/-- `Σ_{k=a}^{s} p^{s−k} = (p^{s+1−a} − 1)/(p − 1)` for `1 ≤ a` (geometric sum; a class mod `p^k` splits into
`p^{s−k}` blocks). -/
theorem sum_Icc_pow (p : ℚ) (hp : p ≠ 1) (a s : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Icc a s, p ^ (s - k) = (p ^ (s + 1 - a) - 1) / (p - 1) := by
  rw [← geom_sum_eq hp]
  apply sum_nbij' (fun k => s - k) (fun j => s - j)
  · intro k hk; simp only [mem_Icc] at hk; simp only [mem_range]; omega
  · intro j hj; simp only [mem_range] at hj; simp only [mem_Icc]; omega
  · intro k hk; simp only [mem_Icc] at hk; omega
  · intro j hj; simp only [mem_range] at hj; omega
  · intro k _; rfl

/-- **α(I)** (eq. II.2.9, note §3). Summing the block counts `∏_{i∈I} p_i^{s_i − k_i}` over all moduli
`∏_{i∈I} p_i^{k_i}` with `a_i ≤ k_i ≤ s_i` gives `∏_{i∈I} (p_i^{s_i+1−a_i} − 1)/(p_i − 1)`. With `a_i = 1` this is
`∏ (p_i^{s_i} − 1)/(p_i − 1)`; the case `I = {1, i}` of the note (`k₁ ≥ 2` after the enlargement of §2) is `a₁ = 2`,
and `I = {i}` (two sets per modulus) is twice the one-prime sum. -/
theorem alpha_prod {ι : Type*} [DecidableEq ι] (I : Finset ι) (p : ι → ℚ) (hp : ∀ i ∈ I, p i ≠ 1)
    (a s : ι → ℕ) (ha : ∀ i ∈ I, 1 ≤ a i) :
    ∑ k ∈ I.pi (fun i => Icc (a i) (s i)), ∏ x ∈ I.attach, p x.1 ^ (s x.1 - k x.1 x.2) =
      ∏ i ∈ I, (p i ^ (s i + 1 - a i) - 1) / (p i - 1) := by
  rw [← prod_sum I (fun i => Icc (a i) (s i)) (fun i k => p i ^ (s i - k))]
  exact prod_congr rfl fun i hi => sum_Icc_pow (p i) (hp i hi) (a i) (s i) (ha i hi)

/-- The slab count for prime 1 (note §4): `y₁ = p^s − (p^s − 1)/(p − 1) = ((p−2)p^s + 1)/(p − 1)`. -/
theorem y_one_eq (p : ℚ) (hp : p ≠ 1) (s : ℕ) :
    p ^ s - (p ^ s - 1) / (p - 1) = ((p - 2) * p ^ s + 1) / (p - 1) := by
  have : p - 1 ≠ 0 := sub_ne_zero.2 hp
  field_simp; ring

/-- The slab count for `i ≥ 2` (note §4, eq. II.2.13; two sets per modulus `p_i^k` after §2):
`y_i = p^s − 2(p^s − 1)/(p − 1) = ((p−3)p^s + 2)/(p − 1)`. -/
theorem y_eq (p : ℚ) (hp : p ≠ 1) (s : ℕ) :
    p ^ s - 2 * ((p ^ s - 1) / (p - 1)) = ((p - 3) * p ^ s + 2) / (p - 1) := by
  have : p - 1 ≠ 0 := sub_ne_zero.2 hp
  field_simp; ring

/-- `y_i > 0` for `p ≥ 3`, `s ≥ 1` (note §4: `𝒮 ≠ ∅`). -/
theorem y_pos (p : ℚ) (hp : 3 ≤ p) (s : ℕ) : 0 < ((p - 3) * p ^ s + 2) / (p - 1) := by
  have h1 : 0 ≤ (p - 3) * p ^ s := mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
  exact div_pos (by linarith) (by linarith)

theorem y_one_pos (p : ℚ) (hp : 3 ≤ p) (s : ℕ) : 0 < ((p - 2) * p ^ s + 1) / (p - 1) := by
  have h1 : 0 ≤ (p - 2) * p ^ s := mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
  exact div_pos (by linarith) (by linarith)

/-- `w̄ = α({1})/y₁ = (p^s − 1)/((p−2)p^s + 1)` (eq. II.2.17, note §5). -/
theorem wbar_eq (p : ℚ) (hp : 3 ≤ p) (s : ℕ) :
    ((p ^ s - 1) / (p - 1)) / (((p - 2) * p ^ s + 1) / (p - 1)) = (p ^ s - 1) / ((p - 2) * p ^ s + 1) := by
  have h1 : p - 1 ≠ 0 := by intro h; linarith
  have h2 : (p - 2) * p ^ s + 1 ≠ 0 := by
    have : 0 ≤ (p - 2) * p ^ s := mul_nonneg (by linarith) (pow_nonneg (by linarith) _); linarith
  field_simp

/-- `z̄₁ = (p^{s−1} − 1)/(p − 1) / y₁ = (p^{s−1} − 1)/((p−2)p^s + 1)` (the `I = {1,i}` factor, eq. II.2.17). -/
theorem zbar_one_eq (p : ℚ) (hp : 3 ≤ p) (s : ℕ) :
    ((p ^ (s - 1) - 1) / (p - 1)) / (((p - 2) * p ^ s + 1) / (p - 1)) =
      (p ^ (s - 1) - 1) / ((p - 2) * p ^ s + 1) := by
  have h1 : p - 1 ≠ 0 := by intro h; linarith
  have h2 : (p - 2) * p ^ s + 1 ≠ 0 := by
    have : 0 ≤ (p - 2) * p ^ s := mul_nonneg (by linarith) (pow_nonneg (by linarith) _); linarith
  field_simp

/-- `z̄_i = (p^s − 1)/(p − 1) / y_i = (p^s − 1)/((p−3)p^s + 2)` for `i ≥ 2` (eq. II.2.17). -/
theorem zbar_eq (p : ℚ) (hp : 3 ≤ p) (s : ℕ) :
    ((p ^ s - 1) / (p - 1)) / (((p - 3) * p ^ s + 2) / (p - 1)) = (p ^ s - 1) / ((p - 3) * p ^ s + 2) := by
  have h1 : p - 1 ≠ 0 := by intro h; linarith
  have h2 : (p - 3) * p ^ s + 2 ≠ 0 := by
    have : 0 ≤ (p - 3) * p ^ s := mul_nonneg (by linarith) (pow_nonneg (by linarith) _); linarith
  field_simp

end Alpha

/-! ## 4. G1: the multilinear bound (note §7) -/

section G1

variable {κ : Type*} [DecidableEq κ]

/-- `F(u) = Σ_{v ∈ V} u_v − Σ_{ab ∈ E} u_a u_b` (note §6, (†)). -/
def Fml (V : Finset κ) (E : Finset (κ × κ)) (u : κ → ℚ) : ℚ :=
  ∑ v ∈ V, u v - ∑ e ∈ E, u e.1 * u e.2

/-- The neighbour sum `Σ_{b ∼ v} ū_b` (edges counted from both ends). -/
def nbrSum (E : Finset (κ × κ)) (ub : κ → ℚ) (v : κ) : ℚ :=
  ∑ e ∈ E.filter (fun e => e.1 = v), ub e.2 + ∑ e ∈ E.filter (fun e => e.2 = v), ub e.1

/-- **G1** (`notes/e7/bff.md` §7, the condition missing from BFF II's "Assumption"). If `0 ≤ u ≤ ū` on `V`, every
edge has both ends in `V`, and every vertex has neighbour sum `Σ_{b∼v} ū_b ≤ 1`, then `F(u) ≤ F(ū)`.
(No loop-freeness is needed for this form.) -/
theorem multilinear_le (V : Finset κ) (E : Finset (κ × κ)) (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V)
    (u ub : κ → ℚ) (h0 : ∀ v ∈ V, 0 ≤ u v) (hle : ∀ v ∈ V, u v ≤ ub v)
    (hnb : ∀ v ∈ V, nbrSum E ub v ≤ 1) : Fml V E u ≤ Fml V E ub := by
  -- each edge term: ū_a ū_b − u_a u_b ≤ (ū_a − u_a) ū_b + (ū_b − u_b) ū_a
  have hedge : ∑ e ∈ E, (ub e.1 * ub e.2 - u e.1 * u e.2) ≤
      ∑ e ∈ E, ((ub e.1 - u e.1) * ub e.2 + (ub e.2 - u e.2) * ub e.1) := by
    apply sum_le_sum
    intro e he
    obtain ⟨h1, h2⟩ := hE e he
    have a0 := h0 _ h1; have b0 := h0 _ h2; have a1 := hle _ h1; have b1 := hle _ h2
    nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1)]
  -- double counting by the endpoints
  have hfib1 : ∑ e ∈ E, (ub e.1 - u e.1) * ub e.2 =
      ∑ v ∈ V, (ub v - u v) * ∑ e ∈ E.filter (fun e => e.1 = v), ub e.2 := by
    rw [← sum_fiberwise_of_maps_to (g := fun e : κ × κ => e.1) (t := V) (fun e he => (hE e he).1)]
    apply sum_congr rfl; intro v _
    rw [mul_sum]; apply sum_congr rfl; intro e he; rw [(mem_filter.1 he).2]
  have hfib2 : ∑ e ∈ E, (ub e.2 - u e.2) * ub e.1 =
      ∑ v ∈ V, (ub v - u v) * ∑ e ∈ E.filter (fun e => e.2 = v), ub e.1 := by
    rw [← sum_fiberwise_of_maps_to (g := fun e : κ × κ => e.2) (t := V) (fun e he => (hE e he).2)]
    apply sum_congr rfl; intro v _
    rw [mul_sum]; apply sum_congr rfl; intro e he; rw [(mem_filter.1 he).2]
  have hnbsum : ∑ v ∈ V, (ub v - u v) * nbrSum E ub v ≤ ∑ v ∈ V, (ub v - u v) := by
    apply sum_le_sum; intro v hv
    have := sub_nonneg.2 (hle v hv)
    nlinarith [hnb v hv]
  have hsplit : ∑ e ∈ E, ((ub e.1 - u e.1) * ub e.2 + (ub e.2 - u e.2) * ub e.1) =
      ∑ v ∈ V, (ub v - u v) * nbrSum E ub v := by
    rw [sum_add_distrib, hfib1, hfib2, ← sum_add_distrib]
    apply sum_congr rfl; intro v _; unfold nbrSum; ring
  unfold Fml
  have e1 : ∑ v ∈ V, (ub v - u v) = ∑ v ∈ V, ub v - ∑ v ∈ V, u v := sum_sub_distrib _ _
  have e2 : ∑ e ∈ E, (ub e.1 * ub e.2 - u e.1 * u e.2) =
      ∑ e ∈ E, ub e.1 * ub e.2 - ∑ e ∈ E, u e.1 * u e.2 := sum_sub_distrib _ _
  linarith

/-- The edges of Figure 1 on vertex indices (positions in `fig1Vert`): `(fig1Par v, v)`. -/
def fig1E : Finset (ℕ × ℕ) := {(0, 1), (0, 2), (0, 3), (1, 4), (4, 5), (4, 6), (5, 7), (7, 8), (8, 9)}

/-- The two elements of the pair-vertex `v` (`fig1Vert`). -/
def fig1A : ℕ → ℕ | 0 => 1 | 1 => 4 | 2 => 3 | 3 => 3 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 1 | 8 => 2 | _ => 1
def fig1B : ℕ → ℕ | 0 => 2 | 1 => 5 | 2 => 4 | 3 => 5 | 4 => 3 | 5 => 4 | 6 => 5 | 7 => 5 | 8 => 3 | _ => 4

theorem fig1AB : ∀ v < 10, fig1Vert.getD v ∅ = {fig1A v, fig1B v} := by decide

theorem fig1E_spec : (∀ e ∈ fig1E, fig1Par e.2 = some e.1) ∧ fig1E.card = 9 ∧
    ∀ v < 10, ∀ u, fig1Par v = some u → (u, v) ∈ fig1E := by decide

theorem fig1E_mem : ∀ e ∈ fig1E, e.1 ∈ range 10 ∧ e.2 ∈ range 10 := by decide

/-- **G1 for Figure 1** (note §7). With `ū_{{a,b}} = z_a z_b`, `0 ≤ z`, `z₁ ≤ 1/3` and `z_i ≤ 1/2` for
`i = 2, …, 5`, every pair-vertex of Figure 1 has neighbour sum `≤ 1`. (The note's sharper bounds
`z̄_i < 1/(p_i − 3)` are not needed: `z_i ≤ 1/2` suffices.) -/
theorem fig1_neighbour_le_one (z : ℕ → ℚ) (h0 : ∀ i, 0 ≤ z i) (h1 : z 1 ≤ 1 / 3)
    (h2 : z 2 ≤ 1 / 2) (h3 : z 3 ≤ 1 / 2) (h4 : z 4 ≤ 1 / 2) (h5 : z 5 ≤ 1 / 2) :
    ∀ v ∈ range 10, nbrSum fig1E (fun v => z (fig1A v) * z (fig1B v)) v ≤ 1 := by
  have := h0 1; have := h0 2; have := h0 3; have := h0 4; have := h0 5
  have p23 : z 2 * z 3 ≤ 1 / 4 := by nlinarith
  have p24 : z 2 * z 4 ≤ 1 / 4 := by nlinarith
  have p25 : z 2 * z 5 ≤ 1 / 4 := by nlinarith
  have p34 : z 3 * z 4 ≤ 1 / 4 := by nlinarith
  have p35 : z 3 * z 5 ≤ 1 / 4 := by nlinarith
  have p45 : z 4 * z 5 ≤ 1 / 4 := by nlinarith
  have p12 : z 1 * z 2 ≤ 1 / 6 := by nlinarith
  have p13 : z 1 * z 3 ≤ 1 / 6 := by nlinarith
  have p14 : z 1 * z 4 ≤ 1 / 6 := by nlinarith
  have p15 : z 1 * z 5 ≤ 1 / 6 := by nlinarith
  intro v hv
  simp only [mem_range] at hv
  interval_cases v <;>
    simp [nbrSum, fig1E, filter_insert, filter_singleton, fig1A, fig1B] <;> linarith

/-- **G1 on Figure 1, assembled**: under the bounds of `fig1_neighbour_le_one`, `F(u) ≤ F(ū)` for every
`0 ≤ u ≤ ū` on the 10 pair-vertices, where `ū_{{a,b}} = z_a z_b`. -/
theorem fig1_F_le (z : ℕ → ℚ) (h0 : ∀ i, 0 ≤ z i) (h1 : z 1 ≤ 1 / 3)
    (h2 : z 2 ≤ 1 / 2) (h3 : z 3 ≤ 1 / 2) (h4 : z 4 ≤ 1 / 2) (h5 : z 5 ≤ 1 / 2) (u : ℕ → ℚ)
    (hu0 : ∀ v ∈ range 10, 0 ≤ u v) (hule : ∀ v ∈ range 10, u v ≤ z (fig1A v) * z (fig1B v)) :
    Fml (range 10) fig1E u ≤ Fml (range 10) fig1E (fun v => z (fig1A v) * z (fig1B v)) :=
  multilinear_le (range 10) fig1E fig1E_mem u _ hu0 hule (fig1_neighbour_le_one z h0 h1 h2 h3 h4 h5)

/-- `z̄_i ≤ 1/2` for `p_i ≥ 5` (note §7, from `z̄_i < 1/(p_i − 3)`). -/
theorem zbar_le_half (p : ℚ) (hp : 5 ≤ p) (s : ℕ) : (p ^ s - 1) / ((p - 3) * p ^ s + 2) ≤ 1 / 2 := by
  have hps : 1 ≤ p ^ s := one_le_pow₀ (by linarith)
  have hd : 0 < (p - 3) * p ^ s + 2 := by nlinarith
  rw [div_le_div_iff₀ hd (by norm_num)]
  nlinarith

/-- `z̄₁ ≤ 1/3` for `p₁ ≥ 3`, `s₁ ≥ 1` (note §7, from `z̄₁ < 1/(p₁(p₁ − 2))`). -/
theorem zbar_one_le_third (p : ℚ) (hp : 3 ≤ p) (s : ℕ) (hs : 1 ≤ s) :
    (p ^ (s - 1) - 1) / ((p - 2) * p ^ s + 1) ≤ 1 / 3 := by
  have hps : 1 ≤ p ^ (s - 1) := one_le_pow₀ (by linarith)
  have he : p ^ s = p * p ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
  have hk : 0 ≤ (p - 3) * (p + 1) * p ^ (s - 1) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hd : 0 < (p - 2) * p ^ s + 1 := by rw [he]; nlinarith
  rw [div_le_div_iff₀ hd (by norm_num), he]
  nlinarith

end G1

end Erdos7
