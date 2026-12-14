import Erdos7.ThmDTree

/-!
# The block polynomial `G[S]` by the least-element recursion (Brief 147, §1.1 of the Fable report)

Vertices: all **nonempty** index sets `I ⊆ U` (`V1 U`; singletons are kept, unlike `VS` of Theorem B). With integer
block counts `α` (indexed by the canonical list of an index set) and coordinate sizes `q`,

  `G(p :: t) = q_p · G(t) − Σ_{J ⊆ t} α(p :: J) · G(t ∖ J)`,   `G([]) = 1`   (`blockG`; the term `J = ∅` is the
  singleton `{p}`),

and `blockG_eq`: `G(l) = ∏_{i ∈ l} q_i · Z_{V1 l}(w)` with `w_I = α_I / ∏_{i ∈ I} q_i`. So `G[V] = F` and
`G[V ∖ B] = ∏_{i ∉ B} q_i · dZ_B`: every quantity of the leaf rule (T) and of the incremental test (R4) is an
integer computed by `blockG`.
-/

namespace Erdos7

open Finset

noncomputable section

set_option linter.unusedSectionVars false

/-- Nonempty index sets inside `U`. -/
def V1 (U : Finset ℕ) : Finset (Finset ℕ) := U.powerset.filter fun I => I.Nonempty

theorem mem_V1 {U I : Finset ℕ} : I ∈ V1 U ↔ I ⊆ U ∧ I.Nonempty := by simp [V1]

/-- **The recursion on one coordinate `p ∈ U`**, singletons kept. -/
theorem ZG_V1_split (q : Finset ℕ → ℝ) {U : Finset ℕ} {p : ℕ} (hp : p ∈ U) (t : ℝ) :
    ZG DisjR q (V1 U) t = ZG DisjR q (V1 (U.erase p)) t -
      ∑ J ∈ (U.erase p).powerset, t * q (insert p J) * ZG DisjR q (V1 ((U.erase p) \ J)) t := by
  set C := (V1 U).filter (p ∈ ·)
  have hCW : C ⊆ V1 U := filter_subset _ _
  have hcl : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ¬ DisjR c c' := by
    intro c hc c' hc' _ hd
    exact Finset.disjoint_left.mp hd (mem_filter.mp hc).2 (mem_filter.mp hc').2
  rw [ZG_clique disjR_symm t C (V1 U) hCW hcl]
  have e1 : V1 U \ C = V1 (U.erase p) := by
    ext I
    simp only [C, mem_sdiff, mem_filter, mem_V1, not_and]
    constructor
    · rintro ⟨⟨hIU, h2⟩, hn⟩
      exact ⟨fun x hx => mem_erase.mpr ⟨fun e => hn ⟨hIU, h2⟩ (e ▸ hx), hIU hx⟩, h2⟩
    · rintro ⟨hIU, h2⟩
      exact ⟨⟨hIU.trans (erase_subset _ _), h2⟩, fun _ hpI => (notMem_erase p U) (hIU hpI)⟩
  rw [e1]
  congr 1
  apply Finset.sum_nbij' (fun c => c.erase p) (fun J => insert p J)
  · intro c hc
    simp only [C, mem_filter, mem_V1] at hc
    simp only [mem_powerset]
    exact erase_subset_erase _ hc.1.1
  · intro J hJ
    simp only [mem_powerset] at hJ
    simp only [C, mem_filter, mem_V1, mem_insert_self, and_true]
    exact ⟨insert_subset hp (hJ.trans (erase_subset _ _)), insert_nonempty _ _⟩
  · intro c hc
    exact insert_erase (mem_filter.mp hc).2
  · intro J hJ
    have hpJ : p ∉ J := fun h => (notMem_erase p U) ((mem_powerset.mp hJ) h)
    exact erase_insert hpJ
  · intro c hc
    have hpc : p ∈ c := (mem_filter.mp hc).2
    rw [insert_erase hpc]
    congr 2
    ext I
    rw [copG, mem_filter, mem_V1, mem_V1, subset_sdiff, subset_erase]
    simp only [DisjR]
    constructor
    · rintro ⟨⟨⟨hIU, hpI⟩, h2⟩, hd⟩
      refine ⟨⟨⟨hIU, hpI⟩, ?_⟩, h2⟩
      exact Finset.disjoint_of_subset_right (erase_subset _ _) hd
    · rintro ⟨⟨⟨hIU, hpI⟩, hd⟩, h2⟩
      refine ⟨⟨⟨hIU, hpI⟩, h2⟩, ?_⟩
      rw [Finset.disjoint_left] at hd ⊢
      intro x hxI hxc
      by_cases hxp : x = p
      · exact hpI (hxp ▸ hxI)
      · exact hd hxI (mem_erase.mpr ⟨hxp, hxc⟩)

/-- **The block polynomial** `G(l)` (integer; `f` is fuel, `f ≥ length l` suffices). -/
def blockG (α : List ℕ → ℤ) (q : ℕ → ℤ) : ℕ → List ℕ → ℤ
  | 0, _ => 1
  | _ + 1, [] => 1
  | f + 1, p :: t => q p * blockG α q f t - ((splits t).map fun s => α (p :: s.1) * blockG α q f s.2).sum

/-- The weights `w_I = α_I / ∏_{i∈I} q_i`. -/
def wOf (plist : List ℕ) (α : List ℕ → ℤ) (q : ℕ → ℤ) (I : Finset ℕ) : ℝ :=
  (α (canon plist I) : ℝ) / ∏ i ∈ I, (q i : ℝ)

theorem prod_toFinset_split {q : ℕ → ℝ} {r J : Finset ℕ} (hJ : J ⊆ r) :
    ∏ i ∈ r, q i = (∏ i ∈ J, q i) * ∏ i ∈ r \ J, q i := by
  rw [mul_comm, prod_sdiff hJ]

/-- **`G = ∏ q · Z`.** -/
theorem blockG_eq (plist : List ℕ) (hpl : plist.Nodup) (α : List ℕ → ℤ) (q : ℕ → ℤ)
    (hq : ∀ i ∈ plist, q i ≠ 0) :
    ∀ (f : ℕ) (l : List ℕ), l.Sublist plist → l.length ≤ f →
      (blockG α q f l : ℝ) = (∏ i ∈ l.toFinset, (q i : ℝ)) * ZG DisjR (wOf plist α q) (V1 l.toFinset) 1 := by
  intro f
  induction f with
  | zero =>
    intro l _ hl
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [show V1 ([] : List ℕ).toFinset = ∅ by simp [V1], ZG_empty]
    simp [blockG]
  | succ f ih =>
    intro l hsub hl
    cases l with
    | nil =>
      rw [show V1 ([] : List ℕ).toFinset = ∅ by simp [V1], ZG_empty]
      simp [blockG]
    | cons p r =>
      have hnd : (p :: r).Nodup := hsub.nodup hpl
      have hpt : p ∉ r := (List.nodup_cons.mp hnd).1
      have htnd : r.Nodup := (List.nodup_cons.mp hnd).2
      have hpt' : p ∉ r.toFinset := by simpa using hpt
      have htsub : r.Sublist plist := (List.sublist_cons_self p r).trans hsub
      have hU : (p :: r).toFinset.erase p = r.toFinset := by
        rw [List.toFinset_cons, erase_insert hpt']
      have hqp : (q p : ℝ) ≠ 0 := by exact_mod_cast hq p (hsub.subset (List.mem_cons_self ..))
      have hqr : ∀ J ⊆ r.toFinset, (∏ i ∈ J, (q i : ℝ)) ≠ 0 := fun J hJ =>
        prod_ne_zero_iff.mpr fun i hi => by
          have : i ∈ r := List.mem_toFinset.mp (hJ hi)
          exact_mod_cast hq i (htsub.subset this)
      rw [ZG_V1_split _ (show p ∈ (p :: r).toFinset by simp) 1, hU]
      simp only [blockG]
      rw [Int.cast_sub, Int.cast_mul, Int.cast_list_sum, List.map_map]
      rw [ih r htsub (by simp at hl; omega)]
      set Z := fun K : Finset ℕ => ZG DisjR (wOf plist α q) (V1 K) 1
      have hmap : ((splits r).map ((Int.cast : ℤ → ℝ) ∘ fun s => α (p :: s.1) * blockG α q f s.2)).sum =
          ((splits r).map fun s => (fun J K : Finset ℕ =>
            (α (canon plist (insert p J)) : ℝ) * ((∏ i ∈ K, (q i : ℝ)) * Z K)) s.1.toFinset s.2.toFinset).sum := by
        congr 1
        refine List.map_congr_left fun s hs => ?_
        obtain ⟨h1, h2⟩ := mem_splits hs
        have hc : canon plist (insert p s.1.toFinset) = p :: s.1 := by
          rw [← List.toFinset_cons]; exact canon_toFinset ((h1.cons_cons p).trans hsub) hpl
        simp only [Function.comp_apply, hc]
        push_cast
        rw [ih s.2 (h2.trans htsub) (by have := h2.length_le; simp at hl; omega)]
      have hsum := sum_splits (fun J K : Finset ℕ =>
        (α (canon plist (insert p J)) : ℝ) * ((∏ i ∈ K, (q i : ℝ)) * Z K)) r htnd
      rw [hmap, hsum, List.toFinset_cons, prod_insert hpt', mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun J hJ => ?_
        have hJr : J ⊆ r.toFinset := mem_powerset.mp hJ
        have hpJ : p ∉ J := fun h => hpt' (hJr h)
        unfold wOf
        rw [prod_insert hpJ, prod_toFinset_split hJr]
        field_simp [hqp, hqr J hJr]
        rfl

end

end Erdos7
