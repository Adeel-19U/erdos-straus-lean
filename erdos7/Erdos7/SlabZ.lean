import Erdos7.ShearerG

/-!
# The independence polynomial of the index-set graph, computed (Brief 129)

Theorem B of `notes/e7/beyond-bff.md` uses Shearer on the graph whose vertices are the index sets `I ⊆ U` with
`|I| ≥ 2` (`VS U`), two being compatible iff disjoint. Its `Z` has up to `2^247` terms as a sum over vertex sets;
here it is computed by the recursion on the least prime (`notes/e7/beyond-bff-data/shearer_slab.py`):

  `Z(U) = Z(U ∖ p) − t · ∑_{∅ ≠ J ⊆ U ∖ p} ū(p ∪ J) · Z(U ∖ p ∖ J)`.

* `ZG_clique`: removing a clique `C` from `W`: `Z_W = Z_{W∖C} − Σ_{c∈C} t q_c Z_{(W∖C) ∩ compatible(c)}`.
* `ZG_VS_split`: the recursion above, for `ZG` on `VS U`.
* `zP`: the coefficient list (over `ℚ`) by that recursion on a list of primes; `evalQ_zP`: it evaluates to `ZG`.
-/

namespace Erdos7

open Finset

set_option linter.unusedSectionVars false

/-! ## Removing a clique -/

section Clique

variable {κ : Type*} [DecidableEq κ] {R : κ → κ → Prop} [DecidableRel R] {q : κ → ℝ}

theorem ZG_clique (hR : ∀ i j, R i j → R j i) (t : ℝ) : ∀ (C W : Finset κ), C ⊆ W →
    (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ¬ R c c') →
    ZG R q W t = ZG R q (W \ C) t - ∑ c ∈ C, t * q c * ZG R q (copG R c (W \ C)) t := by
  intro C
  induction C using Finset.induction_on with
  | empty => intro W _ _; simp
  | insert c C hcC ih =>
    intro W hCW hcl
    have hcW : c ∈ W := hCW (mem_insert_self _ _)
    have hC' : C ⊆ W.erase c := fun x hx => mem_erase.mpr ⟨fun e => hcC (e ▸ hx), hCW (mem_insert_of_mem hx)⟩
    have hcl' : ∀ x ∈ C, ∀ x' ∈ C, x ≠ x' → ¬ R x x' :=
      fun x hx x' hx' h => hcl x (mem_insert_of_mem hx) x' (mem_insert_of_mem hx') h
    have e1 : W.erase c \ C = W \ insert c C := by
      ext x; simp only [mem_sdiff, mem_erase, mem_insert]; tauto
    have e2 : copG R c (W.erase c) = copG R c (W \ insert c C) := by
      ext x
      simp only [copG, mem_filter, mem_erase, mem_sdiff, mem_insert]
      constructor
      · rintro ⟨⟨hxc, hxW⟩, hR'⟩
        refine ⟨⟨hxW, ?_⟩, hR'⟩
        rintro (h | h)
        · exact hxc h
        · exact hcl x (mem_insert_of_mem h) c (mem_insert_self _ _) (fun e => hcC (e ▸ h)) hR'
      · rintro ⟨⟨hxW, hx⟩, hR'⟩
        exact ⟨⟨fun h => hx (Or.inl h), hxW⟩, hR'⟩
    rw [ZG_erase hR hcW, ih (W.erase c) hC' hcl', e1, e2, sum_insert hcC]
    ring

end Clique

/-! ## The index-set graph -/

/-- Index sets of size `≥ 2` inside `U`. -/
def VS (U : Finset ℕ) : Finset (Finset ℕ) := U.powerset.filter fun I => 2 ≤ I.card

/-- Compatibility = disjointness. -/
def DisjR (I J : Finset ℕ) : Prop := Disjoint I J

instance : DecidableRel DisjR := fun I J => by unfold DisjR; infer_instance

theorem disjR_symm : ∀ I J, DisjR I J → DisjR J I := fun _ _ h => Disjoint.symm h

theorem mem_VS {U I : Finset ℕ} : I ∈ VS U ↔ I ⊆ U ∧ 2 ≤ I.card := by simp [VS]

/-- **The recursion on one prime `p ∈ U`.** -/
theorem ZG_VS_split (q : Finset ℕ → ℝ) {U : Finset ℕ} {p : ℕ} (hp : p ∈ U) (t : ℝ) :
    ZG DisjR q (VS U) t = ZG DisjR q (VS (U.erase p)) t -
      ∑ J ∈ (U.erase p).powerset.filter (· ≠ ∅),
        t * q (insert p J) * ZG DisjR q (VS ((U.erase p) \ J)) t := by
  set C := (VS U).filter (p ∈ ·)
  have hCW : C ⊆ VS U := filter_subset _ _
  have hcl : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ¬ DisjR c c' := by
    intro c hc c' hc' _ hd
    exact Finset.disjoint_left.mp hd (mem_filter.mp hc).2 (mem_filter.mp hc').2
  rw [ZG_clique disjR_symm t C (VS U) hCW hcl]
  have e1 : VS U \ C = VS (U.erase p) := by
    ext I
    simp only [C, mem_sdiff, mem_filter, mem_VS, not_and]
    constructor
    · rintro ⟨⟨hIU, h2⟩, hn⟩
      exact ⟨fun x hx => mem_erase.mpr ⟨fun e => hn ⟨hIU, h2⟩ (e ▸ hx), hIU hx⟩, h2⟩
    · rintro ⟨hIU, h2⟩
      exact ⟨⟨hIU.trans (erase_subset _ _), h2⟩, fun _ hpI => (notMem_erase p U) (hIU hpI)⟩
  rw [e1]
  congr 1
  apply Finset.sum_nbij' (fun c => c.erase p) (fun J => insert p J)
  · intro c hc
    simp only [C, mem_filter, mem_VS] at hc
    simp only [mem_filter, mem_powerset, ne_eq]
    refine ⟨erase_subset_erase _ hc.1.1, fun h => ?_⟩
    have := card_erase_of_mem hc.2
    rw [h, card_empty] at this
    omega
  · intro J hJ
    simp only [mem_filter, mem_powerset, ne_eq] at hJ
    have hpJ : p ∉ J := fun h => (notMem_erase p U) (hJ.1 h)
    simp only [C, mem_filter, mem_VS, mem_insert_self, and_true]
    refine ⟨insert_subset hp (hJ.1.trans (erase_subset _ _)), ?_⟩
    rw [card_insert_of_notMem hpJ]
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr hJ.2)
    omega
  · intro c hc
    exact insert_erase (mem_filter.mp hc).2
  · intro J hJ
    have hpJ : p ∉ J := fun h => (notMem_erase p U) ((mem_powerset.mp (mem_filter.mp hJ).1) h)
    exact erase_insert hpJ
  · intro c hc
    have hpc : p ∈ c := (mem_filter.mp hc).2
    have hcU : c ⊆ U := (mem_VS.mp (mem_filter.mp hc).1).1
    rw [insert_erase hpc]
    congr 2
    ext I
    rw [copG, mem_filter, mem_VS, mem_VS, subset_sdiff, subset_erase]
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

/-! ## Rational coefficient lists -/

/-- Horner evaluation of a rational coefficient list. -/
noncomputable def evalQ : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => c + x * evalQ cs x

/-- Coefficientwise sum. -/
def addQ : List ℚ → List ℚ → List ℚ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: addQ p q

theorem evalQ_addQ (p q : List ℚ) (x : ℝ) : evalQ (addQ p q) x = evalQ p x + evalQ q x := by
  induction p generalizing q with
  | nil => simp [addQ, evalQ]
  | cons a p ih =>
    cases q with
    | nil => simp [addQ, evalQ]
    | cons b q => simp only [addQ, evalQ, ih]; push_cast; ring

theorem evalQ_smul (k : ℚ) (p : List ℚ) (x : ℝ) : evalQ (p.map (k * ·)) x = k * evalQ p x := by
  induction p with
  | nil => simp [evalQ]
  | cons a p ih => simp only [List.map_cons, evalQ, ih]; push_cast; ring

/-- Sum of a list of coefficient lists. -/
def sumQ (l : List (List ℚ)) : List ℚ := l.foldr addQ []

theorem evalQ_sumQ (l : List (List ℚ)) (x : ℝ) : evalQ (sumQ l) x = (l.map (evalQ · x)).sum := by
  induction l with
  | nil => simp [sumQ, evalQ]
  | cons a l ih => simp only [sumQ, List.foldr_cons] at ih ⊢; rw [evalQ_addQ, ih]; simp

/-! ## Subsets of a list together with their complements -/

/-- All pairs `(J, t ∖ J)` for sub-lists `J` of `t`. -/
def splits : List ℕ → List (List ℕ × List ℕ)
  | [] => [([], [])]
  | a :: t => (splits t).map (fun s => (s.1, a :: s.2)) ++ (splits t).map (fun s => (a :: s.1, s.2))

theorem mem_splits : ∀ {t : List ℕ} {s : List ℕ × List ℕ}, s ∈ splits t → s.1.Sublist t ∧ s.2.Sublist t
  | [], s, h => by simp [splits] at h; subst h; simp
  | a :: t, s, h => by
    simp only [splits, List.mem_append, List.mem_map] at h
    rcases h with ⟨s', hs', rfl⟩ | ⟨s', hs', rfl⟩
    · exact ⟨(mem_splits hs').1.cons a, (mem_splits hs').2.cons_cons a⟩
    · exact ⟨(mem_splits hs').1.cons_cons a, (mem_splits hs').2.cons a⟩

theorem sum_splits (G : Finset ℕ → Finset ℕ → ℝ) : ∀ (t : List ℕ), t.Nodup →
    ((splits t).map (fun s => G s.1.toFinset s.2.toFinset)).sum =
      ∑ J ∈ t.toFinset.powerset, G J (t.toFinset \ J)
  | [], _ => by simp [splits]
  | a :: t, ht => by
    have hat : a ∉ t := (List.nodup_cons.mp ht).1
    have htn : t.Nodup := (List.nodup_cons.mp ht).2
    have hat' : a ∉ t.toFinset := by simpa using hat
    rw [List.toFinset_cons, sum_powerset_insert hat', splits, List.map_append, List.sum_append, List.map_map,
      List.map_map]
    congr 1
    · have h1 : ∀ s ∈ splits t, ((fun s : List ℕ × List ℕ => G s.1.toFinset s.2.toFinset) ∘
          (fun s : List ℕ × List ℕ => (s.1, a :: s.2))) s = G s.1.toFinset (insert a s.2.toFinset) :=
        fun s _ => by simp
      rw [List.map_congr_left h1, sum_splits (fun J K => G J (insert a K)) t htn]
      refine Finset.sum_congr rfl fun J hJ => ?_
      have hJt : J ⊆ t.toFinset := mem_powerset.mp hJ
      congr 1
      ext x
      simp only [mem_insert, mem_sdiff]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, fun h => hat' (hJt h)⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, h2⟩
    · have h1 : ∀ s ∈ splits t, ((fun s : List ℕ × List ℕ => G s.1.toFinset s.2.toFinset) ∘
          (fun s : List ℕ × List ℕ => (a :: s.1, s.2))) s = G (insert a s.1.toFinset) s.2.toFinset :=
        fun s _ => by simp
      rw [List.map_congr_left h1, sum_splits (fun J K => G (insert a J) K) t htn]
      refine Finset.sum_congr rfl fun J _ => ?_
      congr 1
      ext x
      simp only [mem_insert, mem_sdiff, not_or]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, fun e => hat' (e ▸ h1), h2⟩
      · rintro ⟨h1 | h1, h2, h3⟩
        · exact absurd h1 h2
        · exact ⟨h1, h3⟩

/-! ## The recursion -/

/-- Coefficients of `Z(U)` (`U` a list of primes, least first), with `ū` given as a function of the index list. -/
def zP (u : List ℕ → ℚ) : ℕ → List ℕ → List ℚ
  | 0, _ => [1]
  | _ + 1, [] => [1]
  | f + 1, p :: t => addQ (zP u f t)
      (0 :: sumQ ((splits t).map fun s => if s.1 = [] then [] else (zP u f s.2).map ((-u (p :: s.1)) * ·)))

/-- A sub-list of a duplicate-free list is recovered by filtering. -/
theorem filter_mem_of_sublist {J l : List ℕ} (h : J.Sublist l) (hl : l.Nodup) :
    l.filter (fun x => decide (x ∈ J)) = J := by
  induction h with
  | slnil => rfl
  | cons a h ih =>
    have haJ : a ∉ _ := fun hm => (List.nodup_cons.mp hl).1 (h.subset hm)
    rw [List.filter_cons_of_neg (by simpa using haJ)]
    exact ih (List.nodup_cons.mp hl).2
  | cons_cons a h ih =>
    rw [List.filter_cons_of_pos (by simp)]
    congr 1
    refine (List.filter_congr fun x hx => ?_).trans (ih (List.nodup_cons.mp hl).2)
    have : x ≠ a := fun e => (List.nodup_cons.mp hl).1 (e ▸ hx)
    simp only [List.mem_cons, this, false_or]

/-- The canonical list of an index set: the primes of `plist` in it, in order. -/
def canon (plist : List ℕ) (I : Finset ℕ) : List ℕ := plist.filter (fun x => decide (x ∈ I))

theorem canon_toFinset {plist J : List ℕ} (h : J.Sublist plist) (hl : plist.Nodup) :
    canon plist J.toFinset = J := by
  unfold canon
  exact (List.filter_congr fun x _ => by simp only [List.mem_toFinset]).trans (filter_mem_of_sublist h hl)

theorem evalQ_zP (plist : List ℕ) (hpl : plist.Nodup) (u : List ℕ → ℚ) (t : ℝ) :
    ∀ (f : ℕ) (l : List ℕ), l.Sublist plist → l.length ≤ f →
      evalQ (zP u f l) t = ZG DisjR (fun I => (u (canon plist I) : ℝ)) (VS l.toFinset) t := by
  intro f
  induction f with
  | zero =>
    intro l _ hl
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [show VS ([] : List ℕ).toFinset = ∅ by simp [VS, Finset.filter_singleton], ZG_empty]
    simp [zP, evalQ]
  | succ f ih =>
    intro l hsub hl
    cases l with
    | nil =>
      rw [show VS ([] : List ℕ).toFinset = ∅ by simp [VS, Finset.filter_singleton], ZG_empty]
      simp [zP, evalQ]
    | cons p r =>
      have hnd : (p :: r).Nodup := hsub.nodup hpl
      have hpt : p ∉ r := (List.nodup_cons.mp hnd).1
      have htnd : r.Nodup := (List.nodup_cons.mp hnd).2
      have hpt' : p ∉ r.toFinset := by simpa using hpt
      have htsub : r.Sublist plist := (List.sublist_cons_self p r).trans hsub
      have hU : (p :: r).toFinset.erase p = r.toFinset := by
        rw [List.toFinset_cons, erase_insert hpt']
      rw [ZG_VS_split _ (show p ∈ (p :: r).toFinset by simp) t, hU]
      simp only [zP, evalQ_addQ, evalQ, evalQ_sumQ, List.map_map]
      rw [ih r htsub (by simp at hl; omega)]
      set G : Finset ℕ → Finset ℕ → ℝ := fun J K => if J = ∅ then 0 else
        -((u (canon plist (insert p J)) : ℝ) * ZG DisjR (fun I => (u (canon plist I) : ℝ)) (VS K) t) with hG
      have hterm : ∀ s ∈ splits r, ((fun P => evalQ P t) ∘ fun s =>
          if s.1 = [] then [] else (zP u f s.2).map ((-u (p :: s.1)) * ·)) s = G s.1.toFinset s.2.toFinset := by
        intro s hs
        obtain ⟨h1, h2⟩ := mem_splits hs
        simp only [Function.comp_apply, hG, List.toFinset_eq_empty_iff]
        split_ifs with hJ
        · simp [evalQ]
        · rw [evalQ_smul, ih s.2 (h2.trans htsub) (by have := h2.length_le; simp at hl; omega)]
          have hc : canon plist (insert p s.1.toFinset) = p :: s.1 := by
            rw [← List.toFinset_cons]; exact canon_toFinset ((h1.cons_cons p).trans hsub) hpl
          rw [hc]; push_cast; ring
      rw [List.map_congr_left hterm, sum_splits G r htnd, Finset.sum_filter, Finset.mul_sum]
      push_cast
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun J _ => ?_
      simp only [hG]
      by_cases hJ0 : J = ∅
      · simp [hJ0]
      · simp only [hJ0, ne_eq, not_false_eq_true, ite_true, ite_false]; ring
