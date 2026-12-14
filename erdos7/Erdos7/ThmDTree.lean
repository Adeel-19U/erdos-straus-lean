import Erdos7.ThmDCore

/-!
# Theorem D: decision trees with (T)-leaves are sound (Brief 147)

A node of the certificate (§1.3 of `claude/reports/fable-breakthrough.md`) is a pair of fibre loads `a¹, a²` and the
list `U` of undecided classes (index set, weight). `NodeOK V a¹ a² U` says: for **every** way of distributing `U`
over the two fibres, one fibre load stays in the Shearer region. Distributions are splits `U¹ ++ U²` that are
permutations of `U` (classes are never split, and repeated entries are allowed).

* `addAll_apply`, `addAll_perm`: the load after adding a list depends only on the multiset of additions.
* `nodeOK_branch`: branching on a class `c` (child 1: `c` goes to fibre 1, child 2: to fibre 2) is sound.
* `nodeOK_leafT`: a (T)-leaf is sound (`leafT_sound`).
* `DCert`: certificates (binary trees with (T)-leaves) as an inductive predicate; `DCert.sound`.
-/

namespace Erdos7

open Finset

noncomputable section

set_option linter.unusedSectionVars false

theorem addAll_cons (w : Finset ℕ → ℝ) (p : Finset ℕ × ℝ) (L : List (Finset ℕ × ℝ)) :
    addAll w (p :: L) = addAll (addW w p.1 p.2) L := rfl

theorem addAll_apply : ∀ (L : List (Finset ℕ × ℝ)) (w : Finset ℕ → ℝ) (v : Finset ℕ),
    addAll w L v = w v + ((L.filter fun p => decide (p.1 = v)).map (·.2)).sum
  | [], w, v => by simp [addAll]
  | p :: L, w, v => by
    rw [addAll_cons, addAll_apply L]
    by_cases h : p.1 = v
    · subst h
      simp [addW]
      ring
    · have h' : v ≠ p.1 := fun e => h e.symm
      simp [addW, h, Function.update_of_ne h']

theorem addAll_perm (w : Finset ℕ → ℝ) {L L' : List (Finset ℕ × ℝ)} (h : L.Perm L') :
    addAll w L = addAll w L' := by
  funext v
  rw [addAll_apply, addAll_apply, ((h.filter _).map _).sum_eq]

/-- Every distribution of `U` over the two fibres leaves one fibre in the Shearer region. -/
def NodeOK (V : Finset (Finset ℕ)) (a1 a2 : Finset ℕ → ℝ) (U : List (Finset ℕ × ℝ)) : Prop :=
  ∀ U1 U2 : List (Finset ℕ × ℝ), (U1 ++ U2).Perm U → InSR V (addAll a1 U1) ∨ InSR V (addAll a2 U2)

theorem nodeOK_perm {V : Finset (Finset ℕ)} {a1 a2 : Finset ℕ → ℝ} {U U' : List (Finset ℕ × ℝ)}
    (h : U.Perm U') (hU : NodeOK V a1 a2 U) : NodeOK V a1 a2 U' :=
  fun U1 U2 hp => hU U1 U2 (hp.trans h.symm)

/-- **Branching** on the class `c` is sound. -/
theorem nodeOK_branch {V : Finset (Finset ℕ)} {a1 a2 : Finset ℕ → ℝ} (c : Finset ℕ × ℝ)
    {R : List (Finset ℕ × ℝ)} (h1 : NodeOK V (addW a1 c.1 c.2) a2 R) (h2 : NodeOK V a1 (addW a2 c.1 c.2) R) :
    NodeOK V a1 a2 (c :: R) := by
  intro U1 U2 hp
  have hc : c ∈ U1 ++ U2 := hp.symm.subset (List.mem_cons_self ..)
  rcases List.mem_append.mp hc with hc1 | hc2
  · have e1 : U1.Perm (c :: U1.erase c) := List.perm_cons_erase hc1
    have e2 : (c :: (U1.erase c ++ U2)).Perm (c :: R) :=
      ((e1.append_right U2).symm.trans hp)
    rcases h1 (U1.erase c) U2 e2.cons_inv with h | h
    · left
      rw [addAll_perm a1 e1, addAll_cons]; exact h
    · exact Or.inr h
  · have e1 : U2.Perm (c :: U2.erase c) := List.perm_cons_erase hc2
    have e2 : (c :: (U1 ++ U2.erase c)).Perm (c :: R) :=
      (List.perm_middle.symm.trans (e1.append_left U1).symm).trans hp
    rcases h2 U1 (U2.erase c) e2.cons_inv with h | h
    · exact Or.inl h
    · right
      rw [addAll_perm a2 e1, addAll_cons]; exact h

/-- A **(T)-leaf** is sound. -/
theorem nodeOK_leafT {V : Finset (Finset ℕ)} {a1 a2 : Finset ℕ → ℝ} (h1 : InSR V a1) (h2 : InSR V a2)
    (h1nn : ∀ v ∈ V, 0 ≤ a1 v) (h2nn : ∀ v ∈ V, 0 ≤ a2 v) {θ1 θ2 : ℝ} (hθ1 : 0 ≤ θ1) (hθ2 : 0 ≤ θ2)
    {U : List (Finset ℕ × ℝ)} (hU : ∀ p ∈ U, 0 ≤ p.2)
    (hT : leafSum V a1 a2 θ1 θ2 U < θ1 * ZG DisjR a1 V 1 + θ2 * ZG DisjR a2 V 1) : NodeOK V a1 a2 U :=
  fun U1 U2 hp => leafT_sound h1 h2 h1nn h2nn hθ1 hθ2 hU hT U1 U2 hp

/-- An **(A)-leaf** (one fibre stays in the region whatever is added) is sound. -/
theorem nodeOK_leafA1 {V : Finset (Finset ℕ)} {a1 a2 : Finset ℕ → ℝ} {U : List (Finset ℕ × ℝ)}
    (hU : ∀ p ∈ U, 0 ≤ p.2) (h : InSR V (addAll a1 U)) : NodeOK V a1 a2 U := by
  intro U1 U2 hp
  left
  refine (InSR_of_le (fun v _ => ?_) h).1
  rw [addAll_apply, addAll_apply, ← ((hp.filter _).map _).sum_eq, List.filter_append, List.map_append,
    List.sum_append]
  have : 0 ≤ ((U2.filter fun p => decide (p.1 = v)).map (·.2)).sum :=
    List.sum_nonneg fun y hy => by
      obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hy
      exact hU p (hp.subset (List.mem_append_right _ (List.mem_filter.mp hp').1))
  linarith

/-- **Certificates**: binary decision trees whose leaves are (T)-leaves, with both fibre loads in the region at every
node and nonnegative weights. -/
inductive DCert (V : Finset (Finset ℕ)) : (Finset ℕ → ℝ) → (Finset ℕ → ℝ) → List (Finset ℕ × ℝ) → Prop
  | leafT {a1 a2 U} (h1 : InSR V a1) (h2 : InSR V a2) (h1nn : ∀ v ∈ V, 0 ≤ a1 v) (h2nn : ∀ v ∈ V, 0 ≤ a2 v)
      (θ1 θ2 : ℝ) (hθ1 : 0 ≤ θ1) (hθ2 : 0 ≤ θ2) (hU : ∀ p ∈ U, 0 ≤ p.2)
      (hT : leafSum V a1 a2 θ1 θ2 U < θ1 * ZG DisjR a1 V 1 + θ2 * ZG DisjR a2 V 1) : DCert V a1 a2 U
  | branch {a1 a2 R} (c : Finset ℕ × ℝ) (h1 : DCert V (addW a1 c.1 c.2) a2 R) (h2 : DCert V a1 (addW a2 c.1 c.2) R) :
      DCert V a1 a2 (c :: R)
  | perm {a1 a2 U U'} (h : U.Perm U') (hc : DCert V a1 a2 U) : DCert V a1 a2 U'

theorem DCert.sound {V : Finset (Finset ℕ)} {a1 a2 : Finset ℕ → ℝ} {U : List (Finset ℕ × ℝ)}
    (h : DCert V a1 a2 U) : NodeOK V a1 a2 U := by
  induction h with
  | leafT h1 h2 h1nn h2nn θ1 θ2 hθ1 hθ2 hU hT => exact nodeOK_leafT h1 h2 h1nn h2nn hθ1 hθ2 hU hT
  | branch c _ _ ih1 ih2 => exact nodeOK_branch c ih1 ih2
  | perm hp _ ih => exact nodeOK_perm hp ih

/-- **The hypothesis of Theorem D from a certificate**: at the root both fibres carry the base load `β`; for every
assignment `σ` of the undecided (splittable) classes to the fibres, one fibre load is in the Shearer region. -/
theorem thmD_hyp_of_cert {V : Finset (Finset ℕ)} {β : Finset ℕ → ℝ} {ι : Type*} (cls : List ι)
    (f : ι → Finset ℕ × ℝ) (h : DCert V β β (cls.map f)) (σ : ι → Bool) :
    InSR V (addAll β ((cls.filter σ).map f)) ∨ InSR V (addAll β ((cls.filter fun i => !σ i).map f)) := by
  refine h.sound _ _ ?_
  rw [← List.map_append]
  exact (List.filter_append_perm σ cls).map f

end

end Erdos7
