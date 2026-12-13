import Erdos7.Shearer

/-!
# Shearer's bound for an abstract dependency graph, with `P(A) ≤ q` (Brief 129)

The generalisation of `Shearer.lean` (Theorem A of `notes/e7/l410.md`) needed for Theorem B of
`notes/e7/beyond-bff.md` (Brief 127). Vertices `v : κ`; a symmetric relation `R` ("compatible", i.e. not adjacent);
weights `q v ≥ 0`;

  `ZG R q W t = ∑_{I ⊆ W, pairwise compatible} ∏_{i ∈ I} (-(t · q i))`.

* `ZG_insert`: `ZG (W ∪ v) = ZG W − t q_v ZG (W ∩ compatible(v))`.
* `ZG_pos_of_path`: positivity on `[0, 1]` of `ZG V` gives `ZG W (1) > 0` for all `W ⊆ V`.
* `shearerG`: **Shearer's lemma, counting form.** On a finite set `Ω` with events `E v`, suppose that for every
  vertex `v` and every set `T` of vertices compatible with `v`, `#(E_v ∩ B_T) ≤ q_v · #B_T`, where `B_T` is the set
  of points of `Ω` in no `E_u`, `u ∈ T`. If `ZG W (1) > 0` for every `W ⊆ V`, then `#B_V ≥ #Ω · ZG V (1)`.

All proofs follow `Shearer.lean` (Shearer 1985, via `notes/e7/l410.md` §2); only the independence step changes from
an equality to `≤ q_v`.
-/

namespace Erdos7

open Finset

noncomputable section

set_option linter.unusedSectionVars false

variable {κ : Type*} [DecidableEq κ] (R : κ → κ → Prop) [DecidableRel R] (q : κ → ℝ)

/-- The vertices of `I` are pairwise compatible. -/
def IndepG (I : Finset κ) : Prop := ∀ i ∈ I, ∀ j ∈ I, i ≠ j → R i j

instance : DecidablePred (IndepG R) := fun I => by unfold IndepG; infer_instance

/-- The independence polynomial at `t · q`. -/
def ZG (W : Finset κ) (t : ℝ) : ℝ := ∑ I ∈ W.powerset, if IndepG R I then ∏ i ∈ I, (-(t * q i)) else 0

/-- The elements of `W` compatible with `v`. -/
def copG (v : κ) (W : Finset κ) : Finset κ := W.filter fun u => R u v

variable {R q}

theorem copG_subset (v : κ) (W : Finset κ) : copG R v W ⊆ W := Finset.filter_subset _ _

theorem ZG_empty (t : ℝ) : ZG R q ∅ t = 1 := by simp [ZG, IndepG]

theorem ZG_insert (hR : ∀ i j, R i j → R j i) {v : κ} {W : Finset κ} (hv : v ∉ W) (t : ℝ) :
    ZG R q (insert v W) t = ZG R q W t - t * q v * ZG R q (copG R v W) t := by
  unfold ZG
  rw [Finset.sum_powerset_insert hv]
  have key : ∀ I ∈ W.powerset, (if IndepG R (insert v I) then ∏ i ∈ insert v I, (-(t * q i)) else 0) =
      -(t * q v) * (if ∀ u ∈ I, R u v then (if IndepG R I then ∏ i ∈ I, (-(t * q i)) else 0) else 0) := by
    intro I hI
    have hvI : v ∉ I := fun h => hv (mem_powerset.mp hI h)
    have hpc : IndepG R (insert v I) ↔ IndepG R I ∧ ∀ u ∈ I, R u v := by
      unfold IndepG
      constructor
      · intro h
        exact ⟨fun i hi j hj hij => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij,
          fun u hu => h u (mem_insert_of_mem hu) v (mem_insert_self _ _) (fun e => hvI (e ▸ hu))⟩
      · rintro ⟨h1, h2⟩ i hi j hj hij
        rcases mem_insert.mp hi with rfl | hi' <;> rcases mem_insert.mp hj with rfl | hj'
        · exact absurd rfl hij
        · exact hR _ _ (h2 j hj')
        · exact h2 i hi'
        · exact h1 i hi' j hj' hij
    rw [prod_insert hvI]
    by_cases h1 : IndepG R I <;> by_cases h2 : ∀ u ∈ I, R u v <;> simp [hpc, h1, h2]
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, sum_powerset_ite_forall]
  unfold copG
  ring

theorem ZG_erase (hR : ∀ i j, R i j → R j i) {v : κ} {W : Finset κ} (hv : v ∈ W) (t : ℝ) :
    ZG R q W t = ZG R q (W.erase v) t - t * q v * ZG R q (copG R v (W.erase v)) t := by
  conv_lhs => rw [← Finset.insert_erase hv]
  exact ZG_insert hR (Finset.notMem_erase v W) t

theorem continuous_ZG (W : Finset κ) : Continuous (ZG R q W) := by
  unfold ZG
  refine continuous_finsetSum _ fun I _ => ?_
  split_ifs
  · exact continuous_finsetProd _ fun i _ => (continuous_id.mul continuous_const).neg
  · exact continuous_const

theorem ZG_zero (hR : ∀ i j, R i j → R j i) (W : Finset κ) : ZG R q W 0 = 1 := by
  induction W using Finset.strongInduction with
  | H W ih =>
    rcases W.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact ZG_empty 0
    · rw [ZG_erase hR hv, ih _ (Finset.erase_ssubset hv)]; simp

theorem ZG_anti_of_nonneg (hR : ∀ i j, R i j → R j i) {V : Finset κ} (hq : ∀ v ∈ V, 0 ≤ q v) {t : ℝ}
    (ht : 0 ≤ t) (hnn : ∀ W ⊆ V, 0 ≤ ZG R q W t) : ∀ X ⊆ V, ∀ Y ⊆ X, ZG R q X t ≤ ZG R q Y t := by
  intro X
  induction X using Finset.strongInduction with
  | H X ih =>
    intro hXV Y hYX
    by_cases hXY : X = Y
    · rw [hXY]
    obtain ⟨v, hvX, hvY⟩ : ∃ v ∈ X, v ∉ Y := by
      by_contra h; push Not at h; exact hXY (Finset.Subset.antisymm (fun x hx => h x hx) hYX)
    have hsub : X.erase v ⊆ V := (Finset.erase_subset _ _).trans hXV
    have h1 := ih (X.erase v) (Finset.erase_ssubset hvX) hsub Y (fun y hy =>
      Finset.mem_erase.mpr ⟨fun e => hvY (e ▸ hy), hYX hy⟩)
    have h2 : 0 ≤ ZG R q (copG R v (X.erase v)) t := hnn _ ((copG_subset _ _).trans hsub)
    rw [ZG_erase hR hvX]
    have : 0 ≤ t * q v * ZG R q (copG R v (X.erase v)) t :=
      mul_nonneg (mul_nonneg ht (hq v (hXV hvX))) h2
    linarith

/-- **The `λ`-path form:** if `ZG V t > 0` for all `t ∈ [0, 1]` (and `q ≥ 0` on `V`), then `ZG W t > 0` for all
`W ⊆ V`, `t ∈ [0, 1]`. -/
theorem ZG_pos_of_path (hR : ∀ i j, R i j → R j i) {V : Finset κ} (hq : ∀ v ∈ V, 0 ≤ q v)
    (hV : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ZG R q V t) :
    ∀ W ⊆ V, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ZG R q W t := by
  by_contra hcon
  push Not at hcon
  set S : Set ℝ := Set.Icc 0 1 ∩ ⋃ W ∈ V.powerset, {t | ZG R q W t ≤ 0} with hS
  have hSne : S.Nonempty := by
    obtain ⟨W, hW, t, ht, hle⟩ := hcon
    exact ⟨t, ht, Set.mem_biUnion (mem_powerset.mpr hW) hle⟩
  have hSbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  have hSclosed : IsClosed S :=
    isClosed_Icc.inter (isClosed_biUnion_finset fun W _ => isClosed_le (continuous_ZG W) continuous_const)
  set t0 := sInf S
  have ht0 : t0 ∈ S := hSclosed.csInf_mem hSne hSbdd
  obtain ⟨⟨ht00, ht01⟩, hU⟩ := ht0
  obtain ⟨W1, hW1, hW1t⟩ := Set.mem_iUnion₂.mp hU
  have hbelow : ∀ W ⊆ V, ∀ t, 0 ≤ t → t < t0 → 0 < ZG R q W t := by
    intro W hW t ht htt
    by_contra hle
    push Not at hle
    have : t ∈ S := ⟨⟨ht, by linarith⟩, Set.mem_biUnion (mem_powerset.mpr hW) hle⟩
    exact absurd (csInf_le hSbdd this) (not_le.mpr htt)
  have hnn : ∀ W ⊆ V, 0 ≤ ZG R q W t0 := by
    intro W hW
    rcases eq_or_lt_of_le ht00 with h0 | hpos
    · rw [← h0, ZG_zero hR]; norm_num
    · have hev : ∀ᶠ t in nhdsWithin t0 (Set.Iio t0), 0 ≤ ZG R q W t := by
        filter_upwards [Ioo_mem_nhdsLT hpos] with t ht
        exact (hbelow W hW t ht.1.le ht.2).le
      exact ge_of_tendsto ((continuous_ZG W).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
  have := ZG_anti_of_nonneg hR hq ht00 hnn V (subset_refl _) W1 (mem_powerset.mp hW1)
  have := hV t0 ⟨ht00, ht01⟩
  simp only [Set.mem_ofPred_eq] at hW1t
  linarith

/-! ## Shearer's induction on a finite set -/

variable (Ω : Finset ℕ) (E : κ → ℕ → Prop) [∀ v, DecidablePred (E v)]

/-- `x` is in no event of `W`. -/
def AvG (W : Finset κ) (x : ℕ) : Prop := ∀ v ∈ W, ¬ E v x

instance (W : Finset κ) : DecidablePred (AvG E W) := fun x => by unfold AvG; infer_instance

/-- `#B_W`. -/
def cntG (W : Finset κ) : ℕ := (Ω.filter (AvG E W)).card

variable {Ω E}

theorem cntG_empty : cntG Ω E ∅ = Ω.card := by
  unfold cntG
  rw [Finset.filter_true_of_mem fun x _ v hv => absurd hv (Finset.notMem_empty v)]

theorem cntG_insert (v : κ) (W : Finset κ) :
    cntG Ω E (insert v W) + (Ω.filter (fun x => E v x ∧ AvG E W x)).card = cntG Ω E W := by
  unfold cntG
  rw [← Finset.card_filter_add_card_filter_not (s := Ω.filter (AvG E W)) (fun x => E v x),
    Finset.filter_filter, Finset.filter_filter, Nat.add_comm]
  congr 2
  · apply Finset.filter_congr
    intro x _
    tauto
  · apply Finset.filter_congr
    intro x _
    unfold AvG
    rw [Finset.forall_mem_insert]
    tauto

/-- The independence hypothesis: `#(E_v ∩ B_T) ≤ q_v · #B_T` for every `T ⊆ V` compatible with `v`. -/
def IndHyp (R : κ → κ → Prop) (q : κ → ℝ) (Ω : Finset ℕ) (E : κ → ℕ → Prop) [∀ v, DecidablePred (E v)]
    (V : Finset κ) : Prop :=
  ∀ v ∈ V, ∀ T ⊆ V, (∀ u ∈ T, R u v) →
    ((Ω.filter (fun x => E v x ∧ AvG E T x)).card : ℝ) ≤ q v * cntG Ω E T

theorem shearerG_step {V X : Finset κ} {v : κ} (hq : ∀ v ∈ V, 0 ≤ q v) (hind : IndHyp R q Ω E V)
    (hZ : ∀ W ⊆ V, 0 < ZG R q W 1) (hR : ∀ i j, R i j → R j i) (hXV : X ⊆ V) (hv : v ∈ X)
    (ih : 0 < (cntG Ω E (X.erase v) : ℝ) ∧ ∀ Y ⊆ X.erase v,
      ZG R q (X.erase v) 1 * (cntG Ω E Y : ℝ) ≤ (cntG Ω E (X.erase v) : ℝ) * ZG R q Y 1) :
    ZG R q X 1 * (cntG Ω E (X.erase v) : ℝ) ≤ (cntG Ω E X : ℝ) * ZG R q (X.erase v) 1 ∧
      0 < (cntG Ω E X : ℝ) := by
  set X' := X.erase v
  have hX'V : X' ⊆ V := (Finset.erase_subset _ _).trans hXV
  obtain ⟨hpos', hrat'⟩ := ih
  set C := copG R v X'
  have hCX' : C ⊆ X' := copG_subset _ _
  have hC := hrat' C hCX'
  have hZX' := hZ X' hX'V
  have hZX := hZ X hXV
  have hqv : 0 ≤ q v := hq v (hXV hv)
  have hins := cntG_insert (Ω := Ω) (E := E) v X'
  rw [Finset.insert_erase hv] at hins
  have hmono : (Ω.filter (fun x => E v x ∧ AvG E X' x)).card ≤ (Ω.filter (fun x => E v x ∧ AvG E C x)).card := by
    apply Finset.card_le_card
    intro x
    simp only [mem_filter]
    exact fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun i hi => h3 i (hCX' hi)⟩
  have hindC := hind v (hXV hv) C (hCX'.trans hX'V) (fun u hu => (Finset.mem_filter.mp hu).2)
  set cX := (cntG Ω E X : ℝ)
  set cX' := (cntG Ω E X' : ℝ)
  set cC := (cntG Ω E C : ℝ)
  set k := ((Ω.filter (fun x => E v x ∧ AvG E X' x)).card : ℝ)
  set kC := ((Ω.filter (fun x => E v x ∧ AvG E C x)).card : ℝ)
  have e1 : cX + k = cX' := by simp only [cX, k, cX']; exact_mod_cast hins
  have e2 : k ≤ kC := Nat.cast_le.mpr hmono
  have hrec : ZG R q X 1 = ZG R q X' 1 - 1 * q v * ZG R q C 1 := ZG_erase hR hv 1
  have h2 : cC * ZG R q X' 1 ≤ cX' * ZG R q C 1 := by linarith [hC]
  have h3 : cX * ZG R q X' 1 ≥ (cX' - q v * cC) * ZG R q X' 1 :=
    mul_le_mul_of_nonneg_right (by linarith) hZX'.le
  have h5 : q v * (cC * ZG R q X' 1) ≤ q v * (cX' * ZG R q C 1) := mul_le_mul_of_nonneg_left h2 hqv
  have step : ZG R q X 1 * cX' ≤ cX * ZG R q X' 1 := by
    rw [hrec]; nlinarith
  refine ⟨step, ?_⟩
  by_contra hn
  push Not at hn
  have : cX * ZG R q X' 1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn hZX'.le
  have : 0 < ZG R q X 1 * cX' := mul_pos hZX hpos'
  linarith

theorem shearerG_ratio (hR : ∀ i j, R i j → R j i) {V : Finset κ} (hq : ∀ v ∈ V, 0 ≤ q v)
    (hind : IndHyp R q Ω E V) (hΩ : 0 < Ω.card) (hZ : ∀ W ⊆ V, 0 < ZG R q W 1) :
    ∀ X ⊆ V, 0 < (cntG Ω E X : ℝ) ∧
      ∀ Y ⊆ X, ZG R q X 1 * (cntG Ω E Y : ℝ) ≤ (cntG Ω E X : ℝ) * ZG R q Y 1 := by
  intro X
  induction X using Finset.strongInduction with
  | H X ih =>
    intro hXV
    rcases X.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · refine ⟨by rw [cntG_empty]; exact_mod_cast hΩ, fun Y hY => ?_⟩
      rw [Finset.subset_empty.mp hY, mul_comm]
    have hIH : ∀ w ∈ X, 0 < (cntG Ω E (X.erase w) : ℝ) ∧ ∀ Y ⊆ X.erase w,
        ZG R q (X.erase w) 1 * (cntG Ω E Y : ℝ) ≤ (cntG Ω E (X.erase w) : ℝ) * ZG R q Y 1 :=
      fun w hw => ih (X.erase w) (Finset.erase_ssubset hw) ((Finset.erase_subset _ _).trans hXV)
    refine ⟨(shearerG_step hq hind hZ hR hXV hv (hIH v hv)).2, fun Y hY => ?_⟩
    by_cases hXY : X = Y
    · rw [hXY, mul_comm]
    obtain ⟨w, hwX, hwY⟩ : ∃ w ∈ X, w ∉ Y := by
      by_contra h; push Not at h; exact hXY (Finset.Subset.antisymm (fun x hx => h x hx) hY)
    have hYX' : Y ⊆ X.erase w := fun y hy => Finset.mem_erase.mpr ⟨fun e => hwY (e ▸ hy), hY hy⟩
    obtain ⟨step, -⟩ := shearerG_step hq hind hZ hR hXV hwX (hIH w hwX)
    have hY' := (hIH w hwX).2 Y hYX'
    have hZX := hZ X hXV
    have hZX' := hZ (X.erase w) ((Finset.erase_subset _ _).trans hXV)
    have hZY := hZ Y (hYX'.trans ((Finset.erase_subset _ _).trans hXV))
    have a1 : ZG R q X 1 * ((cntG Ω E Y : ℝ) * ZG R q (X.erase w) 1) ≤
        ZG R q X 1 * ((cntG Ω E (X.erase w) : ℝ) * ZG R q Y 1) :=
      mul_le_mul_of_nonneg_left (by linarith [hY']) hZX.le
    have a2 : ZG R q X 1 * (cntG Ω E (X.erase w) : ℝ) * ZG R q Y 1 ≤
        (cntG Ω E X : ℝ) * ZG R q (X.erase w) 1 * ZG R q Y 1 := mul_le_mul_of_nonneg_right step hZY.le
    have : ZG R q X 1 * (cntG Ω E Y : ℝ) * ZG R q (X.erase w) 1 ≤
        (cntG Ω E X : ℝ) * ZG R q Y 1 * ZG R q (X.erase w) 1 := by
      have e1 : ZG R q X 1 * (cntG Ω E Y : ℝ) * ZG R q (X.erase w) 1 =
          ZG R q X 1 * ((cntG Ω E Y : ℝ) * ZG R q (X.erase w) 1) := by ring
      have e2 : ZG R q X 1 * ((cntG Ω E (X.erase w) : ℝ) * ZG R q Y 1) =
          ZG R q X 1 * (cntG Ω E (X.erase w) : ℝ) * ZG R q Y 1 := by ring
      have e3 : (cntG Ω E X : ℝ) * ZG R q (X.erase w) 1 * ZG R q Y 1 =
          (cntG Ω E X : ℝ) * ZG R q Y 1 * ZG R q (X.erase w) 1 := by ring
      linarith
    exact le_of_mul_le_mul_right this hZX'

/-- **Shearer's lemma (counting form, `P ≤ q`).** -/
theorem shearerG (hR : ∀ i j, R i j → R j i) {V : Finset κ} (hq : ∀ v ∈ V, 0 ≤ q v)
    (hind : IndHyp R q Ω E V) (hΩ : 0 < Ω.card) (hZ : ∀ W ⊆ V, 0 < ZG R q W 1) :
    (Ω.card : ℝ) * ZG R q V 1 ≤ cntG Ω E V := by
  have := (shearerG_ratio hR hq hind hΩ hZ V (subset_refl _)).2 ∅ (Finset.empty_subset _)
  rw [cntG_empty, ZG_empty] at this
  linarith

/-- **Path form:** `ZG V > 0` on `[0, 1]` gives a point of `Ω` in no event. -/
theorem exists_avoid_of_path (hR : ∀ i j, R i j → R j i) {V : Finset κ} (hq : ∀ v ∈ V, 0 ≤ q v)
    (hind : IndHyp R q Ω E V) (hΩ : 0 < Ω.card) (hV : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ZG R q V t) :
    ∃ x ∈ Ω, AvG E V x := by
  have h := shearerG hR hq hind hΩ fun W hW => ZG_pos_of_path hR hq hV W hW 1 ⟨zero_le_one, le_rfl⟩
  have hp : (0 : ℝ) < Ω.card * ZG R q V 1 := mul_pos (by exact_mod_cast hΩ) (hV 1 ⟨zero_le_one, le_rfl⟩)
  have : 0 < cntG Ω E V := by exact_mod_cast hp.trans_le h
  obtain ⟨x, hx⟩ := Finset.card_pos.mp this
  exact ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩

end

end Erdos7
