import Erdos7.SlabZ

/-!
# Theorem D, the abstract part: the Shearer region, Lemma L and the leaf rule (T) (Brief 147)

Following §1.1–1.3 of `claude/reports/fable-breakthrough.md`. Vertices are index sets `B : Finset ℕ`, two being
compatible iff disjoint (`DisjR`), with real weights `w B` (blocks divided by `∏_{i∈B} q_i`). For a finite vertex
set `V` (in the application: all nonempty subsets of the coordinates) the **Shearer region** is

  `InSR V w :⇔ ∀ W ⊆ V, 0 < Z_W(w)`,   `Z_W = ZG DisjR w W 1`.

With `cop B W = {C ∈ W : C ∩ B = ∅}` (`copG DisjR B W`) one has, for `B ∈ W`,
`Z_W = Z_{W∖B} − w_B · Z_{cop B (W∖B)}` and neither term on the right depends on `w_B` (`ZG_split`, `ZG_congr_gen`).

* `InSR_update_le` (**R1**, one coordinate): lowering one weight keeps `w` in the region and does not decrease any
  `Z_W`.
* `InSR_mono` (**M**): if `u ≤ β` pointwise and `β ∈ SR`, then `u ∈ SR` and `Z_W(β) ≤ Z_W(u)` for all `W ⊆ V`.
* `InSR_of_path` (**R3**) and `InSR_update_step` (**R4**, one step): raising one weight keeps `w` in the region as
  soon as `Z_V > 0` at the new point (`Z_V` is affine in that weight).
* `lemmaL` (**Lemma L**, tangent lemma): `u ∈ SR`, additions `x_j ≥ 0` on `B_j ∈ V`; if
  `Z_V(u) − Σ_j x_j · Z_{cop B_j (V∖B_j)}(u) > 0` then `u + Σ_j x_j e_{B_j} ∈ SR`.
* `leafT_sound` (**leaf rule (T)**): two points `a¹, a² ∈ SR`, a list `U` of undecided additions and weights
  `θ₁, θ₂ ≥ 0` with `Σ_U x · max(θ₁ G¹_B, θ₂ G²_B) < θ₁ F¹ + θ₂ F²`; then for every split of `U` into `U¹ ++ U²` one of
  `a¹ + U¹`, `a² + U²` is in the region.
-/

namespace Erdos7

open Finset

noncomputable section

set_option linter.unusedSectionVars false

/-- The Shearer region on the vertex set `V`. -/
def InSR (V : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) : Prop := ∀ W ⊆ V, 0 < ZG DisjR w W 1

/-- `Z_{cop B (V∖B)}`: the derivative `−∂Z_V/∂w_B`. -/
def dZ (V : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) (B : Finset ℕ) : ℝ := ZG DisjR w (copG DisjR B (V.erase B)) 1

/-- `ZG` only depends on the weights of the vertices in `W`. -/
theorem ZG_congr_gen {κ : Type*} [DecidableEq κ] {R : κ → κ → Prop} [DecidableRel R] {q q' : κ → ℝ} {W : Finset κ}
    (h : ∀ v ∈ W, q v = q' v) (t : ℝ) : ZG R q W t = ZG R q' W t := by
  unfold ZG
  refine sum_congr rfl fun I hI => ?_
  split_ifs
  · exact prod_congr rfl fun i hi => by rw [h i (mem_powerset.mp hI hi)]
  · rfl

theorem ZG_split (w : Finset ℕ → ℝ) {W : Finset (Finset ℕ)} {B : Finset ℕ} (hB : B ∈ W) :
    ZG DisjR w W 1 = ZG DisjR w (W.erase B) 1 - w B * ZG DisjR w (copG DisjR B (W.erase B)) 1 := by
  rw [ZG_erase disjR_symm hB 1, one_mul]

theorem notMem_copG_erase (B : Finset ℕ) (W : Finset (Finset ℕ)) : B ∉ copG DisjR B (W.erase B) :=
  fun h => notMem_erase B W (copG_subset _ _ h)

/-- Updating the weight of `B ∉ W` does not change `Z_W`. -/
theorem ZG_update_notMem (w : Finset ℕ → ℝ) {W : Finset (Finset ℕ)} {B : Finset ℕ} (hB : B ∉ W) (x : ℝ) :
    ZG DisjR (Function.update w B x) W 1 = ZG DisjR w W 1 :=
  ZG_congr_gen (fun v hv => Function.update_of_ne (by rintro rfl; exact hB hv) _ _) 1

/-- **(A1)**: `Z_W` is affine in `w_B`. -/
theorem ZG_update_mem (w : Finset ℕ → ℝ) {W : Finset (Finset ℕ)} {B : Finset ℕ} (hB : B ∈ W) (x : ℝ) :
    ZG DisjR (Function.update w B x) W 1 =
      ZG DisjR w (W.erase B) 1 - x * ZG DisjR w (copG DisjR B (W.erase B)) 1 := by
  rw [ZG_split _ hB, Function.update_self, ZG_update_notMem _ (notMem_erase B W),
    ZG_update_notMem _ (notMem_copG_erase B W)]

theorem copG_erase_subset (B : Finset ℕ) (W : Finset (Finset ℕ)) : copG DisjR B (W.erase B) ⊆ W :=
  (copG_subset _ _).trans (erase_subset _ _)

/-- **(R1)** for one coordinate. -/
theorem InSR_update_le {V : Finset (Finset ℕ)} {w : Finset ℕ → ℝ} (hw : InSR V w) (B : Finset ℕ) {x : ℝ}
    (hx : x ≤ w B) :
    InSR V (Function.update w B x) ∧ ∀ W ⊆ V, ZG DisjR w W 1 ≤ ZG DisjR (Function.update w B x) W 1 := by
  have key : ∀ W ⊆ V, ZG DisjR w W 1 ≤ ZG DisjR (Function.update w B x) W 1 := by
    intro W hW
    by_cases hB : B ∈ W
    · rw [ZG_update_mem _ hB, ZG_split w hB]
      have hC := hw _ ((copG_erase_subset B W).trans hW)
      nlinarith
    · rw [ZG_update_notMem _ hB]
  exact ⟨fun W hW => (hw W hW).trans_le (key W hW), key⟩

/-- **(M)** and **(R1)**: below a point of the region, every `Z_W` is at least as large. -/
theorem InSR_mono {V : Finset (Finset ℕ)} :
    ∀ (D : Finset (Finset ℕ)) (u β : Finset ℕ → ℝ), (∀ v ∉ D, u v = β v) → (∀ v, u v ≤ β v) → InSR V β →
      InSR V u ∧ ∀ W ⊆ V, ZG DisjR β W 1 ≤ ZG DisjR u W 1 := by
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro u β h _ hβ
    have : u = β := funext fun v => h v (notMem_empty v)
    subst this
    exact ⟨hβ, fun _ _ => le_rfl⟩
  | insert B D hBD ih =>
    intro u β h hle hβ
    set γ := Function.update β B (u B)
    obtain ⟨hγ, hγle⟩ := InSR_update_le hβ B (hle B)
    have h1 : ∀ v ∉ D, u v = γ v := by
      intro v hv
      by_cases hvB : v = B
      · subst hvB; simp [γ]
      · simp only [γ, Function.update_of_ne hvB]
        exact h v (by simp [hvB, hv])
    have h2 : ∀ v, u v ≤ γ v := by
      intro v
      by_cases hvB : v = B
      · subst hvB; simp [γ]
      · simp only [γ, Function.update_of_ne hvB]; exact hle v
    obtain ⟨hu, hule⟩ := ih u γ h1 h2 hγ
    exact ⟨hu, fun W hW => (hγle W hW).trans (hule W hW)⟩

/-- `M` with the finite set of differing coordinates chosen automatically: only the coordinates in `V` matter. -/
theorem InSR_of_le {V : Finset (Finset ℕ)} {u β : Finset ℕ → ℝ} (hle : ∀ v ∈ V, u v ≤ β v) (hβ : InSR V β) :
    InSR V u ∧ ∀ W ⊆ V, ZG DisjR β W 1 ≤ ZG DisjR u W 1 := by
  classical
  set u' : Finset ℕ → ℝ := fun v => if v ∈ V then u v else β v
  obtain ⟨h1, h2⟩ := InSR_mono (V := V) V u' β (fun v hv => by simp [u', hv])
    (fun v => by by_cases hv : v ∈ V <;> simp [u', hv, hle]) hβ
  have e : ∀ W ⊆ V, ZG DisjR u' W 1 = ZG DisjR u W 1 :=
    fun W hW => ZG_congr_gen (fun v hv => by simp [u', hW hv]) 1
  exact ⟨fun W hW => (e W hW) ▸ h1 W hW, fun W hW => (e W hW) ▸ h2 W hW⟩

/-! ## The path lemma (R3) and one incremental step (R4) -/

theorem continuous_ZG_path {g : ℝ → Finset ℕ → ℝ} (hg : ∀ v, Continuous fun s => g s v) (W : Finset (Finset ℕ)) :
    Continuous fun s => ZG DisjR (g s) W 1 := by
  unfold ZG
  refine continuous_finsetSum _ fun I _ => ?_
  split_ifs
  · exact continuous_finsetProd _ fun i _ => (continuous_const.mul (hg i)).neg
  · exact continuous_const

/-- **(R3)** If `g 0 ∈ SR`, the weights stay nonnegative and `Z_V(g s) > 0` on `[0, 1]`, then `g 1 ∈ SR`. -/
theorem InSR_of_path {V : Finset (Finset ℕ)} {g : ℝ → Finset ℕ → ℝ} (hg : ∀ v, Continuous fun s => g s v)
    (hnn : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ V, 0 ≤ g s v) (h0 : InSR V (g 0))
    (hV : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < ZG DisjR (g s) V 1) : InSR V (g 1) := by
  by_contra hcon
  unfold InSR at hcon
  push Not at hcon
  set S : Set ℝ := Set.Icc 0 1 ∩ ⋃ W ∈ V.powerset, {s | ZG DisjR (g s) W 1 ≤ 0} with hS
  have hSne : S.Nonempty := by
    obtain ⟨W, hW, hle⟩ := hcon
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, Set.mem_biUnion (mem_powerset.mpr hW) hle⟩
  have hSbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  have hSclosed : IsClosed S :=
    isClosed_Icc.inter (isClosed_biUnion_finset fun W _ => isClosed_le (continuous_ZG_path hg W) continuous_const)
  set t0 := sInf S
  have ht0 : t0 ∈ S := hSclosed.csInf_mem hSne hSbdd
  obtain ⟨⟨ht00, ht01⟩, hU⟩ := ht0
  obtain ⟨W1, hW1, hW1t⟩ := Set.mem_iUnion₂.mp hU
  have hbelow : ∀ W ⊆ V, ∀ t, 0 ≤ t → t < t0 → 0 < ZG DisjR (g t) W 1 := by
    intro W hW t ht htt
    by_contra hle
    push Not at hle
    have : t ∈ S := ⟨⟨ht, by linarith⟩, Set.mem_biUnion (mem_powerset.mpr hW) hle⟩
    exact absurd (csInf_le hSbdd this) (not_le.mpr htt)
  have hnn' : ∀ W ⊆ V, 0 ≤ ZG DisjR (g t0) W 1 := by
    intro W hW
    rcases eq_or_lt_of_le ht00 with h0' | hpos
    · rw [← h0']; exact (h0 W hW).le
    · have hev : ∀ᶠ t in nhdsWithin t0 (Set.Iio t0), 0 ≤ ZG DisjR (g t) W 1 := by
        filter_upwards [Ioo_mem_nhdsLT hpos] with t ht
        exact (hbelow W hW t ht.1.le ht.2).le
      exact ge_of_tendsto ((continuous_ZG_path hg W).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
  have := ZG_anti_of_nonneg disjR_symm (hnn t0 ⟨ht00, ht01⟩) zero_le_one hnn' V (subset_refl _) W1
    (mem_powerset.mp hW1)
  have := hV t0 ⟨ht00, ht01⟩
  simp only [Set.mem_ofPred_eq] at hW1t
  linarith

/-- **(R4), one step**: raise `w_B` to `x ≥ w_B`; if `Z_V > 0` at the new point it is in the region. -/
theorem InSR_update_step {V : Finset (Finset ℕ)} {w : Finset ℕ → ℝ} (hw : InSR V w)
    (hnn : ∀ v ∈ V, 0 ≤ w v) {B : Finset ℕ} {x : ℝ} (hx : w B ≤ x)
    (hF : 0 < ZG DisjR (Function.update w B x) V 1) : InSR V (Function.update w B x) := by
  by_cases hBV : B ∈ V
  swap
  · intro W hW
    rw [ZG_update_notMem _ (fun h => hBV (hW h))]
    exact hw W hW
  set g : ℝ → Finset ℕ → ℝ := fun s => Function.update w B (w B + s * (x - w B))
  have hg1 : g 1 = Function.update w B x := by simp [g]
  have hg0 : g 0 = w := by simp [g]
  rw [← hg1]
  refine InSR_of_path (g := g) (fun v => ?_) (fun s hs v hv => ?_) (hg0 ▸ hw) (fun s hs => ?_)
  · by_cases hvB : v = B
    · subst hvB; simp only [g, Function.update_self]; fun_prop
    · simp only [g, Function.update_of_ne hvB]; exact continuous_const
  · by_cases hvB : v = B
    · subst hvB; simp only [g, Function.update_self]
      have := hnn v hv; nlinarith [hs.1, hs.2]
    · simp only [g, Function.update_of_ne hvB]; exact hnn v hv
  · simp only [g]
    rw [ZG_update_mem _ hBV]
    have h0 := hw V (subset_refl _)
    rw [ZG_split w hBV] at h0
    rw [ZG_update_mem _ hBV] at hF
    set A := ZG DisjR w (V.erase B) 1
    set C := ZG DisjR w (copG DisjR B (V.erase B)) 1
    have e : A - (w B + s * (x - w B)) * C = (1 - s) * (A - w B * C) + s * (A - x * C) := by ring
    rw [e]
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h]; linarith
    · have := mul_pos h hF
      have := mul_nonneg (sub_nonneg.mpr hs.2) h0.le
      linarith

/-! ## Lemma L -/

/-- Add `x` to the weight of `B`. -/
def addW (w : Finset ℕ → ℝ) (B : Finset ℕ) (x : ℝ) : Finset ℕ → ℝ := Function.update w B (w B + x)

/-- Add a list of `(B, x)`. -/
def addAll (w : Finset ℕ → ℝ) (L : List (Finset ℕ × ℝ)) : Finset ℕ → ℝ :=
  L.foldl (fun w p => addW w p.1 p.2) w

/-- `Σ x_j · dZ(B_j)` at `u`. -/
def tanSum (V : Finset (Finset ℕ)) (u : Finset ℕ → ℝ) (L : List (Finset ℕ × ℝ)) : ℝ :=
  (L.map fun p => p.2 * dZ V u p.1).sum

theorem dZ_pos {V : Finset (Finset ℕ)} {u : Finset ℕ → ℝ} (hu : InSR V u) (B : Finset ℕ) : 0 < dZ V u B :=
  hu _ ((copG_subset _ _).trans (erase_subset _ _))

theorem tanSum_nonneg {V : Finset (Finset ℕ)} {u : Finset ℕ → ℝ} (hu : InSR V u) :
    ∀ L : List (Finset ℕ × ℝ), (∀ p ∈ L, 0 ≤ p.2) → 0 ≤ tanSum V u L
  | [], _ => by simp [tanSum]
  | p :: L, h => by
    have h1 := tanSum_nonneg hu L fun q hq => h q (List.mem_cons_of_mem _ hq)
    have h2 := mul_nonneg (h p (List.mem_cons_self ..)) (dZ_pos hu p.1).le
    simp only [tanSum, List.map_cons, List.sum_cons] at h1 ⊢
    linarith

theorem lemmaL_gen {V : Finset (Finset ℕ)} {u : Finset ℕ → ℝ} (hu : InSR V u) :
    ∀ (L : List (Finset ℕ × ℝ)) (α : Finset ℕ → ℝ) (L0 : ℝ), (∀ p ∈ L, 0 ≤ p.2) → InSR V α →
      (∀ v ∈ V, 0 ≤ α v) → (∀ v ∈ V, u v ≤ α v) → L0 ≤ ZG DisjR α V 1 → 0 < L0 - tanSum V u L →
      InSR V (addAll α L) ∧ L0 - tanSum V u L ≤ ZG DisjR (addAll α L) V 1
  | [], α, L0, _, hα, _, _, hL0, _ => by simpa [addAll, tanSum] using ⟨hα, hL0⟩
  | (B, x) :: L, α, L0, hx, hα, hαnn, huα, hL0, hpos => by
    have hx0 : 0 ≤ x := hx (B, x) (List.mem_cons_self ..)
    have hxL : ∀ p ∈ L, 0 ≤ p.2 := fun p hp => hx p (List.mem_cons_of_mem _ hp)
    have hrest := tanSum_nonneg hu L hxL
    have hts : tanSum V u ((B, x) :: L) = x * dZ V u B + tanSum V u L := by simp [tanSum]
    rw [hts] at hpos
    set α' := addW α B x
    -- the new value of `Z_V`
    have hF : L0 - x * dZ V u B ≤ ZG DisjR α' V 1 := by
      by_cases hBV : B ∈ V
      · have hM := (InSR_of_le huα hα).2 _ (copG_erase_subset B V)
        have e1 : ZG DisjR α' V 1 = ZG DisjR α V 1 - x * ZG DisjR α (copG DisjR B (V.erase B)) 1 := by
          simp only [α', addW]
          rw [ZG_update_mem _ hBV, ZG_split α hBV]; ring
        rw [e1]
        have := mul_le_mul_of_nonneg_left hM hx0
        unfold dZ
        linarith
      · simp only [α', addW]
        rw [ZG_update_notMem _ hBV]
        have := mul_nonneg hx0 (dZ_pos hu B).le
        linarith
    have hα' : InSR V α' :=
      InSR_update_step hα hαnn (by linarith) (lt_of_lt_of_le (by linarith) hF)
    have hα'nn : ∀ v ∈ V, 0 ≤ α' v := by
      intro v hv
      by_cases hvB : v = B
      · subst hvB; simp only [α', addW, Function.update_self]; linarith [hαnn v hv]
      · simp only [α', addW, Function.update_of_ne hvB]; exact hαnn v hv
    have huα' : ∀ v ∈ V, u v ≤ α' v := by
      intro v hv
      by_cases hvB : v = B
      · subst hvB; simp only [α', addW, Function.update_self]; linarith [huα v hv]
      · simp only [α', addW, Function.update_of_ne hvB]; exact huα v hv
    have := lemmaL_gen hu L α' (L0 - x * dZ V u B) hxL hα' hα'nn huα' hF (by linarith)
    simp only [addAll, List.foldl_cons] at this ⊢
    refine ⟨this.1, ?_⟩
    have e : L0 - (x * dZ V u B + tanSum V u L) = L0 - x * dZ V u B - tanSum V u L := by ring
    rw [hts, e]; exact this.2

/-- **Lemma L** (tangent lemma). -/
theorem lemmaL {V : Finset (Finset ℕ)} {u : Finset ℕ → ℝ} (hu : InSR V u) (hunn : ∀ v ∈ V, 0 ≤ u v)
    (L : List (Finset ℕ × ℝ)) (hx : ∀ p ∈ L, 0 ≤ p.2) (hpos : 0 < ZG DisjR u V 1 - tanSum V u L) :
    InSR V (addAll u L) ∧ ZG DisjR u V 1 - tanSum V u L ≤ ZG DisjR (addAll u L) V 1 :=
  lemmaL_gen hu L u _ hx hu hunn (fun _ _ => le_rfl) le_rfl hpos

/-- Contrapositive form: if `u + L` leaves the region, `Z_V(u) ≤ Σ x_j dZ_{B_j}(u)`. -/
theorem le_tanSum_of_not_InSR {V : Finset (Finset ℕ)} {u : Finset ℕ → ℝ} (hu : InSR V u)
    (hunn : ∀ v ∈ V, 0 ≤ u v) (L : List (Finset ℕ × ℝ)) (hx : ∀ p ∈ L, 0 ≤ p.2) (hL : ¬ InSR V (addAll u L)) :
    ZG DisjR u V 1 ≤ tanSum V u L := by
  by_contra h
  exact hL (lemmaL hu hunn L hx (by linarith)).1

/-! ## The leaf rule (T) -/

/-- The left side of (T): `Σ_U x · max(θ₁ G¹_B, θ₂ G²_B)`. -/
def leafSum (V : Finset (Finset ℕ)) (a1 a2 : Finset ℕ → ℝ) (θ1 θ2 : ℝ) (U : List (Finset ℕ × ℝ)) : ℝ :=
  (U.map fun p => p.2 * max (θ1 * dZ V a1 p.1) (θ2 * dZ V a2 p.1)).sum

theorem leafSum_perm (V : Finset (Finset ℕ)) (a1 a2 : Finset ℕ → ℝ) (θ1 θ2 : ℝ) {U U' : List (Finset ℕ × ℝ)}
    (h : U.Perm U') : leafSum V a1 a2 θ1 θ2 U = leafSum V a1 a2 θ1 θ2 U' :=
  (h.map _).sum_eq

theorem leafSum_append (V : Finset (Finset ℕ)) (a1 a2 : Finset ℕ → ℝ) (θ1 θ2 : ℝ) (U1 U2 : List (Finset ℕ × ℝ)) :
    leafSum V a1 a2 θ1 θ2 (U1 ++ U2) = leafSum V a1 a2 θ1 θ2 U1 + leafSum V a1 a2 θ1 θ2 U2 := by
  simp [leafSum]

theorem tanSum_le_leafSum_left {V : Finset (Finset ℕ)} {a1 a2 : Finset ℕ → ℝ} {θ1 θ2 : ℝ} (hθ1 : 0 ≤ θ1) :
    ∀ U : List (Finset ℕ × ℝ), (∀ p ∈ U, 0 ≤ p.2) → θ1 * tanSum V a1 U ≤ leafSum V a1 a2 θ1 θ2 U
  | [], _ => by simp [tanSum, leafSum]
  | p :: U, h => by
    have ih := tanSum_le_leafSum_left (V := V) (a1 := a1) (a2 := a2) (θ2 := θ2) hθ1 U fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp := h p (List.mem_cons_self ..)
    have := mul_le_mul_of_nonneg_left (le_max_left (θ1 * dZ V a1 p.1) (θ2 * dZ V a2 p.1)) hp
    simp only [tanSum, leafSum, List.map_cons, List.sum_cons] at ih ⊢
    nlinarith

theorem tanSum_le_leafSum_right {V : Finset (Finset ℕ)} {a1 a2 : Finset ℕ → ℝ} {θ1 θ2 : ℝ} (hθ2 : 0 ≤ θ2) :
    ∀ U : List (Finset ℕ × ℝ), (∀ p ∈ U, 0 ≤ p.2) → θ2 * tanSum V a2 U ≤ leafSum V a1 a2 θ1 θ2 U
  | [], _ => by simp [tanSum, leafSum]
  | p :: U, h => by
    have ih := tanSum_le_leafSum_right (V := V) (a1 := a1) (a2 := a2) (θ1 := θ1) hθ2 U fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp := h p (List.mem_cons_self ..)
    have := mul_le_mul_of_nonneg_left (le_max_right (θ1 * dZ V a1 p.1) (θ2 * dZ V a2 p.1)) hp
    simp only [tanSum, leafSum, List.map_cons, List.sum_cons] at ih ⊢
    nlinarith

/-- **The leaf rule (T) is sound** (Proposition of §1.3). -/
theorem leafT_sound {V : Finset (Finset ℕ)} {a1 a2 : Finset ℕ → ℝ} (h1 : InSR V a1) (h2 : InSR V a2)
    (h1nn : ∀ v ∈ V, 0 ≤ a1 v) (h2nn : ∀ v ∈ V, 0 ≤ a2 v) {θ1 θ2 : ℝ} (hθ1 : 0 ≤ θ1) (hθ2 : 0 ≤ θ2)
    {U : List (Finset ℕ × ℝ)} (hU : ∀ p ∈ U, 0 ≤ p.2)
    (hT : leafSum V a1 a2 θ1 θ2 U < θ1 * ZG DisjR a1 V 1 + θ2 * ZG DisjR a2 V 1)
    (U1 U2 : List (Finset ℕ × ℝ)) (hperm : (U1 ++ U2).Perm U) :
    InSR V (addAll a1 U1) ∨ InSR V (addAll a2 U2) := by
  by_contra hc
  push Not at hc
  have hU1 : ∀ p ∈ U1, 0 ≤ p.2 := fun p hp => hU p (hperm.subset (List.mem_append_left _ hp))
  have hU2 : ∀ p ∈ U2, 0 ≤ p.2 := fun p hp => hU p (hperm.subset (List.mem_append_right _ hp))
  have e1 := le_tanSum_of_not_InSR h1 h1nn U1 hU1 hc.1
  have e2 := le_tanSum_of_not_InSR h2 h2nn U2 hU2 hc.2
  have f1 := tanSum_le_leafSum_left (V := V) (a1 := a1) (a2 := a2) (θ2 := θ2) hθ1 U1 hU1
  have f2 := tanSum_le_leafSum_right (V := V) (a1 := a1) (a2 := a2) (θ1 := θ1) hθ2 U2 hU2
  rw [← leafSum_perm V a1 a2 θ1 θ2 hperm, leafSum_append] at hT
  have := mul_le_mul_of_nonneg_left e1 hθ1
  have := mul_le_mul_of_nonneg_left e2 hθ2
  linarith

end

end Erdos7
