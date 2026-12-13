import Erdos7.Density

/-!
# Shearer's bound on the CRT dependency graph (Brief 102, Theorem A of `notes/e7/l410.md`)

Fix congruence classes `x ≡ a i (mod m i)` for `i` in a finite set `V` and a common multiple `L > 0` of the moduli.
For `W ⊆ V` let `Z_W(t) = ∑_{I ⊆ W pairwise coprime} ∏_{i ∈ I} (-t / m i)` (the independence polynomial of the
coprimality graph; for pairwise coprime `I`, `∏ m i = lcm I`).

* `card_inter_classes`: (CRT) for pairwise coprime moduli `I`, exactly `L / ∏_{i∈I} m i` of `0, …, L - 1` lie in
  every class of `I`.
* `Z_insert`: `Z_{W ∪ v} = Z_W - (t / m v) Z_{W ∩ (moduli coprime to m v)}`.
* `card_avoid_ge`: **Theorem A (Shearer).** If `Z_W(1) > 0` for every `W ⊆ V`, at least `L · Z_V(1)` of
  `0, …, L - 1` avoid every class.
* `Z_pos_of_path`: if `Z_V(t) > 0` for all `t ∈ [0, 1]`, then `Z_W(1) > 0` for every `W ⊆ V` (the `λ`-path form).
* `CongSys.not_covers_of_Z_path`: a system whose `Z` is positive on `[0, 1]` does not cover `ℤ`.

All proofs are our own; they follow the self-contained proof in `notes/e7/l410.md` §2 (Shearer 1985).
-/

namespace Erdos7

open Finset

noncomputable section

set_option linter.unusedSectionVars false

variable {ι : Type*} [DecidableEq ι]

/-! ## Periodic predicates and the Chinese remainder count -/

/-- `P` has period `n`. -/
def Periodic (n : ℕ) (P : ℕ → Prop) : Prop := ∀ x, P (x + n) ↔ P x

theorem Periodic.add_mul {n : ℕ} {P : ℕ → Prop} (h : Periodic n P) (x k : ℕ) : P (x + n * k) ↔ P x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, h]; exact ih

theorem Periodic.mul {n : ℕ} {P : ℕ → Prop} (h : Periodic n P) (k : ℕ) : Periodic (n * k) P :=
  fun x => h.add_mul x k

theorem Periodic.mod {n : ℕ} {P : ℕ → Prop} (h : Periodic n P) (x : ℕ) : P x ↔ P (x % n) := by
  conv_lhs => rw [← Nat.mod_add_div x n]
  exact h.add_mul _ _

/-- Counting a periodic predicate over `k` full periods. -/
theorem card_filter_range_mul {n : ℕ} {P : ℕ → Prop} [DecidablePred P] (h : Periodic n P) (k : ℕ) :
    ((range (n * k)).filter P).card = k * ((range n).filter P).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.range_add_eq_union, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (by
        rw [Finset.disjoint_left]; intro x hx hx'
        simp only [mem_range, mem_map, addLeftEmbedding_apply] at hx hx'
        obtain ⟨y, -, rfl⟩ := hx'; omega)), ih, Finset.filter_map, Finset.card_map, Nat.succ_mul]
    congr 2
    ext x
    simp only [mem_filter, Function.comp_apply, addLeftEmbedding_apply]
    rw [Nat.add_comm, h.add_mul]

/-- **CRT count.** For coprime periods `a, b`, the predicates `f` (period `a`) and `g` (period `b`) hold together
for exactly `#f · #g` of `0, …, ab - 1`. -/
theorem card_filter_and_crt {a b : ℕ} (hab : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b) {f g : ℕ → Prop}
    [DecidablePred f] [DecidablePred g]
    (hf : Periodic a f) (hg : Periodic b g) :
    ((range (a * b)).filter (fun x => f x ∧ g x)).card =
      ((range a).filter f).card * ((range b).filter g).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij' (fun x _ => (x % a, x % b)) (fun p _ => (Nat.chineseRemainder hab p.1 p.2 : ℕ))
    ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_range] at hx
    simp only [mem_product, mem_filter, mem_range]
    exact ⟨⟨Nat.mod_lt _ ha, (hf.mod x).mp hx.2.1⟩, ⟨Nat.mod_lt _ hb, (hg.mod x).mp hx.2.2⟩⟩
  · intro p hp
    simp only [mem_product, mem_filter, mem_range] at hp
    have h1 := (Nat.chineseRemainder hab p.1 p.2).2.1
    have h2 := (Nat.chineseRemainder hab p.1 p.2).2.2
    simp only [mem_filter, mem_range]
    refine ⟨Nat.chineseRemainder_lt_mul hab _ _ ha.ne' hb.ne', ?_, ?_⟩
    · rw [hf.mod, h1, ← hf.mod]; exact hp.1.2
    · rw [hg.mod, h2, ← hg.mod]; exact hp.2.2
  · intro x hx
    simp only [mem_filter, mem_range] at hx
    have h1 := (Nat.chineseRemainder hab (x % a) (x % b)).2.1
    have h2 := (Nat.chineseRemainder hab (x % a) (x % b)).2.2
    have hlt := Nat.chineseRemainder_lt_mul hab (x % a) (x % b) ha.ne' hb.ne'
    have e1 : (Nat.chineseRemainder hab (x % a) (x % b) : ℕ) ≡ x [MOD a] := h1.trans (Nat.mod_modEq x a)
    have e2 : (Nat.chineseRemainder hab (x % a) (x % b) : ℕ) ≡ x [MOD b] := h2.trans (Nat.mod_modEq x b)
    have e := (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨e1, e2⟩
    have := Nat.ModEq.eq_of_lt_of_lt e hlt hx.1
    exact this
  · intro p hp
    simp only [mem_product, mem_filter, mem_range] at hp
    have h1 := (Nat.chineseRemainder hab p.1 p.2).2.1
    have h2 := (Nat.chineseRemainder hab p.1 p.2).2.2
    simp only [Prod.ext_iff]
    exact ⟨by rw [h1, Nat.mod_eq_of_lt hp.1.1], by rw [h2, Nat.mod_eq_of_lt hp.2.1]⟩

/-! ## Congruence classes -/

/-- `x` lies in the class `a mod m`. -/
def InClass (m : ℕ) (a : ℤ) (x : ℕ) : Prop := (x : ℤ) ≡ a [ZMOD (m : ℤ)]

instance (m : ℕ) (a : ℤ) : DecidablePred (InClass m a) := fun x => by unfold InClass; infer_instance

theorem inClass_periodic {m M : ℕ} (a : ℤ) (h : m ∣ M) : Periodic M (InClass m a) := by
  intro x
  unfold InClass
  have : ((x + M : ℕ) : ℤ) ≡ (x : ℤ) [ZMOD (m : ℤ)] := by
    have h0 : (M : ℤ) ≡ 0 [ZMOD (m : ℤ)] := Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast h)
    simpa using (Int.ModEq.refl (x : ℤ)).add h0
  exact ⟨fun h' => this.symm.trans h', fun h' => this.trans h'⟩

/-- Exactly one of `0, …, m - 1` lies in a given class mod `m`. -/
theorem card_inClass_range {m : ℕ} (hm : 0 < m) (a : ℤ) : ((range m).filter (InClass m a)).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨(a % (m : ℤ)).toNat, ?_⟩
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  have h0 := Int.emod_nonneg a hmz.ne'
  have h1 := Int.emod_lt_of_pos a hmz
  ext x
  simp only [mem_filter, mem_range, mem_singleton, InClass, Int.ModEq]
  constructor
  · rintro ⟨hx, hxa⟩
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hx)] at hxa
    omega
  · rintro rfl
    refine ⟨by omega, ?_⟩
    rw [Int.toNat_of_nonneg h0, Int.emod_emod_of_dvd _ (dvd_refl _)]

/-! ## Events on `0, …, L - 1` -/

variable (m : ι → ℕ) (a : ι → ℤ) (L : ℕ)

/-- `x` avoids every class `a i mod m i`, `i ∈ W`. -/
def Avoids (W : Finset ι) (x : ℕ) : Prop := ∀ i ∈ W, ¬ InClass (m i) (a i) x

instance (W : Finset ι) : DecidablePred (Avoids m a W) := fun x => by unfold Avoids; infer_instance

/-- Number of `x ∈ [0, L)` avoiding every class of `W`. -/
def cntAvoid (W : Finset ι) : ℕ := ((range L).filter (Avoids m a W)).card

theorem avoids_periodic (W : Finset ι) {M : ℕ} (h : ∀ i ∈ W, m i ∣ M) : Periodic M (Avoids m a W) := by
  intro x
  unfold Avoids
  exact forall₂_congr fun i hi => not_congr ((inClass_periodic (a i) (h i hi)) x)

/-- `x` lies in every class of `I`. -/
def InAll (I : Finset ι) (x : ℕ) : Prop := ∀ i ∈ I, InClass (m i) (a i) x

instance (I : Finset ι) : DecidablePred (InAll m a I) := fun x => by unfold InAll; infer_instance

theorem inAll_periodic (I : Finset ι) {M : ℕ} (h : ∀ i ∈ I, m i ∣ M) : Periodic M (InAll m a I) := by
  intro x
  exact forall₂_congr fun i hi => (inClass_periodic (a i) (h i hi)) x

variable {m a L}

/-- `m v` is coprime to the lcm of moduli coprime to it. -/
theorem coprime_lcm {T : Finset ι} {v : ι} (h : ∀ u ∈ T, Nat.Coprime (m u) (m v)) :
    Nat.Coprime (T.lcm m) (m v) := by
  have hp : Nat.Coprime (∏ u ∈ T, m u) (m v) := Nat.Coprime.prod_left fun u hu => h u hu
  exact Nat.Coprime.coprime_dvd_left (Finset.lcm_dvd_prod _ _) hp

theorem lcm_pos {T : Finset ι} (hpos : ∀ u ∈ T, 0 < m u) : 0 < T.lcm m := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  obtain ⟨i, hi, h⟩ := Finset.lcm_eq_zero_iff.mp h0
  exact (hpos i hi).ne' h

/-- **Independence (CRT).** If `m v` is coprime to every modulus of `T`, then the class of `v` meets the set of
`x` avoiding `T` in exactly a `1 / m v` proportion: `m v · #(A_v ∩ B_T) = #B_T`. -/
theorem mul_card_inClass_avoids {T : Finset ι} {v : ι} (hdiv : ∀ i ∈ insert v T, m i ∣ L)
    (hpos : ∀ i ∈ insert v T, 0 < m i) (hcop : ∀ u ∈ T, Nat.Coprime (m u) (m v)) :
    m v * ((range L).filter (fun x => InClass (m v) (a v) x ∧ Avoids m a T x)).card = cntAvoid m a L T := by
  set M := T.lcm m
  have hM : 0 < M := lcm_pos fun u hu => hpos u (mem_insert_of_mem hu)
  have hv : 0 < m v := hpos v (mem_insert_self _ _)
  have hco : Nat.Coprime (m v) M := (coprime_lcm hcop).symm
  have hML : M ∣ L := Finset.lcm_dvd fun u hu => hdiv u (mem_insert_of_mem hu)
  have hvL : m v ∣ L := hdiv v (mem_insert_self _ _)
  obtain ⟨K, hK⟩ := hco.mul_dvd_of_dvd_of_dvd hvL hML
  have pA : Periodic (m v) (InClass (m v) (a v)) := inClass_periodic _ (dvd_refl _)
  have pB : Periodic M (Avoids m a T) := avoids_periodic m a T fun u hu => Finset.dvd_lcm hu
  have pAB : Periodic (m v * M) (fun x => InClass (m v) (a v) x ∧ Avoids m a T x) := by
    intro x
    exact and_congr ((pA.mul M) x) (by rw [Nat.mul_comm]; exact (pB.mul (m v)) x)
  unfold cntAvoid
  rw [hK, card_filter_range_mul pAB, card_filter_and_crt hco hv hM pA pB, card_inClass_range hv,
    Nat.mul_comm (m v) M, Nat.mul_assoc, card_filter_range_mul pB]
  ring

/-- Over one full period `∏_{i∈I} m i`, exactly one residue lies in every class of a pairwise coprime `I`. -/
theorem card_inAll_prod (I : Finset ι) (hpos : ∀ i ∈ I, 0 < m i)
    (hpc : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Nat.Coprime (m i) (m j)) :
    ((range (∏ i ∈ I, m i)).filter (InAll m a I)).card = 1 := by
  induction I using Finset.induction_on with
  | empty =>
    rw [prod_empty, Finset.card_eq_one]
    exact ⟨0, by ext x; simp only [mem_filter, mem_range, mem_singleton, InAll, Finset.notMem_empty,
      IsEmpty.forall_iff, implies_true, and_true]; omega⟩
  | insert v T hvT ih =>
    have hposT : ∀ i ∈ T, 0 < m i := fun i hi => hpos i (mem_insert_of_mem hi)
    have hpcT : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Nat.Coprime (m i) (m j) :=
      fun i hi j hj hij => hpc i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij
    have hco : Nat.Coprime (m v) (∏ i ∈ T, m i) := Nat.Coprime.prod_right fun u hu =>
      hpc v (mem_insert_self _ _) u (mem_insert_of_mem hu) (fun h => hvT (h ▸ hu))
    have hv : 0 < m v := hpos v (mem_insert_self _ _)
    have pA : Periodic (m v) (InClass (m v) (a v)) := inClass_periodic _ (dvd_refl _)
    have pT : Periodic (∏ i ∈ T, m i) (InAll m a T) :=
      inAll_periodic m a T fun u hu => Finset.dvd_prod_of_mem _ hu
    have hfilt : (range (∏ i ∈ insert v T, m i)).filter (InAll m a (insert v T)) =
        (range (m v * ∏ i ∈ T, m i)).filter (fun x => InClass (m v) (a v) x ∧ InAll m a T x) := by
      rw [prod_insert hvT]
      apply Finset.filter_congr
      intro x _
      simp only [InAll, Finset.forall_mem_insert]
    rw [hfilt, card_filter_and_crt hco hv (Finset.prod_pos hposT) pA pT, card_inClass_range hv,
      ih hposT hpcT]

/-- **CRT for pairwise coprime moduli** (Brief 102, step 1): for pairwise coprime `I` with all moduli dividing
`L`, exactly `L / ∏_{i ∈ I} m i` of `0, …, L - 1` lie in every class of `I`, i.e. the proportion is
`1 / lcm(I)`. Stated multiplicatively: `(∏ m i) · #{x < L : x in all classes} = L`. -/
theorem card_inter_classes (I : Finset ι) (hdiv : ∀ i ∈ I, m i ∣ L) (hpos : ∀ i ∈ I, 0 < m i)
    (hpc : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Nat.Coprime (m i) (m j)) :
    (∏ i ∈ I, m i) * ((range L).filter (InAll m a I)).card = L := by
  have hPL : (∏ i ∈ I, m i) ∣ L := by
    clear hpos
    induction I using Finset.induction_on with
    | empty => simp
    | insert v T hvT ih =>
      rw [prod_insert hvT]
      exact (Nat.Coprime.prod_right fun u hu => hpc v (mem_insert_self _ _) u (mem_insert_of_mem hu)
        (fun h => hvT (h ▸ hu))).mul_dvd_of_dvd_of_dvd (hdiv v (mem_insert_self _ _))
        (ih (fun i hi => hdiv i (mem_insert_of_mem hi))
          (fun i hi j hj hij => hpc i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij))
  obtain ⟨K, hK⟩ := hPL
  have pT : Periodic (∏ i ∈ I, m i) (InAll m a I) :=
    inAll_periodic m a I fun u hu => Finset.dvd_prod_of_mem _ hu
  rw [hK, card_filter_range_mul pT, card_inAll_prod I hpos hpc]
  ring

/-! ## The independence polynomial -/

/-- The moduli of `I` are pairwise coprime. -/
def PairCop (m : ι → ℕ) (I : Finset ι) : Prop := ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Nat.Coprime (m i) (m j)

instance (m : ι → ℕ) : DecidablePred (PairCop m) := fun I => by unfold PairCop; infer_instance

/-- `Z_W(t) = ∑_{I ⊆ W pairwise coprime} ∏_{i∈I} (-t / m i)`. -/
def Z (m : ι → ℕ) (W : Finset ι) (t : ℝ) : ℝ :=
  ∑ I ∈ W.powerset, if PairCop m I then ∏ i ∈ I, (-t / m i) else 0

/-- The elements of `W` whose modulus is coprime to that of `v`. -/
def copSet (m : ι → ℕ) (v : ι) (W : Finset ι) : Finset ι := W.filter fun u => Nat.Coprime (m u) (m v)

theorem copSet_subset (v : ι) (W : Finset ι) : copSet m v W ⊆ W := Finset.filter_subset _ _

theorem Z_empty (t : ℝ) : Z m ∅ t = 1 := by simp [Z, PairCop]

theorem sum_powerset_ite_forall (W : Finset ι) (p : ι → Prop) [DecidablePred p] (g : Finset ι → ℝ) :
    ∑ I ∈ W.powerset, (if ∀ u ∈ I, p u then g I else 0) = ∑ I ∈ (W.filter p).powerset, g I := by
  rw [← Finset.sum_filter]
  congr 1
  ext I
  simp only [mem_filter, mem_powerset, Finset.subset_iff]
  constructor
  · rintro ⟨h1, h2⟩ x hx; exact ⟨h1 hx, h2 x hx⟩
  · intro h; exact ⟨fun x hx => (h hx).1, fun x hx => (h hx).2⟩

/-- **Recurrence:** for `v ∉ W`, `Z_{W ∪ v} = Z_W - (t / m v) · Z_{W ∩ coprime(v)}`. -/
theorem Z_insert {v : ι} {W : Finset ι} (hv : v ∉ W) (t : ℝ) :
    Z m (insert v W) t = Z m W t - t / m v * Z m (copSet m v W) t := by
  unfold Z
  rw [Finset.sum_powerset_insert hv]
  have key : ∀ I ∈ W.powerset, (if PairCop m (insert v I) then ∏ i ∈ insert v I, (-t / m i) else 0) =
      -(t / m v) * (if ∀ u ∈ I, Nat.Coprime (m u) (m v) then
        (if PairCop m I then ∏ i ∈ I, (-t / m i) else 0) else 0) := by
    intro I hI
    have hvI : v ∉ I := fun h => hv (mem_powerset.mp hI h)
    have hpc : PairCop m (insert v I) ↔ PairCop m I ∧ ∀ u ∈ I, Nat.Coprime (m u) (m v) := by
      unfold PairCop
      constructor
      · intro h
        refine ⟨fun i hi j hj hij => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij,
          fun u hu => h u (mem_insert_of_mem hu) v (mem_insert_self _ _) (fun e => hvI (e ▸ hu))⟩
      · rintro ⟨h1, h2⟩ i hi j hj hij
        rcases mem_insert.mp hi with rfl | hi' <;> rcases mem_insert.mp hj with rfl | hj'
        · exact absurd rfl hij
        · exact (h2 j hj').symm
        · exact h2 i hi'
        · exact h1 i hi' j hj' hij
    rw [prod_insert hvI]
    by_cases h1 : PairCop m I <;> by_cases h2 : ∀ u ∈ I, Nat.Coprime (m u) (m v) <;>
      simp [hpc, h1, h2, neg_div]
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, sum_powerset_ite_forall]
  unfold copSet
  ring

theorem Z_erase {v : ι} {W : Finset ι} (hv : v ∈ W) (t : ℝ) :
    Z m W t = Z m (W.erase v) t - t / m v * Z m (copSet m v (W.erase v)) t := by
  conv_lhs => rw [← Finset.insert_erase hv]
  exact Z_insert (Finset.notMem_erase v W) t

theorem continuous_Z (W : Finset ι) : Continuous (Z m W) := by
  unfold Z
  refine continuous_finsetSum _ fun I _ => ?_
  split_ifs
  · exact continuous_finsetProd _ fun i _ => continuous_neg.div_const _
  · exact continuous_const

theorem Z_zero (W : Finset ι) : Z m W 0 = 1 := by
  induction W using Finset.strongInduction with
  | H W ih =>
    rcases W.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact Z_empty 0
    · rw [Z_erase hv, ih _ (Finset.erase_ssubset hv)]; simp

/-! ## Positivity along the path `t ∈ [0, 1]` -/

/-- If every `Z_W(t) ≥ 0` (`W ⊆ V`) at some `t ≥ 0`, then `Z` decreases along inclusions inside `V`. -/
theorem Z_anti_of_nonneg {V : Finset ι} {t : ℝ} (ht : 0 ≤ t) (hnn : ∀ W ⊆ V, 0 ≤ Z m W t) :
    ∀ X ⊆ V, ∀ Y ⊆ X, Z m X t ≤ Z m Y t := by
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
    have h2 : 0 ≤ Z m (copSet m v (X.erase v)) t := hnn _ ((copSet_subset _ _).trans hsub)
    rw [Z_erase hvX]
    have : 0 ≤ t / m v * Z m (copSet m v (X.erase v)) t :=
      mul_nonneg (div_nonneg ht (Nat.cast_nonneg _)) h2
    linarith

/-- **The `λ`-path form** (`notes/e7/l410.md` §2 (ii)): if `Z_V(t) > 0` for every `t ∈ [0, 1]`, then
`Z_W(t) > 0` for every `W ⊆ V` and every `t ∈ [0, 1]`. -/
theorem Z_pos_of_path {V : Finset ι} (hV : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < Z m V t) :
    ∀ W ⊆ V, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < Z m W t := by
  by_contra hcon
  push Not at hcon
  set S : Set ℝ := Set.Icc 0 1 ∩ ⋃ W ∈ V.powerset, {t | Z m W t ≤ 0} with hS
  have hSne : S.Nonempty := by
    obtain ⟨W, hW, t, ht, hle⟩ := hcon
    exact ⟨t, ht, Set.mem_biUnion (mem_powerset.mpr hW) hle⟩
  have hSbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  have hSclosed : IsClosed S :=
    isClosed_Icc.inter (isClosed_biUnion_finset fun W _ => isClosed_le (continuous_Z W) continuous_const)
  set t0 := sInf S
  have ht0 : t0 ∈ S := hSclosed.csInf_mem hSne hSbdd
  obtain ⟨⟨ht00, ht01⟩, hU⟩ := ht0
  obtain ⟨W1, hW1, hW1t⟩ := Set.mem_iUnion₂.mp hU
  -- below `t0`, everything is positive
  have hbelow : ∀ W ⊆ V, ∀ t, 0 ≤ t → t < t0 → 0 < Z m W t := by
    intro W hW t ht htt
    by_contra hle
    push Not at hle
    have : t ∈ S := ⟨⟨ht, by linarith⟩, Set.mem_biUnion (mem_powerset.mpr hW) hle⟩
    exact absurd (csInf_le hSbdd this) (not_le.mpr htt)
  -- hence everything is `≥ 0` at `t0`
  have hnn : ∀ W ⊆ V, 0 ≤ Z m W t0 := by
    intro W hW
    rcases eq_or_lt_of_le ht00 with h0 | hpos
    · rw [← h0, Z_zero]; norm_num
    · have hev : ∀ᶠ t in nhdsWithin t0 (Set.Iio t0), 0 ≤ Z m W t := by
        filter_upwards [Ioo_mem_nhdsLT hpos] with t ht
        exact (hbelow W hW t ht.1.le ht.2).le
      exact ge_of_tendsto ((continuous_Z W).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
  have := Z_anti_of_nonneg ht00 hnn V (subset_refl _) W1 (mem_powerset.mp hW1)
  have := hV t0 ⟨ht00, ht01⟩
  simp only [Set.mem_ofPred_eq] at hW1t
  linarith

/-! ## Theorem A: Shearer's induction -/

theorem cntAvoid_empty : cntAvoid m a L ∅ = L := by
  unfold cntAvoid
  rw [Finset.filter_true_of_mem (p := Avoids m a ∅) fun x _ i hi => absurd hi (Finset.notMem_empty i), card_range]

/-- `#B_{W ∪ v} + #(A_v ∩ B_W) = #B_W`. -/
theorem cntAvoid_insert (v : ι) (W : Finset ι) :
    cntAvoid m a L (insert v W) + ((range L).filter (fun x => InClass (m v) (a v) x ∧ Avoids m a W x)).card =
      cntAvoid m a L W := by
  unfold cntAvoid
  rw [← Finset.card_filter_add_card_filter_not (s := (range L).filter (Avoids m a W))
    (fun x => InClass (m v) (a v) x), Finset.filter_filter, Finset.filter_filter, Nat.add_comm]
  congr 2
  · apply Finset.filter_congr
    intro x _
    tauto
  · apply Finset.filter_congr
    intro x _
    unfold Avoids
    rw [Finset.forall_mem_insert]
    tauto

/-- One step of Shearer's induction: if the claim holds for `X ∖ {v}`, then
`Z_X(1) · #B_{X∖v} ≤ #B_X · Z_{X∖v}(1)` and `#B_X > 0`. -/
theorem shearer_step {V X : Finset ι} {v : ι} (hdiv : ∀ i ∈ V, m i ∣ L)
    (hpos : ∀ i ∈ V, 0 < m i) (hZ : ∀ W ⊆ V, 0 < Z m W 1) (hXV : X ⊆ V) (hv : v ∈ X)
    (ih : 0 < (cntAvoid m a L (X.erase v) : ℝ) ∧ ∀ Y ⊆ X.erase v,
      Z m (X.erase v) 1 * (cntAvoid m a L Y : ℝ) ≤ (cntAvoid m a L (X.erase v) : ℝ) * Z m Y 1) :
    Z m X 1 * (cntAvoid m a L (X.erase v) : ℝ) ≤ (cntAvoid m a L X : ℝ) * Z m (X.erase v) 1 ∧
      0 < (cntAvoid m a L X : ℝ) := by
  set X' := X.erase v
  have hX'V : X' ⊆ V := (Finset.erase_subset _ _).trans hXV
  obtain ⟨hpos', hrat'⟩ := ih
  set C := copSet m v X'
  have hCX' : C ⊆ X' := copSet_subset _ _
  have hC := hrat' C hCX'
  have hZX' := hZ X' hX'V
  have hZX := hZ X hXV
  have hmv : (0 : ℝ) < m v := by exact_mod_cast hpos v (hXV hv)
  have hins := cntAvoid_insert (m := m) (a := a) (L := L) v X'
  rw [Finset.insert_erase hv] at hins
  have hmono : ((range L).filter (fun x => InClass (m v) (a v) x ∧ Avoids m a X' x)).card ≤
      ((range L).filter (fun x => InClass (m v) (a v) x ∧ Avoids m a C x)).card := by
    apply Finset.card_le_card
    intro x
    simp only [mem_filter]
    exact fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun i hi => h3 i (hCX' hi)⟩
  have hmem : ∀ i ∈ insert v C, i ∈ V := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact hXV hv
    · exact hX'V (hCX' hi)
  have hind := mul_card_inClass_avoids (m := m) (a := a) (T := C) (v := v)
    (fun i hi => hdiv i (hmem i hi)) (fun i hi => hpos i (hmem i hi))
    (fun u hu => (Finset.mem_filter.mp hu).2)
  set cX := (cntAvoid m a L X : ℝ)
  set cX' := (cntAvoid m a L X' : ℝ)
  set cC := (cntAvoid m a L C : ℝ)
  set k := (((range L).filter (fun x => InClass (m v) (a v) x ∧ Avoids m a X' x)).card : ℝ)
  set kC := (((range L).filter (fun x => InClass (m v) (a v) x ∧ Avoids m a C x)).card : ℝ)
  have e1 : cX + k = cX' := by simp only [cX, k, cX']; exact_mod_cast hins
  have e2 : k ≤ kC := Nat.cast_le.mpr hmono
  have e3 : (m v : ℝ) * kC = cC := by simp only [kC, cC]; exact_mod_cast hind
  have hrec : Z m X 1 = Z m X' 1 - 1 / m v * Z m C 1 := Z_erase hv 1
  have hkC : kC = cC / m v := by rw [← e3]; field_simp
  have h1 : cC / m v ≥ cX' - cX := by linarith
  have h2 : cC * Z m X' 1 ≤ cX' * Z m C 1 := by linarith [hC]
  have h3 : cX * Z m X' 1 ≥ (cX' - cC / m v) * Z m X' 1 :=
    mul_le_mul_of_nonneg_right (by linarith) hZX'.le
  have h4 : (cX' - cC / m v) * Z m X' 1 = cX' * Z m X' 1 - cC * Z m X' 1 / m v := by ring
  have h5 : cC * Z m X' 1 / m v ≤ cX' * Z m C 1 / m v := div_le_div_of_nonneg_right h2 hmv.le
  have h6 : (Z m X' 1 - 1 / m v * Z m C 1) * cX' = cX' * Z m X' 1 - cX' * Z m C 1 / m v := by ring
  have step : Z m X 1 * cX' ≤ cX * Z m X' 1 := by rw [hrec]; linarith
  refine ⟨step, ?_⟩
  by_contra hn
  push Not at hn
  have : cX * Z m X' 1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn hZX'.le
  have : 0 < Z m X 1 * cX' := mul_pos hZX hpos'
  linarith

/-- **Theorem A (Shearer), ratio form.** Suppose all moduli in `V` are positive and divide `L > 0`, and
`Z_W(1) > 0` for every `W ⊆ V`. Then for all `Y ⊆ X ⊆ V`, `Z_X(1) · #B_Y ≤ #B_X · Z_Y(1)`, and `#B_X > 0`. -/
theorem shearer_ratio {V : Finset ι} (hL : 0 < L) (hdiv : ∀ i ∈ V, m i ∣ L) (hpos : ∀ i ∈ V, 0 < m i)
    (hZ : ∀ W ⊆ V, 0 < Z m W 1) :
    ∀ X ⊆ V, 0 < (cntAvoid m a L X : ℝ) ∧
      ∀ Y ⊆ X, Z m X 1 * (cntAvoid m a L Y : ℝ) ≤ (cntAvoid m a L X : ℝ) * Z m Y 1 := by
  intro X
  induction X using Finset.strongInduction with
  | H X ih =>
    intro hXV
    rcases X.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · refine ⟨by rw [cntAvoid_empty]; exact_mod_cast hL, fun Y hY => ?_⟩
      rw [Finset.subset_empty.mp hY, mul_comm]
    have hIH : ∀ w ∈ X, 0 < (cntAvoid m a L (X.erase w) : ℝ) ∧ ∀ Y ⊆ X.erase w,
        Z m (X.erase w) 1 * (cntAvoid m a L Y : ℝ) ≤ (cntAvoid m a L (X.erase w) : ℝ) * Z m Y 1 :=
      fun w hw => ih (X.erase w) (Finset.erase_ssubset hw) ((Finset.erase_subset _ _).trans hXV)
    refine ⟨(shearer_step hdiv hpos hZ hXV hv (hIH v hv)).2, fun Y hY => ?_⟩
    by_cases hXY : X = Y
    · rw [hXY, mul_comm]
    obtain ⟨w, hwX, hwY⟩ : ∃ w ∈ X, w ∉ Y := by
      by_contra h; push Not at h; exact hXY (Finset.Subset.antisymm (fun x hx => h x hx) hY)
    have hYX' : Y ⊆ X.erase w := fun y hy => Finset.mem_erase.mpr ⟨fun e => hwY (e ▸ hy), hY hy⟩
    obtain ⟨step, -⟩ := shearer_step hdiv hpos hZ hXV hwX (hIH w hwX)
    have hY' := (hIH w hwX).2 Y hYX'
    have hZX := hZ X hXV
    have hZX' := hZ (X.erase w) ((Finset.erase_subset _ _).trans hXV)
    have hZY := hZ Y (hYX'.trans ((Finset.erase_subset _ _).trans hXV))
    have a1 : Z m X 1 * ((cntAvoid m a L Y : ℝ) * Z m (X.erase w) 1) ≤
        Z m X 1 * ((cntAvoid m a L (X.erase w) : ℝ) * Z m Y 1) :=
      mul_le_mul_of_nonneg_left (by linarith [hY']) hZX.le
    have a2 : Z m X 1 * (cntAvoid m a L (X.erase w) : ℝ) * Z m Y 1 ≤
        (cntAvoid m a L X : ℝ) * Z m (X.erase w) 1 * Z m Y 1 := mul_le_mul_of_nonneg_right step hZY.le
    have : Z m X 1 * (cntAvoid m a L Y : ℝ) * Z m (X.erase w) 1 ≤
        (cntAvoid m a L X : ℝ) * Z m Y 1 * Z m (X.erase w) 1 := by
      have e1 : Z m X 1 * (cntAvoid m a L Y : ℝ) * Z m (X.erase w) 1 =
          Z m X 1 * ((cntAvoid m a L Y : ℝ) * Z m (X.erase w) 1) := by ring
      have e2 : Z m X 1 * ((cntAvoid m a L (X.erase w) : ℝ) * Z m Y 1) =
          Z m X 1 * (cntAvoid m a L (X.erase w) : ℝ) * Z m Y 1 := by ring
      have e3 : (cntAvoid m a L X : ℝ) * Z m (X.erase w) 1 * Z m Y 1 =
          (cntAvoid m a L X : ℝ) * Z m Y 1 * Z m (X.erase w) 1 := by ring
      linarith
    exact le_of_mul_le_mul_right this hZX'

/-- **Theorem A (Shearer).** If all moduli in `V` are positive and divide `L > 0`, and `Z_W(1) > 0` for every
`W ⊆ V`, then at least `L · Z_V(1)` of `0, …, L - 1` avoid every class of `V`. -/
theorem card_avoid_ge {V : Finset ι} (hL : 0 < L) (hdiv : ∀ i ∈ V, m i ∣ L) (hpos : ∀ i ∈ V, 0 < m i)
    (hZ : ∀ W ⊆ V, 0 < Z m W 1) : (L : ℝ) * Z m V 1 ≤ cntAvoid m a L V := by
  have := (shearer_ratio (a := a) hL hdiv hpos hZ V (subset_refl _)).2 ∅ (Finset.empty_subset _)
  rw [cntAvoid_empty, Z_empty] at this
  linarith

/-- **Theorem A, path form** (`notes/e7/l410.md`, Theorem A): if `Z_V(t) > 0` for all `t ∈ [0, 1]`, then at
least `L · Z_V(1) > 0` of `0, …, L - 1` avoid every class of `V`. -/
theorem card_avoid_ge_of_path {V : Finset ι} (hL : 0 < L) (hdiv : ∀ i ∈ V, m i ∣ L) (hpos : ∀ i ∈ V, 0 < m i)
    (hV : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < Z m V t) : (L : ℝ) * Z m V 1 ≤ cntAvoid m a L V :=
  card_avoid_ge hL hdiv hpos fun W hW => Z_pos_of_path hV W hW 1 ⟨zero_le_one, le_rfl⟩

/-! ## Application to congruence systems -/

/-- **A system whose `Z` is positive on `[0, 1]` does not cover `ℤ`.** Here `Z` is taken over the indices of the
system (repeated moduli are adjacent in the coprimality graph as they are not coprime, unless equal to 1; the
hypothesis excludes modulus 1 in any case, since then `Z_{{i}}(1) = 0`). -/
theorem CongSys.not_covers_of_Z_path (S : CongSys) (hpos : ∀ i, 0 < S.m i)
    (hZ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < Z S.m Finset.univ t) : ¬ S.Covers := by
  intro hS
  set L := S.lcmModuli
  have hL : 0 < L := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    obtain ⟨i, -, hi⟩ := Finset.lcm_eq_zero_iff.mp h0
    exact (hpos i).ne' hi
  have hcnt := card_avoid_ge_of_path (a := S.a) (V := Finset.univ) hL
    (fun i _ => S.dvd_lcmModuli i) (fun i _ => hpos i) hZ
  have h0 : cntAvoid S.m S.a L Finset.univ = 0 := by
    unfold cntAvoid
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    obtain ⟨i, hi⟩ := hS x
    exact hx i (Finset.mem_univ _) hi
  rw [h0] at hcnt
  have hz := hZ 1 ⟨zero_le_one, le_rfl⟩
  have : (0 : ℝ) < L * Z S.m Finset.univ 1 := mul_pos (by exact_mod_cast hL) hz
  push_cast at hcnt
  linarith


/-! ## Reduction to a superset of moduli (e.g. the divisors `> 1` of a candidate lcm) -/

/-- `Z` is unchanged when the vertices are renamed by an injection. -/
theorem Z_map {κ : Type*} [DecidableEq κ] (m' : κ → ℕ) (e : ι ↪ κ) (W : Finset ι) (t : ℝ) :
    Z m' (W.map e) t = Z (m' ∘ e) W t := by
  unfold Z
  rw [Finset.map_eq_image, Finset.powerset_image,
    Finset.sum_image (fun I _ J _ h => Finset.image_injective e.injective h)]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hpc : PairCop m' (I.image e) ↔ PairCop (m' ∘ e) I := by
    simp only [PairCop, Finset.mem_image, Function.comp_apply, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    constructor
    · intro h i hi j hj hij; exact h i hi j hj (fun h' => hij (e.injective h'))
    · intro h i hi j hj hij; exact h i hi j hj (fun h' => hij (h' ▸ rfl))
  rw [Finset.prod_image (fun i _ j _ h => e.injective h)]
  simp only [hpc, Function.comp_apply]

/-- **Reduction.** If `D` is a finite set of positive integers with `Z_D(t) > 0` (coprimality graph on `D`,
weights `t / d`) for all `t ∈ [0, 1]`, then no system with distinct moduli, all in `D`, covers `ℤ`. Typically
`D = {d ∣ n : d > 1}` for a candidate lcm `n`. -/
theorem CongSys.not_covers_of_subset (S : CongSys) (hinj : Function.Injective S.m) (D : Finset ℕ)
    (hD0 : ∀ d ∈ D, 0 < d) (hSD : ∀ i, S.m i ∈ D) (hZ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < Z id D t) :
    ¬ S.Covers := by
  apply S.not_covers_of_Z_path (fun i => hD0 _ (hSD i))
  intro t ht
  have hsub : Finset.univ.map ⟨S.m, hinj⟩ ⊆ D := by
    intro d hd
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hd
    exact hSD i
  have := Z_pos_of_path hZ _ hsub t ht
  rw [Z_map] at this
  exact this

/-- The divisors `> 1` of `n`. -/
def divisorsGtOne (n : ℕ) : Finset ℕ := n.divisors.erase 1

/-- **A covering with distinct moduli `> 1` and lcm `n` exists only if `Z_{D(n)}` vanishes somewhere on
`[0, 1]`**, `D(n) = {d ∣ n : d > 1}`. Combined with a per-`n` certificate of positivity this excludes `n`. -/
theorem CongSys.not_covers_of_divisors (S : CongSys) (hA : S.Admissible) (n : ℕ) (hn : S.lcmModuli = n)
    (hZ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < Z id (divisorsGtOne n) t) : ¬ S.Covers := by
  intro hS
  have hn0 : n ≠ 0 := by
    rw [← hn]
    intro h0
    obtain ⟨i, -, hi⟩ := Finset.lcm_eq_zero_iff.mp h0
    exact (Nat.lt_of_lt_of_le zero_lt_one (hA.2 i).le).ne' hi
  refine S.not_covers_of_subset hA.1 (divisorsGtOne n) (fun d hd => Nat.pos_of_mem_divisors
    (Finset.mem_of_mem_erase hd)) (fun i => ?_) hZ hS
  exact Finset.mem_erase.mpr ⟨(hA.2 i).ne', Nat.mem_divisors.mpr ⟨hn ▸ S.dvd_lcmModuli i, hn0⟩⟩

end

end Erdos7
