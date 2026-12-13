import Erdos7.BFF2
import Erdos7.SlabZ

/-!
# Theorem B: BFF slab removal + Shearer (Brief 129; Brief 127's `notes/e7/beyond-bff.md` §2–4)

Fix `N ≠ 0` and an **enlargement** `φ` (`φ m ∣ m`, `φ m > 1` for `m > 1`). Each class `a mod m` of a system with
distinct moduli dividing `N` is replaced by the superset class `a mod φ(m)`. For an index set `I`,

  `α_φ(I) = Σ_{m ∣ N, m > 1, supp φ(m) = I} Q_I / φ(m)`,   `Q_I = ∏_{p ∈ I} p^{v_p N}`

(`alphaN`; `Q_I/φ(m) = ∏_{p∈I} p^{v_p N − v_p φ(m)}` is the number of blocks of the class). The slab complement
`𝒮 = ∏_p T_p` (`T_p` = residues mod `p^{v_p N}` in no enlarged class with support `{p}`) has `|T_p| ≥ y_p` whenever
`y_p ≤ p^{v_p N} − α_φ({p})`. On `𝒮` the events `A_I` (`x` in an enlarged class with support `I`, `|I| ≥ 2`) satisfy
`#(A_I ∩ B_T) ≤ ū_I · #B_T` for every family `T` of index sets disjoint from `I` (CRT, `card_pair_slab`), where
`ū_I ≥ α_φ(I)/∏_{p∈I} y_p`. Shearer (`exists_avoid_of_path`) then gives an uncovered point.

**Theorem B** (`CongSys.not_covers_slabB`): if every `y_p > 0` and `Z(λū) > 0` on `[0, 1]` (`ZG` on `VS P`,
disjointness), no system with distinct moduli `> 1`, all dividing `N`, covers `ℤ`.
-/

namespace Erdos7

open Finset

set_option linter.unusedSectionVars false

/-- Block count of a modulus `d ∣ N`: `Q_{supp d} / d`. -/
def blk (N d : ℕ) : ℕ := Qt N d.primeFactors / d

/-- `α_φ(I)`. -/
def alphaN (N : ℕ) (φ : ℕ → ℕ) (I : Finset ℕ) : ℚ :=
  ∑ m ∈ N.divisors.filter (fun m => 1 < m ∧ (φ m).primeFactors = I), (blk N (φ m) : ℚ)

theorem alphaN_nonneg (N : ℕ) (φ : ℕ → ℕ) (I : Finset ℕ) : 0 ≤ alphaN N φ I :=
  sum_nonneg fun _ _ => by positivity

/-- `Q_{supp d} = d · ∏_{p ∣ d} p^{v_p N − v_p d}`. -/
theorem Qt_eq_mul {N d : ℕ} (hN : N ≠ 0) (hd : d ∣ N) :
    Qt N d.primeFactors = d * ∏ p ∈ d.primeFactors, p ^ (N.factorization p - d.factorization p) := by
  have hd0 : d ≠ 0 := fun h => hN (Nat.eq_zero_of_zero_dvd (h ▸ hd))
  have hle : ∀ p, d.factorization p ≤ N.factorization p := fun p => (Nat.factorization_le_iff_dvd hd0 hN).mpr hd p
  have hdprod : ∏ p ∈ d.primeFactors, p ^ d.factorization p = d := by
    have := Nat.prod_factorization_pow_eq_self hd0
    rw [Finsupp.prod, Nat.support_factorization] at this; exact this
  have : ∏ p ∈ d.primeFactors, p ^ N.factorization p = ∏ p ∈ d.primeFactors,
      (p ^ d.factorization p * p ^ (N.factorization p - d.factorization p)) :=
    prod_congr rfl fun p _ => by rw [← pow_add, Nat.add_sub_cancel' (hle p)]
  unfold Qt qL
  rw [this, prod_mul_distrib, hdprod]

theorem blk_eq {N d : ℕ} (hN : N ≠ 0) (hd : d ∣ N) :
    (blk N d : ℚ) = ∏ p ∈ d.primeFactors, (p : ℚ) ^ (N.factorization p - d.factorization p) := by
  have hd0 : d ≠ 0 := fun h => hN (Nat.eq_zero_of_zero_dvd (h ▸ hd))
  unfold blk
  rw [Qt_eq_mul hN hd, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)]
  push_cast; rfl

namespace CongSys

variable (S : CongSys)

/-- The moduli (injective) in a support class sum to at most `α_φ(I)`. -/
theorem sum_blk_le_alphaN (hA : S.Admissible) {N : ℕ} (hdiv : ∀ i, S.m i ∣ N) (hN : N ≠ 0) (φ : ℕ → ℕ)
    (I : Finset ℕ) :
    ∑ j ∈ univ.filter (fun j => (φ (S.m j)).primeFactors = I), (blk N (φ (S.m j)) : ℚ) ≤ alphaN N φ I := by
  classical
  unfold alphaN
  rw [← sum_image (f := fun m => (blk N (φ m) : ℚ)) (fun i _ j _ h => hA.1 h)]
  apply sum_le_sum_of_subset_of_nonneg
  · intro m hm
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hm
    simp only [mem_filter, Nat.mem_divisors] at hj ⊢
    exact ⟨⟨hdiv j, hN⟩, hA.2 j, hj.2⟩
  · intro _ _ _; positivity

/-- **Theorem B** (`notes/e7/beyond-bff.md` §4, Brief 127). -/
theorem not_covers_slabB (hA : S.Admissible) {N : ℕ} (hN : N ≠ 0) (hdiv : ∀ i, S.m i ∣ N)
    (φ : ℕ → ℕ) (hφd : ∀ m, φ m ∣ m) (hφ1 : ∀ m, 1 < m → 1 < φ m)
    (y : ℕ → ℚ) (hy0 : ∀ p ∈ N.primeFactors, 0 < y p)
    (hy : ∀ p ∈ N.primeFactors, y p ≤ (p : ℚ) ^ N.factorization p - alphaN N φ {p})
    (u : Finset ℕ → ℚ) (hu : ∀ I ∈ VS N.primeFactors, alphaN N φ I / ∏ p ∈ I, y p ≤ u I)
    (hZ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ZG DisjR (fun I => (u I : ℝ)) (VS N.primeFactors) t) :
    ¬ S.Covers := by
  classical
  intro hS
  set P := N.primeFactors with hPdef
  set M : Fin S.n → ℕ := fun j => φ (S.m j) with hMdef
  have hMd : ∀ j, M j ∣ N := fun j => (hφd _).trans (hdiv j)
  have hM0 : ∀ j, M j ≠ 0 := fun j h => hN (Nat.eq_zero_of_zero_dvd (h ▸ hMd j))
  have hMP : ∀ j, (M j).primeFactors ⊆ P := fun j => Nat.primeFactors_mono (hMd j) hN
  have hM1 : ∀ j, 1 < M j := fun j => hφ1 _ (hA.2 j)
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  set Jset : Finset ℕ → Finset (Fin S.n) := fun I => univ.filter (fun j => (M j).primeFactors = I) with hJdef
  -- the residue sets `T_p`
  set Av : ℕ → ℕ → Prop := fun p x => ∀ j ∈ Jset {p}, ¬ InClass (M j) (S.a j) x with hAvdef
  have hMQ : ∀ (I : Finset ℕ), I ⊆ P → ∀ j ∈ Jset I, M j ∣ Qt N I := fun I hI j hj =>
    dvd_Qt hN (hMd j) hI (le_of_eq (mem_filter.mp hj).2)
  have hAv : ∀ p ∈ P, Periodic (qL N p) (Av p) := by
    intro p hp x
    have hq : Qt N {p} = qL N p := prod_singleton _ _
    exact forall₂_congr fun j hj => not_congr
      ((inClass_periodic _ (hq ▸ hMQ {p} (singleton_subset_iff.mpr hp) j hj)) x)
  -- `σ_p ≥ y_p`
  have hσy : ∀ p ∈ P, y p ≤ sig Av N p := by
    intro p hp
    set q := qL N p
    have hq0 : 0 < q := pow_pos (hPp p hp).pos _
    have hsplit := card_filter_add_card_filter_not (s := range q) (Av p)
    rw [card_range] at hsplit
    have hnot : ((range q).filter (fun x => ¬ Av p x)).card ≤
        ∑ j ∈ Jset {p}, ((range q).filter (InClass (M j) (S.a j))).card := by
      refine (card_le_card ?_).trans card_biUnion_le
      intro x hx
      simp only [mem_filter, hAvdef, not_forall, not_not, mem_biUnion] at hx ⊢
      obtain ⟨hx, j, hj, hc⟩ := hx
      exact ⟨j, hj, hx, hc⟩
    have hcls : ∀ j ∈ Jset {p}, (((range q).filter (InClass (M j) (S.a j))).card : ℚ) = blk N (M j) := by
      intro j hj
      have hq : Qt N {p} = q := prod_singleton _ _
      have hdq : M j ∣ q := by have := hMQ {p} (singleton_subset_iff.mpr hp) j hj; rwa [hq] at this
      rw [card_inClass_range_dvd (Nat.pos_of_ne_zero (hM0 j)) hdq]
      unfold blk
      rw [(mem_filter.mp hj).2, hq]
    have h1 : (q : ℚ) ≤ sig Av N p + alphaN N φ {p} := by
      have h2 : ((range q).filter (fun x => ¬ Av p x)).card ≤ (∑ j ∈ Jset {p}, (blk N (M j) : ℚ)) := by
        rw [← sum_congr rfl hcls]; exact_mod_cast hnot
      have h3 := S.sum_blk_le_alphaN hA hdiv hN φ {p}
      have : (q : ℚ) = sig Av N p + ((range q).filter (fun x => ¬ Av p x)).card := by
        unfold sig; exact_mod_cast hsplit.symm
      linarith
    have := hy p hp
    have hq' : (q : ℚ) = (p : ℚ) ^ N.factorization p := by simp [q, qL]
    linarith
  have hσ : ∀ p ∈ P, 0 < sig Av N p := fun p hp => by
    have := (hy0 p hp).trans_le (hσy p hp); exact_mod_cast this
  -- the slab complement
  set Ω := (range N).filter (InSlab Av N) with hΩdef
  have hΩ : 0 < Ω.card := by
    rw [hΩdef, card_slab Av hN hAv]; exact prod_pos hσ
  -- events
  set E : Finset ℕ → ℕ → Prop := fun I x => ∃ j ∈ Jset I, InClass (M j) (S.a j) x with hEdef
  have hEper : ∀ I ⊆ P, Periodic (Qt N I) (E I) := fun I hI x => by
    simp only [hEdef]
    exact exists_congr fun j => and_congr_right fun hj => (inClass_periodic (S.a j) (hMQ I hI j hj)) x
  have hσQ : ∀ I ⊆ P, (0 : ℚ) < ∏ p ∈ I, y p := fun I hI => prod_pos fun p hp => hy0 p (hI hp)
  have huI : ∀ I ∈ VS P, 0 ≤ u I := fun I hI =>
    (div_nonneg (alphaN_nonneg _ _ _) (hσQ I (mem_VS.mp hI).1).le).trans (hu I hI)
  -- one event on `𝒮`: `#(A_I ∩ 𝒮) ≤ |𝒮| ū_I`
  have hone : ∀ I ∈ VS P, (((range N).filter (fun x => E I x ∧ InSlab Av N x)).card : ℚ) ≤
      (Ω.card : ℚ) * u I := by
    intro I hI
    simp only [hEdef]
    have hIP := (mem_VS.mp hI).1
    have h1 := card_union_class_slab_le Av hN hAv hσ M S.a (Jset I) (fun j _ => hMd j)
    have hcs : (∏ p ∈ N.primeFactors, (sig Av N p : ℚ)) = Ω.card := by
      rw [hΩdef, card_slab Av hN hAv]; push_cast; rfl
    rw [hcs] at h1
    have h2 : ∑ j ∈ Jset I, factProd (wSlab Av N) (M j) ≤ u I := by
      refine le_trans ?_ (hu I hI)
      calc ∑ j ∈ Jset I, factProd (wSlab Av N) (M j) ≤ ∑ j ∈ Jset I, (blk N (M j) : ℚ) / ∏ p ∈ I, y p := by
            refine sum_le_sum fun j hj => ?_
            have hjI : (M j).primeFactors = I := (mem_filter.mp hj).2
            rw [← hjI, factProd_eq_prod_of_subset _ (wSlab_zero Av) (le_refl _), blk_eq hN (hMd j),
              ← prod_div_distrib]
            refine prod_le_prod₀ (fun p _ => ?_) fun p hp => ?_
            · unfold wSlab; split_ifs <;> positivity
            · have hv : (M j).factorization p ≠ 0 := by
                rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp
              simp only [wSlab, hv, ite_false]
              have hpP := hMP j hp
              exact div_le_div_of_nonneg_left (by positivity) (hy0 p hpP) (hσy p hpP)
        _ = (∑ j ∈ Jset I, (blk N (M j) : ℚ)) / ∏ p ∈ I, y p := by rw [sum_div]
        _ ≤ alphaN N φ I / ∏ p ∈ I, y p :=
            div_le_div_of_nonneg_right (S.sum_blk_le_alphaN hA hdiv hN φ I) (hσQ I hIP).le
    convert h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) using 3
    ext x; simp only [mem_filter]
  -- the independence hypothesis
  have hind : IndHyp DisjR (fun I => (u I : ℝ)) Ω E (VS P) := by
    intro I hI T hT hTI
    have hIP := (mem_VS.mp hI).1
    have hTsub : ∀ J ∈ T, J ⊆ P \ I := fun J hJ x hx =>
      mem_sdiff.mpr ⟨(mem_VS.mp (hT hJ)).1 hx, fun hxI => Finset.disjoint_left.mp (hTI J hJ) hx hxI⟩
    have hB : Periodic (Qt N (P \ I)) (AvG E T) := fun x =>
      forall₂_congr fun J hJ => not_congr
        (((hEper J ((hTsub J hJ).trans sdiff_subset)).of_dvd (prod_dvd_prod_of_subset _ _ _ (hTsub J hJ))) x)
    have key := card_pair_slab Av hN hAv hIP sdiff_subset disjoint_sdiff (hEper I hIP) hB
    have hone' := hone I hI
    have e1 : Ω.filter (fun x => E I x ∧ AvG E T x) =
        (range N).filter (fun x => E I x ∧ AvG E T x ∧ InSlab Av N x) := by
      rw [hΩdef, filter_filter]; exact filter_congr fun x _ => by tauto
    have e2 : cntG Ω E T = ((range N).filter (fun x => AvG E T x ∧ InSlab Av N x)).card := by
      unfold cntG; rw [hΩdef, filter_filter]; exact congrArg card (filter_congr fun x _ => by tauto)
    rw [e1, e2]
    have hΩq : (0 : ℚ) < Ω.card := by exact_mod_cast hΩ
    have keyQ : (((range N).filter (fun x => E I x ∧ AvG E T x ∧ InSlab Av N x)).card : ℚ) * Ω.card =
        ((range N).filter (fun x => E I x ∧ InSlab Av N x)).card *
          ((range N).filter (fun x => AvG E T x ∧ InSlab Av N x)).card := by exact_mod_cast key
    have : (((range N).filter (fun x => E I x ∧ AvG E T x ∧ InSlab Av N x)).card : ℚ) ≤
        u I * ((range N).filter (fun x => AvG E T x ∧ InSlab Av N x)).card := by
      by_contra hc
      push Not at hc
      have := mul_lt_mul_of_pos_right hc hΩq
      nlinarith [mul_le_mul_of_nonneg_right hone' (Nat.cast_nonneg
        (((range N).filter (fun x => AvG E T x ∧ InSlab Av N x)).card) : (0 : ℚ) ≤ _)]
    have := (Rat.cast_le (K := ℝ)).mpr this
    push_cast at this
    exact this
  obtain ⟨x, hxΩ, hxav⟩ := exists_avoid_of_path disjR_symm (fun I hI => by exact_mod_cast huI I hI) hind hΩ hZ
  obtain ⟨j, hj⟩ := hS (x : ℤ)
  have hcl : InClass (M j) (S.a j) x :=
    Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (hφd _)) hj
  set I := (M j).primeFactors
  have hIne : I.Nonempty := Nat.nonempty_primeFactors.mpr (hM1 j)
  rcases Nat.lt_or_ge I.card 2 with h1 | h2
  · obtain ⟨p, hpI⟩ := card_eq_one.mp (show I.card = 1 by have := hIne.card_pos; omega)
    have hpP : p ∈ P := hMP j (by rw [show (M j).primeFactors = {p} from hpI]; exact mem_singleton_self p)
    have := (mem_filter.mp hxΩ).2 p hpP
    exact this j (mem_filter.mpr ⟨mem_univ _, hpI⟩) hcl
  · exact hxav I (mem_VS.mpr ⟨hMP j, h2⟩) ⟨j, mem_filter.mpr ⟨mem_univ _, rfl⟩, hcl⟩

end CongSys

end Erdos7
