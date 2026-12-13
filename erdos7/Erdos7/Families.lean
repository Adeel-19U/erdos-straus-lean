import Erdos7.SlabB
import Erdos7.Density

/-!
# Whole families at once: Theorem C for five primes, and `ω(lcm) ≥ 6` (Brief 141; Brief 133's `families.md`)

Theorem B (`CongSys.not_covers_slabB`) with BFF's enlargement `φ` (hub `p₁`, the least prime: a modulus with support
exactly `{p₁, q}` and `v_{p₁} = 1` drops the `p₁`) and **exponent-free weights**:

* **Lemma 1** (`alphaN_le_bff`, `ratio_*`): `α_φ(I) ≤ ∏_{p∈I} E_p` (with `E'_{p₁}` at the hub of a pair, and a second
  `E_q` for a singleton `{q}`, `q ≠ p₁`), `E = (t − 1)/(p − 1)`, `t = p^s`; with `y_{p₁} = t − E`, `y_q = t − 2E` the
  one-variable ratios satisfy `E/y ≤ 1/(p₁ − 2)`, `E'/y ≤ 1/(p₁(p₁ − 2))`, `E/y ≤ 1/(q − 3)` for **every** exponent.
* **Theorem C** for five primes (`not_covers_five`): the limit weights of `{3,5,7,11,13}`,
  `Z^∞(λ) = 1 − (65/64)λ + (103/1920)λ²` (`zP_base`, kernel), minimum `Z^∞(1) = 73/1920 > 0`; any five odd primes
  `p₁ < … < p₅` with `p_i ≥ (3,5,7,11,13)_i` have smaller limit weights (relabelling `ZG_image_VS`).
* Headlines: **`no_odd_covering_smooth13`** and **`odd_covering_omega_ge_six`** (BFF 1987).
-/

namespace Erdos7

open Finset

set_option linter.unusedSectionVars false

/-! ## 1. The certificate for `{3, 5, 7, 11, 13}` -/

/-- The limit per-prime weight at the base primes: `1` at the hub `3` (`1/(3 − 2)`), `1/(p − 3)` elsewhere. -/
def rhoB (p : ℕ) : ℚ := if p = 3 then 1 else 1 / ((p : ℚ) - 3)

/-- `ū^∞` for `{3,5,7,11,13}` with BFF's enlargement: `(1/3)·ρ_q` on `{3, q}`, `∏ ρ` otherwise. -/
def uInf (J : Finset ℕ) : ℚ :=
  if J.card = 2 ∧ 3 ∈ J then (1 / 3) * ∏ p ∈ J.erase 3, rhoB p else ∏ p ∈ J, rhoB p

def baseL : List ℕ := [3, 5, 7, 11, 13]

theorem zP_base : zP (fun l => uInf l.toFinset) 5 baseL = [1, -65 / 64, 103 / 1920] := by decide +kernel

theorem baseL_nodup : baseL.Nodup := by decide

/-- The base prime set. -/
def baseS : Finset ℕ := {3, 5, 7, 11, 13}

theorem baseL_toFinset : baseL.toFinset = baseS := by decide

/-- `ZG` only sees the weights of the vertices. -/
theorem ZG_congr {q q' : Finset ℕ → ℝ} {W : Finset (Finset ℕ)} (h : ∀ I ∈ W, q I = q' I) (t : ℝ) :
    ZG DisjR q W t = ZG DisjR q' W t := by
  unfold ZG
  refine sum_congr rfl fun A hA => ?_
  split_ifs
  · exact prod_congr rfl fun I hI => by rw [h I (mem_powerset.mp hA hI)]
  · rfl

theorem canon_toFinset_of_subset {l : List ℕ} {I : Finset ℕ} (h : I ⊆ l.toFinset) :
    (canon l I).toFinset = I := by
  unfold canon
  ext x
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h' => h'.2, fun h' => ⟨List.mem_toFinset.mp (h h'), h'⟩⟩

/-- **The {3,…,13} certificate:** `Z^∞(λ) = 1 − (65/64)λ + (103/1920)λ²`. -/
theorem ZG_base (t : ℝ) :
    ZG DisjR (fun I => (uInf I : ℝ)) (VS baseS) t = 1 - 65 / 64 * t + 103 / 1920 * t ^ 2 := by
  rw [← baseL_toFinset]
  have h := evalQ_zP baseL baseL_nodup (fun l => uInf l.toFinset) t 5 baseL (List.Sublist.refl _) (by decide)
  rw [zP_base] at h
  rw [← ZG_congr (q := fun I => ((uInf (canon baseL I).toFinset : ℚ) : ℝ)) (fun I hI => by
    rw [canon_toFinset_of_subset (mem_VS.mp hI).1]), ← h]
  simp only [evalQ]; push_cast; ring

theorem image_eq_of_injOn' {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β} {D s s' : Finset α}
    (hf : Set.InjOn f D) (hs : s ⊆ D) (hs' : s' ⊆ D) (h : s.image f = s'.image f) : s = s' := by
  have key : ∀ {s s' : Finset α}, s ⊆ D → s' ⊆ D → s.image f = s'.image f → s ⊆ s' := by
    intro s s' hs hs' h x hx
    obtain ⟨y, hy, hfy⟩ := mem_image.mp (h ▸ mem_image_of_mem f hx)
    rw [hf (hs' hy) (hs hx) hfy] at hy; exact hy
  exact Subset.antisymm (key hs hs' h) (key hs' hs h.symm)

/-- **Relabelling.** An injection `g` on `T` carries `ZG` on `VS T` (weights `w ∘ image g`) to `ZG` on
`VS (g T)`. -/
theorem ZG_image_VS {T : Finset ℕ} {g : ℕ → ℕ} (hg : Set.InjOn g T) (w : Finset ℕ → ℝ) (t : ℝ) :
    ZG DisjR (fun I => w (I.image g)) (VS T) t = ZG DisjR w (VS (T.image g)) t := by
  classical
  have hVS : VS (T.image g) = (VS T).image (fun I => I.image g) := by
    ext J
    simp only [mem_VS, mem_image]
    constructor
    · rintro ⟨hJ, hc⟩
      refine ⟨T.filter (fun x => g x ∈ J), ⟨filter_subset _ _, ?_⟩, ?_⟩
      · have he : (T.filter (fun x => g x ∈ J)).image g = J := by
          ext y; simp only [mem_image, mem_filter]
          constructor
          · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
          · intro hy; obtain ⟨x, hx, rfl⟩ := mem_image.mp (hJ hy); exact ⟨x, ⟨hx, hy⟩, rfl⟩
        rw [← card_image_of_injOn (hg.mono (by simp [Set.subset_def]; intro x hx _; exact hx)), he]
        exact hc
      · ext y; simp only [mem_image, mem_filter]
        constructor
        · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
        · intro hy; obtain ⟨x, hx, rfl⟩ := mem_image.mp (hJ hy); exact ⟨x, ⟨hx, hy⟩, rfl⟩
    · rintro ⟨I, ⟨hI, hc⟩, rfl⟩
      refine ⟨image_subset_image hI, ?_⟩
      rw [card_image_of_injOn (hg.mono (coe_subset.mpr hI))]; exact hc
  have hinj : Set.InjOn (fun I : Finset ℕ => I.image g) (VS T) := fun I hI J hJ h =>
    image_eq_of_injOn hg (mem_VS.mp hI).1 (mem_VS.mp hJ).1 h
  rw [hVS]
  unfold ZG
  rw [powerset_image, sum_image (fun A hA B hB h => image_eq_of_injOn' hinj (mem_powerset.mp hA) (mem_powerset.mp hB) h)]
  refine sum_congr rfl fun A hA => ?_
  have hAs : ∀ I ∈ A, I ⊆ T := fun I hI => (mem_VS.mp (mem_powerset.mp hA hI)).1
  have hind : IndepG DisjR (A.image fun I => I.image g) ↔ IndepG DisjR A := by
    unfold IndepG DisjR
    simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · intro h I hI J hJ hIJ
      have := h I hI J hJ (fun e => hIJ (image_eq_of_injOn hg (hAs I hI) (hAs J hJ) e))
      rw [disjoint_left] at this ⊢
      intro x hxI hxJ
      exact this (mem_image_of_mem g hxI) (mem_image_of_mem g hxJ)
    · intro h I hI J hJ hIJ
      exact disjoint_image_of_injOn hg (hAs I hI) (hAs J hJ) (h I hI J hJ (fun e => hIJ (e ▸ rfl)))
  simp only [hind]
  split_ifs
  · rw [prod_image fun I hI J hJ h => image_eq_of_injOn hg (hAs I hI) (hAs J hJ) h]
  · rfl

/-! ## 2. Lemma 1: `α_φ` for BFF's enlargement, and the one-variable ratios -/

/-- BFF's enlargement with hub `h`: a modulus with exactly two prime factors and `v_h = 1` drops the `h`. -/
def phiB (h m : ℕ) : ℕ := if m.primeFactors.card = 2 ∧ m.factorization h = 1 then m / h else m

/-- Block weights `w_p(k) = p^{s_p − k}` (`k ≥ 1`), `w_p(0) = 1`. -/
noncomputable def wN (N : ℕ) (p k : ℕ) : ℚ := if k = 0 then 1 else (p : ℚ) ^ (N.factorization p - k)

theorem wN_zero (N p : ℕ) : wN N p 0 = 1 := by simp [wN]

theorem wN_nonneg (N p k : ℕ) : 0 ≤ wN N p k := by unfold wN; split_ifs <;> positivity

theorem blk_eq_factProd {N d : ℕ} (hN : N ≠ 0) (hd : d ∣ N) : (blk N d : ℚ) = factProd (wN N) d := by
  rw [blk_eq hN hd, factProd_eq_prod_of_subset _ (wN_zero N) (le_refl _)]
  refine prod_congr rfl fun p hp => ?_
  have hv : d.factorization p ≠ 0 := by
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp
  simp [wN, hv]

theorem hub_facts {h m : ℕ} (hm : m.factorization h = 1) :
    h.Prime ∧ h ∣ m ∧ (m / h).primeFactors = m.primeFactors.erase h ∧
      (m / h).factorization h = 0 ∧ ∀ p, p ≠ h → (m / h).factorization p = m.factorization p := by
  have hh : h.Prime := Nat.prime_of_mem_primeFactors (by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hm]; exact one_ne_zero)
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hdvd : h ∣ m := (hh.dvd_iff_one_le_factorization hm0).mpr hm.ge
  have hf : (m / h).factorization = m.factorization - Finsupp.single h 1 := by
    rw [Nat.factorization_div hdvd, hh.factorization]
  have hval : ∀ p, (m / h).factorization p = if p = h then 0 else m.factorization p := by
    intro p; rw [hf]
    by_cases hp : p = h
    · subst hp; simp [hm]
    · simp [hp]
  refine ⟨hh, hdvd, ?_, by simp [hval], fun p hp => by simp [hval, hp]⟩
  ext p
  rw [← Nat.support_factorization, ← Nat.support_factorization, mem_erase, Finsupp.mem_support_iff,
    Finsupp.mem_support_iff, hval]
  by_cases hp : p = h <;> simp [hp]

theorem phiB_eq_self {h m : ℕ} (hna : ¬ (m.primeFactors.card = 2 ∧ m.factorization h = 1)) :
    phiB h m = m := by unfold phiB; simp only [hna, ite_false]

theorem phiB_dvd (h m : ℕ) : phiB h m ∣ m := by
  unfold phiB; split_ifs with hc
  · exact Nat.div_dvd_of_dvd (hub_facts hc.2).2.1
  · exact dvd_rfl

theorem phiB_gt (h m : ℕ) (hm : 1 < m) : 1 < phiB h m := by
  unfold phiB; split_ifs with hc
  · obtain ⟨_, hdvd, hpf, _⟩ := hub_facts hc.2
    have hc1 : (m / h).primeFactors.card = 1 := by
      rw [hpf, card_erase_of_mem (by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff, hc.2]; exact one_ne_zero), hc.1]
    by_contra hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (not_lt.mp hle) with h0 | h0 <;>
      rw [h0] at hc1 <;> simp at hc1
  · exact hm

/-- The lower exponent of `p` in a modulus with `supp φ(m) = I` that `φ` keeps: `2` at the hub of a pair. -/
def aB (h : ℕ) (I : Finset ℕ) (p : ℕ) : ℕ := if I.card = 2 ∧ p = h then 2 else 1

/-- **Lemma 1, α part.** `α_φ(I) ≤ ∏_{p∈I} Σ_{k ≥ a_p} w_p(k)`, plus a second `∏ Σ_{k≥1} w_p(k)` for a singleton
`I = {q}`, `q ≠ h` (the moduli `h·q^k`). -/
theorem alphaN_le_bff {N h : ℕ} (hN : N ≠ 0) (I : Finset ℕ) :
    alphaN N (phiB h) I ≤ (∏ p ∈ I, ∑ k ∈ Icc (aB h I p) (N.factorization p), wN N p k) +
      if I.card = 1 ∧ h ∉ I then ∏ p ∈ I, ∑ k ∈ Icc 1 (N.factorization p), wN N p k else 0 := by
  classical
  unfold alphaN
  set F := N.divisors.filter (fun m => 1 < m ∧ (phiB h m).primeFactors = I)
  set act : ℕ → Prop := fun m => m.primeFactors.card = 2 ∧ m.factorization h = 1
  rw [← sum_filter_add_sum_filter_not F act, add_comm]
  have hFd : ∀ m ∈ F, m ∣ N := fun m hm => (Nat.mem_divisors.mp (mem_filter.mp hm).1).1
  apply add_le_add
  · -- `φ m = m`
    have e : ∀ m ∈ F.filter (fun m => ¬ act m), (blk N (phiB h m) : ℚ) = factProd (wN N) m := by
      intro m hm
      have hna := (mem_filter.mp hm).2
      rw [phiB_eq_self hna]
      exact blk_eq_factProd hN (hFd m (mem_filter.mp hm).1)
    rw [sum_congr rfl e]
    refine sum_support_le hN (wN N) (wN_zero N) (wN_nonneg N) id _ (Set.injOn_id _)
      (fun m hm => hFd m (mem_filter.mp hm).1) I ?_ (aB h I) ?_
    · intro m hm
      have hna := (mem_filter.mp hm).2
      have := (mem_filter.mp (mem_filter.mp hm).1).2.2
      rwa [phiB_eq_self hna] at this
    · intro m hm p hp
      have hna := (mem_filter.mp hm).2
      have hsupp := (mem_filter.mp (mem_filter.mp hm).1).2.2
      rw [phiB_eq_self hna] at hsupp
      have hv : m.factorization p ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization, hsupp]; exact hp
      unfold aB; split_ifs with hc
      · obtain ⟨hc2, rfl⟩ := hc
        simp only [act, not_and] at hna
        have := hna (by rw [hsupp, hc2])
        simp only [id]; omega
      · simp only [id]; omega
  · -- `φ m = m / h`
    have hact : ∀ m ∈ F.filter act, phiB h m = m / h := fun m hm => by
      simp [phiB, (mem_filter.mp hm).2.1, (mem_filter.mp hm).2.2]
    split_ifs with hI
    · have e : ∀ m ∈ F.filter act, (blk N (phiB h m) : ℚ) = factProd (wN N) (m / h) := by
        intro m hm
        rw [hact m hm]
        exact blk_eq_factProd hN ((Nat.div_dvd_of_dvd (hub_facts (mem_filter.mp hm).2.2).2.1).trans
          (hFd m (mem_filter.mp hm).1))
      rw [sum_congr rfl e]
      refine sum_support_le hN (wN N) (wN_zero N) (wN_nonneg N) (fun m => m / h) _ ?_
        (fun m hm => (Nat.div_dvd_of_dvd (hub_facts (mem_filter.mp hm).2.2).2.1).trans
          (hFd m (mem_filter.mp hm).1)) I ?_ (fun _ => 1) ?_
      · intro m hm m' hm' e
        exact (Nat.div_left_inj (hub_facts (mem_filter.mp hm).2.2).2.1
          (hub_facts (mem_filter.mp hm').2.2).2.1).mp e
      · intro m hm
        have := (mem_filter.mp (mem_filter.mp hm).1).2.2
        rwa [hact m hm] at this
      · intro m hm p hp
        have := (mem_filter.mp (mem_filter.mp hm).1).2.2
        rw [hact m hm] at this
        have hv : (m / h).factorization p ≠ 0 := by
          rw [← Finsupp.mem_support_iff, Nat.support_factorization, this]; exact hp
        omega
    · refine le_of_eq (sum_eq_zero fun m hm => absurd ?_ hI)
      have hsupp := (mem_filter.mp (mem_filter.mp hm).1).2.2
      have ha := (mem_filter.mp hm).2
      rw [hact m hm] at hsupp
      obtain ⟨_, _, hpf, _⟩ := hub_facts ha.2
      rw [hpf] at hsupp
      have hhm : h ∈ m.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff, ha.2]; exact one_ne_zero
      refine ⟨?_, ?_⟩
      · rw [← hsupp, card_erase_of_mem hhm, ha.1]
      · rw [← hsupp]; exact notMem_erase h _

theorem sum_wN {N p : ℕ} (hp : p.Prime) (a : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Icc a (N.factorization p), wN N p k =
      ((p : ℚ) ^ (N.factorization p + 1 - a) - 1) / ((p : ℚ) - 1) := by
  rw [← sum_Icc_pow (p : ℚ) (by exact_mod_cast hp.one_lt.ne') a _ ha]
  refine sum_congr rfl fun k hk => ?_
  have : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
  simp [wN, this]

/-! The one-variable ratios (`t = p^s`, `E = (t − 1)/(p − 1)`, `E' = (t/p − 1)/(p − 1)`). -/

theorem ratio_hub {P t E : ℚ} (hP : 3 ≤ P) (ht : P ≤ t) (hE : E * (P - 1) = t - 1) :
    0 < t - E ∧ E / (t - E) ≤ 1 / (P - 2) := by
  have hy : 0 < t - E := by nlinarith
  refine ⟨hy, ?_⟩
  rw [div_le_div_iff₀ hy (by linarith)]; nlinarith

theorem ratio_other {P t E : ℚ} (hP : 4 ≤ P) (ht : P ≤ t) (hE : E * (P - 1) = t - 1) :
    0 < t - 2 * E ∧ E / (t - 2 * E) ≤ 1 / (P - 3) := by
  have hy : 0 < t - 2 * E := by nlinarith
  refine ⟨hy, ?_⟩
  rw [div_le_div_iff₀ hy (by linarith)]; nlinarith

theorem ratio_pair {P t t' E E' : ℚ} (hP : 3 ≤ P) (ht' : 1 ≤ t') (ht : t = P * t')
    (hE : E * (P - 1) = t - 1) (hE' : E' * (P - 1) = t' - 1) :
    E' / (t - E) ≤ 1 / (P * (P - 2)) := by
  have hy : 0 < t - E := (ratio_hub hP (by nlinarith) hE).1
  have key : (P - 1) * (t - E - E' * (P * (P - 2))) = 1 + P * (P - 2) := by
    linear_combination (-1 : ℚ) * hE - P * (P - 2) * hE' + (P - 2) * ht
  have hpos : 0 < t - E - E' * (P * (P - 2)) := by
    by_contra hc; push Not at hc; nlinarith
  rw [div_le_div_iff₀ hy (by nlinarith)]; nlinarith

/-! ## 3. Theorem C for five primes -/
/-- The certificate transported along a relabelling onto `{3, 5, 7, 11, 13}`. -/
theorem ZG_relabel_pos {T : Finset ℕ} {g : ℕ → ℕ} (hg : Set.InjOn g T) (hT : T.image g = baseS)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < ZG DisjR (fun I => ((uInf (I.image g) : ℚ) : ℝ)) (VS T) t := by
  rw [ZG_image_VS hg (fun J => (uInf J : ℝ)), hT, ZG_base]
  obtain ⟨h0, h1⟩ := ht; nlinarith

/-- The order-preserving relabelling `p₁, …, p₅ ↦ 3, 5, 7, 11, 13`. -/
def gB (p1 p2 p3 p4 : ℕ) (p : ℕ) : ℕ :=
  if p = p1 then 3 else if p = p2 then 5 else if p = p3 then 7 else if p = p4 then 11 else 13

/-- **Theorem C, five primes** (Brief 133 §3 with the {3,…,13} certificate). Let `p₁ < … < p₅` be primes with
`p_i ≥ (3, 5, 7, 11, 13)_i` and `N` a number with exactly these prime factors (any exponents). Then no system with
distinct moduli `> 1`, all dividing `N`, covers `ℤ`. -/
theorem not_covers_five (S : CongSys) (hA : S.Admissible) {N : ℕ} (hN : N ≠ 0) (hdiv : ∀ i, S.m i ∣ N)
    {p1 p2 p3 p4 p5 : ℕ} (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (h1 : 3 ≤ p1) (h2 : 5 ≤ p2) (h3 : 7 ≤ p3) (h4 : 11 ≤ p4) (h5 : 13 ≤ p5)
    (hP : N.primeFactors = {p1, p2, p3, p4, p5}) : ¬ S.Covers := by
  classical
  set g := gB p1 p2 p3 p4 with hg
  have hmemT : ∀ p ∈ N.primeFactors, p = p1 ∨ p = p2 ∨ p = p3 ∨ p = p4 ∨ p = p5 := fun p hp => by
    rw [hP] at hp; simpa using hp
  have g1 : g p1 = 3 := by simp [hg, gB]
  have g2 : g p2 = 5 := by simp [hg, gB, show p2 ≠ p1 by omega]
  have g3 : g p3 = 7 := by simp [hg, gB, show p3 ≠ p1 by omega, show p3 ≠ p2 by omega]
  have g4 : g p4 = 11 := by
    simp [hg, gB, show p4 ≠ p1 by omega, show p4 ≠ p2 by omega, show p4 ≠ p3 by omega]
  have g5 : g p5 = 13 := by
    simp [hg, gB, show p5 ≠ p1 by omega, show p5 ≠ p2 by omega, show p5 ≠ p3 by omega,
      show p5 ≠ p4 by omega]
  -- the relabelling: `g p ≤ p`, `g p = 3 ↔ p = p₁`, `g p ≥ 5` off the hub
  have hgle : ∀ p ∈ N.primeFactors, g p ≤ p := fun p hp => by
    rcases hmemT p hp with rfl | rfl | rfl | rfl | rfl <;> simp only [g1, g2, g3, g4, g5] <;> omega
  have hg3 : ∀ p ∈ N.primeFactors, (g p = 3 ↔ p = p1) := fun p hp => by
    rcases hmemT p hp with rfl | rfl | rfl | rfl | rfl <;> simp only [g1, g2, g3, g4, g5] <;> omega
  have hg5 : ∀ p ∈ N.primeFactors, p ≠ p1 → 5 ≤ g p := fun p hp hne => by
    rcases hmemT p hp with rfl | rfl | rfl | rfl | rfl <;> simp only [g1, g2, g3, g4, g5] <;> omega
  have hginj : Set.InjOn g N.primeFactors := fun p hp q hq e => by
    have hp' := hmemT p hp; have hq' := hmemT q hq
    rcases hp' with rfl | rfl | rfl | rfl | rfl <;> rcases hq' with rfl | rfl | rfl | rfl | rfl <;>
      simp only [g1, g2, g3, g4, g5] at e <;> omega
  have hTimg : N.primeFactors.image g = baseS := by
    rw [hP]; simp only [image_insert, image_singleton, g1, g2, g3, g4, g5]; decide
  -- per-prime data
  have hpr : ∀ p ∈ N.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hp3 : ∀ p ∈ N.primeFactors, 3 ≤ p := fun p hp => by
    rcases hmemT p hp with rfl | rfl | rfl | rfl | rfl <;> omega
  have hp5 : ∀ p ∈ N.primeFactors, p ≠ p1 → 5 ≤ p := fun p hp hne => (hg5 p hp hne).trans (hgle p hp)
  have hs : ∀ p ∈ N.primeFactors, 1 ≤ N.factorization p := fun p hp => by
    rw [← Nat.support_factorization] at hp
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
  set tt : ℕ → ℚ := fun p => (p : ℚ) ^ N.factorization p with htt
  set E : ℕ → ℚ := fun p => (tt p - 1) / ((p : ℚ) - 1) with hEdef
  have hE : ∀ p ∈ N.primeFactors, E p * ((p : ℚ) - 1) = tt p - 1 := fun p hp => by
    have : (p : ℚ) - 1 ≠ 0 := by have := hp3 p hp; have : (3 : ℚ) ≤ p := by exact_mod_cast this
                                 linarith
    simp only [hEdef]; field_simp
  have htp : ∀ p ∈ N.primeFactors, (p : ℚ) ≤ tt p := fun p hp => by
    simp only [htt]
    exact le_self_pow₀ (by have := hp3 p hp; exact_mod_cast (by omega : 1 ≤ p)) (by have := hs p hp; omega)
  have hP3 : ∀ p ∈ N.primeFactors, (3 : ℚ) ≤ p := fun p hp => by exact_mod_cast hp3 p hp
  have hsumE : ∀ p ∈ N.primeFactors, ∑ k ∈ Icc 1 (N.factorization p), wN N p k = E p := fun p hp => by
    rw [sum_wN (hpr p hp) 1 le_rfl, Nat.add_sub_cancel]
  set y : ℕ → ℚ := fun p => if p = p1 then tt p - E p else tt p - 2 * E p with hydef
  have hy0 : ∀ p ∈ N.primeFactors, 0 < y p := fun p hp => by
    simp only [hydef]; split_ifs with h
    · exact (ratio_hub (hP3 p hp) (htp p hp) (hE p hp)).1
    · exact (ratio_other (by have := hp5 p hp h; exact_mod_cast (by omega : 4 ≤ p)) (htp p hp) (hE p hp)).1
  refine CongSys.not_covers_slabB S hA hN hdiv (phiB p1) (phiB_dvd p1) (phiB_gt p1) y hy0 ?_
    (fun I => uInf (I.image g)) ?_ ?_
  · -- `y_p ≤ p^s − α({p})`
    intro p hp
    have hα := alphaN_le_bff (h := p1) hN {p}
    have haB : aB p1 {p} p = 1 := by simp [aB]
    rw [prod_singleton, prod_singleton, haB, hsumE p hp] at hα
    show _ ≤ tt p - _
    by_cases h1 : p = p1
    · subst h1
      rw [if_neg (by simp)] at hα
      simp only [hydef, if_pos rfl]; linarith
    · rw [if_pos ⟨card_singleton p, by simpa [eq_comm] using h1⟩] at hα
      simp only [hydef, if_neg h1]; linarith
  · -- `α(I)/∏y ≤ ū^∞`
    intro I hI
    obtain ⟨hIT, hIc⟩ := mem_VS.mp hI
    have hα := alphaN_le_bff (h := p1) hN I
    rw [if_neg (by omega), add_zero] at hα
    have hyI : 0 < ∏ p ∈ I, y p := prod_pos fun p hp => hy0 p (hIT hp)
    set bnd : ℕ → ℚ := fun p => if I.card = 2 ∧ p = p1 then 1 / 3 else rhoB (g p) with hbnd
    have hper : ∀ p ∈ I, (∑ k ∈ Icc (aB p1 I p) (N.factorization p), wN N p k) / y p ≤ bnd p := by
      intro p hpI
      have hp := hIT hpI
      by_cases hc : I.card = 2 ∧ p = p1
      · obtain ⟨hc2, rfl⟩ := hc
        have ha2 : aB p I p = 2 := if_pos ⟨hc2, rfl⟩
        have hb : bnd p = 1 / 3 := if_pos ⟨hc2, rfl⟩
        have hyv : y p = tt p - E p := if_pos rfl
        rw [ha2, hb, hyv, sum_wN (hpr _ hp) 2 (by norm_num)]
        have hs1 := hs _ hp
        have hpp := ratio_pair (P := (p : ℚ)) (t' := (p : ℚ) ^ (N.factorization p - 1)) (hP3 _ hp)
          (one_le_pow₀ (by linarith [hP3 _ hp])) (by
            simp only [htt]; rw [← pow_succ']; congr 1; omega) (hE _ hp) (by
            rw [div_mul_cancel₀ _ (by linarith [hP3 _ hp])])
        rw [show N.factorization p + 1 - 2 = N.factorization p - 1 by omega]
        refine hpp.trans ?_
        rw [div_le_div_iff₀ (by nlinarith [hP3 _ hp]) (by norm_num)]; nlinarith [hP3 _ hp]
      · have ha1 : aB p1 I p = 1 := if_neg hc
        have hb : bnd p = rhoB (g p) := if_neg hc
        rw [ha1, hb, sum_wN (hpr p hp) 1 le_rfl, Nat.add_sub_cancel]
        by_cases h1 : p = p1
        · subst h1
          rw [show y p = tt p - E p from if_pos rfl, g1]
          have := (ratio_hub (hP3 _ hp) (htp _ hp) (hE _ hp)).2
          refine this.trans ?_
          simp only [rhoB, ite_true]
          rw [div_le_one (by linarith [hP3 _ hp])]; linarith [hP3 _ hp]
        · rw [show y p = tt p - 2 * E p from if_neg h1]
          have h5 := hp5 p hp h1
          have := (ratio_other (by exact_mod_cast (by omega : 4 ≤ p)) (htp _ hp) (hE _ hp)).2
          refine this.trans ?_
          have hg3' : g p ≠ 3 := fun e => h1 ((hg3 p hp).mp e)
          simp only [rhoB, hg3', ite_false]
          have hgp5 : (5 : ℚ) ≤ g p := by exact_mod_cast hg5 p hp h1
          have hgp : (g p : ℚ) ≤ p := by exact_mod_cast hgle p hp
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    calc alphaN N (phiB p1) I / ∏ p ∈ I, y p
        ≤ (∏ p ∈ I, ∑ k ∈ Icc (aB p1 I p) (N.factorization p), wN N p k) / ∏ p ∈ I, y p :=
          div_le_div_of_nonneg_right hα hyI.le
      _ = ∏ p ∈ I, (∑ k ∈ Icc (aB p1 I p) (N.factorization p), wN N p k) / y p := by rw [prod_div_distrib]
      _ ≤ ∏ p ∈ I, bnd p := prod_le_prod₀ (fun p hp => div_nonneg
            (sum_nonneg fun k _ => wN_nonneg N p k) (hy0 p (hIT hp)).le) hper
      _ = uInf (I.image g) := by
          have hinjI : Set.InjOn g I := hginj.mono (coe_subset.mpr hIT)
          have hcard : (I.image g).card = I.card := card_image_of_injOn hinjI
          have h3mem : 3 ∈ I.image g ↔ p1 ∈ I := by
            constructor
            · intro h; obtain ⟨x, hx, e⟩ := mem_image.mp h; rwa [← (hg3 x (hIT hx)).mp e]
            · intro h; exact mem_image.mpr ⟨p1, h, g1⟩
          unfold uInf
          rw [hcard]
          by_cases hc : I.card = 2 ∧ p1 ∈ I
          · rw [if_pos ⟨hc.1, h3mem.mpr hc.2⟩, ← mul_prod_erase I bnd hc.2]
            simp only [hbnd, hc.1, true_and, ite_true]
            congr 1
            have herase : (I.image g).erase 3 = (I.erase p1).image g := by
              ext z
              simp only [mem_erase, mem_image]
              constructor
              · rintro ⟨hz3, x, hx, rfl⟩
                exact ⟨x, ⟨fun e => hz3 ((hg3 x (hIT hx)).mpr e), hx⟩, rfl⟩
              · rintro ⟨x, ⟨hx1, hx⟩, rfl⟩
                exact ⟨fun e => hx1 ((hg3 x (hIT hx)).mp e), x, hx, rfl⟩
            rw [herase, prod_image (fun x hx x' hx' e => hinjI (mem_erase.mp hx).2 (mem_erase.mp hx').2 e)]
            exact prod_congr rfl fun x hx => by rw [if_neg (mem_erase.mp hx).1]
          · rw [if_neg (fun h => hc ⟨h.1, h3mem.mp h.2⟩), prod_image (fun x hx x' hx' e => hinjI hx hx' e)]
            refine prod_congr rfl fun x hx => ?_
            exact if_neg (fun (h : I.card = 2 ∧ x = p1) => hc ⟨h.1, h.2 ▸ hx⟩)
  · -- `Z(λ ū^∞) > 0` on `[0, 1]`
    intro t ht
    exact ZG_relabel_pos hginj hTimg t ht

/-! ## 4. Headlines -/

theorem odd_prime_ge_of_gt {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : q < p) :
    (3 ≤ q → 5 ≤ p) ∧ (5 ≤ q → 7 ≤ p) ∧ (7 ≤ q → 11 ≤ p) ∧ (11 ≤ q → 13 ≤ p) := by
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  refine ⟨fun h => by omega, fun h => by omega, fun h => ?_, fun h => by omega⟩
  by_contra hc
  have : p = 9 := by omega
  subst this; norm_num at hp

/-- **Theorem C for any set of at most five odd primes.** If `N ≠ 0` is odd with at most five prime factors, no
system with distinct moduli `> 1`, all dividing `N`, covers `ℤ` (any exponents). -/
theorem not_covers_of_card_primeFactors_le_five (S : CongSys) (hA : S.Admissible) {M : ℕ} (hM : M ≠ 0)
    (hModd : ¬ 2 ∣ M) (hdiv : ∀ i, S.m i ∣ M) (hc : M.primeFactors.card ≤ 5) : ¬ S.Covers := by
  classical
  set P := M.primeFactors
  set C : Finset ℕ := ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) \ P
  have hC : 5 - P.card ≤ C.card := by
    have h1 : _ ≤ C.card := le_card_sdiff P ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ)
    have h2 : ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ).card = 10 := by decide
    rw [h2] at h1; omega
  obtain ⟨X, hXC, hXc⟩ := exists_subset_card_eq hC
  set T := P ∪ X
  have hPX : Disjoint P X := disjoint_left.mpr fun x hx hxX => (mem_sdiff.mp (hXC hxX)).2 hx
  have hTc : T.card = 5 := by rw [card_union_of_disjoint hPX, hXc]; omega
  have hTp : ∀ p ∈ T, p.Prime ∧ p ≠ 2 := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · refine ⟨Nat.prime_of_mem_primeFactors h, fun e => hModd (e ▸ Nat.dvd_of_mem_primeFactors h)⟩
    · have := (mem_sdiff.mp (hXC h)).1
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  set N := M * ∏ p ∈ T, p
  have hprod0 : ∏ p ∈ T, p ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hTp p hp).1.ne_zero
  have hN : N ≠ 0 := mul_ne_zero hM hprod0
  have hNT : N.primeFactors = T := by
    rw [Nat.primeFactors_mul hM hprod0, Nat.primeFactors_prod fun p hp => (hTp p hp).1]
    exact union_eq_right.mpr subset_union_left
  -- sort `T`
  set L := T.sort (· ≤ ·) with hLdef
  have hlen : L.length = 5 := by rw [length_sort, hTc]
  have hpw : L.Pairwise (· ≤ ·) := pairwise_sort _ _
  have hnd : L.Nodup := sort_nodup _ _
  have hmem : ∀ x, x ∈ L ↔ x ∈ T := fun x => mem_sort _
  rcases hL : L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, L'⟩⟩⟩⟩⟩⟩ <;> rw [hL] at hlen <;>
    simp at hlen
  rw [hL] at hpw hnd hmem
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hpw
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnd
  have hab : a < b := by omega
  have hbc : b < c := by omega
  have hcd : c < d := by omega
  have hde : d < e := by omega
  have hTe : T = {a, b, c, d, e} := by
    ext x; rw [← hmem x]; simp
  have hpr : ∀ x ∈ T, x.Prime ∧ x ≠ 2 := hTp
  rw [hTe] at hpr
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at hpr
  have ha3 : 3 ≤ a := by
    have := hpr.1.1.two_le; have := hpr.1.2; omega
  have hb := (odd_prime_ge_of_gt hpr.2.1.1 hpr.2.1.2 hab).1 ha3
  have hc' := (odd_prime_ge_of_gt hpr.2.2.1.1 hpr.2.2.1.2 hbc).2.1 hb
  have hd := (odd_prime_ge_of_gt hpr.2.2.2.1.1 hpr.2.2.2.1.2 hcd).2.2.1 hc'
  have he := (odd_prime_ge_of_gt hpr.2.2.2.2.1 hpr.2.2.2.2.2 hde).2.2.2 hd
  exact not_covers_five S hA hN (fun i => (hdiv i).trans (dvd_mul_right _ _)) hab hbc hcd hde ha3 hb hc' hd he
    (hNT.trans hTe)

/-- **ω ≥ 6** (BFF 1987): the lcm of a covering with distinct odd moduli `> 1` has at least six distinct prime
factors. -/
theorem odd_covering_omega_ge_six (S : CongSys) (hS : S.Covers) (hA : S.Admissible) (hO : S.OddModuli) :
    6 ≤ S.lcmModuli.primeFactors.card := by
  by_contra hc
  have hodd := S.odd_lcmModuli hO
  have hM : S.lcmModuli ≠ 0 := fun h => by rw [h] at hodd; exact (Nat.not_odd_zero) hodd
  have h2 : ¬ 2 ∣ S.lcmModuli := fun h => by
    have := Nat.odd_iff.mp hodd; omega
  exact not_covers_of_card_primeFactors_le_five S hA hM h2 S.dvd_lcmModuli (by omega) hS

/-- **No odd covering is `{3, …, 13}`-smooth**: there is no covering with distinct moduli `> 1` all of whose
moduli have every prime factor in `{3, 5, 7, 11, 13}` (any exponents). -/
theorem no_odd_covering_smooth13 (S : CongSys) (hA : S.Admissible)
    (hsm : ∀ i, (S.m i).primeFactors ⊆ {3, 5, 7, 11, 13}) : ¬ S.Covers := by
  classical
  set M := ∏ i, S.m i
  have hm0 : ∀ i, S.m i ≠ 0 := fun i => by have := hA.2 i; omega
  have hM : M ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hm0 i
  have hsub : M.primeFactors ⊆ {3, 5, 7, 11, 13} := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    obtain ⟨i, _, hi⟩ := hpp.prime.exists_mem_finset_dvd (Nat.dvd_of_mem_primeFactors hp)
    exact hsm i (Nat.mem_primeFactors.mpr ⟨hpp, hi, hm0 i⟩)
  refine not_covers_of_card_primeFactors_le_five S hA hM ?_ (fun i => dvd_prod_of_mem _ (mem_univ i))
    ((card_le_card hsub).trans (by decide))
  intro h2
  have := hsub (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hM⟩)
  simp at this

end Erdos7
