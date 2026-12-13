import Erdos7.Density

/-!
# The fibre lemma and the lcm values 10395, 12285, 17325

All proofs here are our own (Brief 99). The mathematics is `notes/e7/fibre.md` (Brief 97, branch `research-notes`).

* `fibre_lemma` (**Lemma 1** of the note): let `p` be a prime with `p ∤ M`, and let a covering of `ℤ` with distinct
  moduli `> 1` have every modulus dividing `p * M`. If `U ⊆ ℤ_M` is the set of residues mod `M` left uncovered by
  the congruences whose modulus divides `M`, then `p * |U| ≤ ∑_{e ∣ M} c_e(U) ≤ σ(M)`, where `c_e(U)` is the largest
  number of elements of `U` in one class mod `e`.
* `minU_945_ge_175`, `minU_1575_ge_294`: for **every** choice of one class `r d (mod d)` for each divisor `d > 1` of
  `945` (resp. `1575`), at least `175` (resp. `294`) residues are left uncovered. Kernel-checked (`decide +kernel`)
  by a small search tree, pruned with the elementary bound "each remaining modulus `d` removes at most `c_d(V)`
  points of the current uncovered set `V`" (`check_sound`); for `945 = 7 · 135` this is the note's Lemma 3.
  The search is normalised by translation (`card_unc_shift_le`).
* `no_covering_dvd_10395`, `…_12285`, `…_17325` and `not_lcm_10395_12285_17325`: **no covering with distinct
  moduli `> 1` has all its moduli dividing `10395`, `12285` or `17325`**, so none of them is the lcm of such a
  covering (oddness is not needed).
* `no_covering_dvd_945_mul`, `no_covering_dvd_1575_mul`: the same for `945 p` and `1575 p`, every prime `p ≥ 11`
  (e.g. `not_lcm_20475_26775`).
-/

namespace Erdos7

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-! ## Part 1: the fibre lemma -/

/-- `c_e(U)`: the largest number of elements of `U` in one residue class mod `e`. -/
def cmaxF (U : Finset ℕ) (e : ℕ) : ℕ := (range e).sup fun b => (U.filter fun u => u % e = b).card

/-- The residues mod `M` left uncovered by the congruences of `S` whose modulus divides `M`. -/
def uncov (S : CongSys) (M : ℕ) : Finset ℕ :=
  (range M).filter fun u => ∀ i, S.m i ∣ M → ¬ (u : ℤ) ≡ S.a i [ZMOD (S.m i : ℤ)]

theorem card_filter_zmodEq_le_cmaxF (U : Finset ℕ) (e : ℕ) (he : 0 < e) (a : ℤ) :
    (U.filter fun u : ℕ => (u : ℤ) ≡ a [ZMOD (e : ℤ)]).card ≤ cmaxF U e := by
  have he' : (0 : ℤ) < e := by exact_mod_cast he
  have h0 := Int.emod_nonneg a he'.ne'
  have h1 := Int.emod_lt_of_pos a he'
  have hb : (a % e).toNat < e := by omega
  refine le_trans ?_ (Finset.le_sup (f := fun b => (U.filter fun u => u % e = b).card) (mem_range.mpr hb))
  apply card_le_card
  intro u hu
  simp only [mem_filter] at hu ⊢
  refine ⟨hu.1, ?_⟩
  have h2 : ((u % e : ℕ) : ℤ) = (u : ℤ) % e := Int.natCast_mod u e
  have h3 : (u : ℤ) % e = a % e := hu.2
  have h4 : (((a % e).toNat : ℕ) : ℤ) = a % e := Int.toNat_of_nonneg h0
  exact_mod_cast h2.trans (h3.trans h4.symm)

theorem cmaxF_le (U : Finset ℕ) (M e : ℕ) (hU : U ⊆ range M) (he : e ∣ M) : cmaxF U e ≤ M / e := by
  apply Finset.sup_le
  intro b hb
  rw [mem_range] at hb
  refine le_trans (card_le_card ?_) (card_filter_modEq_le M e he (b : ℤ))
  intro x hx
  rw [mem_filter] at hx ⊢
  refine ⟨hU hx.1, ?_⟩
  show (x : ℤ) % e = (b : ℤ) % e
  rw [← Int.natCast_mod, ← Int.natCast_mod, hx.2, Nat.mod_eq_of_lt hb]

/-- **Fibre lemma** (Lemma 1 of `notes/e7/fibre.md`). Let `p` be a prime not dividing `M`, and `S` a covering of
`ℤ` with distinct moduli `> 1`, all dividing `p * M`. With `U = uncov S M`, `p · |U| ≤ ∑_{e ∣ M} c_e(U)`. -/
theorem fibre_lemma (S : CongSys) (hS : S.Covers) (hA : S.Admissible) (p M : ℕ) (hp : p.Prime)
    (hpM : ¬ p ∣ M) (hdiv : ∀ i, S.m i ∣ p * M) :
    p * (uncov S M).card ≤ ∑ e ∈ M.divisors, cmaxF (uncov S M) e := by
  classical
  set U := uncov S M with hUdef
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · subst hM0; simp [hUdef, uncov]
  have hcop : Nat.Coprime p M := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpM
  -- a modulus not dividing `M` is `p * e` with `e ∣ M`
  have hB : ∀ i, ¬ S.m i ∣ M → p ∣ S.m i ∧ S.m i / p ∣ M := by
    intro i hi
    have hpi : p ∣ S.m i := by
      by_contra h
      have hc : Nat.Coprime (S.m i) p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr h).symm
      exact hi (hc.dvd_of_dvd_mul_left (hdiv i))
    refine ⟨hpi, ?_⟩
    obtain ⟨e, he⟩ := hpi
    have h := hdiv i
    rw [he] at h ⊢
    rw [Nat.mul_div_cancel_left _ hp.pos]
    exact Nat.dvd_of_mul_dvd_mul_left hp.pos h
  set IB := univ.filter fun i => ¬ S.m i ∣ M
  let A : Fin S.n → Finset (ℕ × ℕ) := fun i =>
    ((range p).filter fun j : ℕ => (j : ℤ) ≡ S.a i [ZMOD (p : ℤ)]) ×ˢ
      (U.filter fun u : ℕ => (u : ℤ) ≡ S.a i [ZMOD ((S.m i / p : ℕ) : ℤ)])
  -- every pair `(j, u)` is caught by a congruence with modulus `p * e`
  have hcover : range p ×ˢ U ⊆ IB.biUnion A := by
    rintro ⟨j, u⟩ hju
    rw [mem_product] at hju
    obtain ⟨hj, hu⟩ := hju
    have hu' := hu
    rw [hUdef, uncov, mem_filter] at hu'
    let x := Nat.chineseRemainder hcop j u
    have hxj : (x : ℤ) ≡ j [ZMOD (p : ℤ)] := Int.natCast_modEq_iff.mpr x.2.1
    have hxu : (x : ℤ) ≡ u [ZMOD (M : ℤ)] := Int.natCast_modEq_iff.mpr x.2.2
    obtain ⟨i, hi⟩ := hS x
    by_cases hiM : S.m i ∣ M
    · exact absurd ((hxu.of_dvd (Int.natCast_dvd_natCast.mpr hiM)).symm.trans hi) (hu'.2 i hiM)
    · obtain ⟨hpi, heM⟩ := hB i hiM
      rw [mem_biUnion]
      refine ⟨i, mem_filter.mpr ⟨mem_univ _, hiM⟩, ?_⟩
      rw [mem_product, mem_filter, mem_filter]
      refine ⟨⟨hj, hxj.symm.trans (hi.of_dvd (Int.natCast_dvd_natCast.mpr hpi))⟩, hu, ?_⟩
      exact (hxu.of_dvd (Int.natCast_dvd_natCast.mpr heM)).symm.trans
        (hi.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd hpi)))
  have hA_le : ∀ i ∈ IB, (A i).card ≤ cmaxF U (S.m i / p) := by
    intro i hi
    have hiM := (mem_filter.mp hi).2
    obtain ⟨hpi, -⟩ := hB i hiM
    have hepos : 0 < S.m i / p :=
      Nat.div_pos (Nat.le_of_dvd (by have := hA.2 i; omega) hpi) hp.pos
    have hJ : ((range p).filter fun j : ℕ => (j : ℤ) ≡ S.a i [ZMOD (p : ℤ)]).card ≤ 1 := by
      have := card_filter_modEq_le p p dvd_rfl (S.a i)
      rwa [Nat.div_self hp.pos] at this
    calc (A i).card = _ * _ := card_product _ _
      _ ≤ 1 * cmaxF U (S.m i / p) :=
          Nat.mul_le_mul hJ (card_filter_zmodEq_le_cmaxF U _ hepos (S.a i))
      _ = cmaxF U (S.m i / p) := Nat.one_mul _
  have hinj : Set.InjOn (fun i => S.m i / p) IB := by
    intro i hi j hj h
    have hpi := (hB i (mem_filter.mp hi).2).1
    have hpj := (hB j (mem_filter.mp hj).2).1
    exact hA.1 ((Nat.div_left_inj hpi hpj).mp h)
  have hsub : IB.image (fun i => S.m i / p) ⊆ M.divisors := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := mem_image.mp he
    exact Nat.mem_divisors.mpr ⟨(hB i (mem_filter.mp hi).2).2, hMpos.ne'⟩
  calc p * U.card = (range p ×ˢ U).card := by rw [card_product, card_range]
    _ ≤ (IB.biUnion A).card := card_le_card hcover
    _ ≤ ∑ i ∈ IB, (A i).card := card_biUnion_le
    _ ≤ ∑ i ∈ IB, cmaxF U (S.m i / p) := sum_le_sum hA_le
    _ = ∑ e ∈ IB.image (fun i => S.m i / p), cmaxF U e := (sum_image hinj).symm
    _ ≤ ∑ e ∈ M.divisors, cmaxF U e := sum_le_sum_of_subset hsub

/-- The fibre lemma with the trivial bound `c_e(U) ≤ M / e`: `p · |U| ≤ σ(M)`. -/
theorem fibre_lemma_sigma (S : CongSys) (hS : S.Covers) (hA : S.Admissible) (p M : ℕ) (hp : p.Prime)
    (hpM : ¬ p ∣ M) (hdiv : ∀ i, S.m i ∣ p * M) :
    p * (uncov S M).card ≤ σ 1 M := by
  refine le_trans (fibre_lemma S hS hA p M hp hpM hdiv) ?_
  calc ∑ e ∈ M.divisors, cmaxF (uncov S M) e ≤ ∑ e ∈ M.divisors, M / e :=
        sum_le_sum fun e he => cmaxF_le _ M e (filter_subset _ _) (Nat.dvd_of_mem_divisors he)
    _ = σ 1 M := by rw [sigma_one_apply]; exact Nat.sum_div_divisors M id

/-- Any full choice of classes `r d (mod d)`, one for each divisor `d > 1` of `M` (listed in `ds`), leaves at
most as many residues uncovered as `uncov S M` (which uses only the moduli of `S` that divide `M`). -/
theorem card_uncov_ge (S : CongSys) (hA : S.Admissible) (M T : ℕ) (ds : List ℕ)
    (hds : ∀ d, d ∣ M → 1 < d → d ∈ ds)
    (h : ∀ r : ℕ → ℕ, T ≤ ((range M).filter fun x => ∀ d ∈ ds, x % d ≠ r d % d).card) :
    T ≤ (uncov S M).card := by
  classical
  let r : ℕ → ℕ := fun d => if hd : ∃ i, S.m i = d then (S.a hd.choose % (d : ℤ)).toNat else 0
  refine le_trans (h r) (card_le_card ?_)
  intro x hx
  rw [mem_filter] at hx
  rw [uncov, mem_filter]
  refine ⟨hx.1, fun i hiM hcong => hx.2 (S.m i) (hds _ hiM (hA.2 i)) ?_⟩
  have hex : ∃ j, S.m j = S.m i := ⟨i, rfl⟩
  have hj : hex.choose = i := hA.1 hex.choose_spec
  have hm : (0 : ℤ) < S.m i := by have := hA.2 i; omega
  have h0 := Int.emod_nonneg (S.a i) hm.ne'
  have h1 := Int.emod_lt_of_pos (S.a i) hm
  have hr : r (S.m i) = (S.a i % (S.m i : ℤ)).toNat := by simp only [r, dite_eq_left hex, hj]
  rw [hr]
  have h2 : ((x % S.m i : ℕ) : ℤ) = (x : ℤ) % S.m i := Int.natCast_mod _ _
  have h3 : (x : ℤ) % S.m i = S.a i % S.m i := hcong
  have h4 : (((S.a i % (S.m i : ℤ)).toNat % S.m i : ℕ) : ℤ) = S.a i % S.m i := by
    rw [Int.natCast_mod, Int.toNat_of_nonneg h0, Int.emod_emod_of_dvd _ dvd_rfl]
  exact_mod_cast h2.trans (h3.trans h4.symm)

/-- **Corollary of the fibre lemma.** If every choice of classes for the divisors `> 1` of `M` leaves at least
`T` residues uncovered and `σ(M) < p · T` (`p` prime, `p ∤ M`), then no covering with distinct moduli `> 1` has
all its moduli dividing `p * M`. -/
theorem no_covering_of_minU (p M T : ℕ) (hp : p.Prime) (hpM : ¬ p ∣ M) (ds : List ℕ)
    (hds : ∀ d, d ∣ M → 1 < d → d ∈ ds)
    (hmin : ∀ r : ℕ → ℕ, T ≤ ((range M).filter fun x => ∀ d ∈ ds, x % d ≠ r d % d).card)
    (hlt : σ 1 M < p * T) (S : CongSys) (hS : S.Covers) (hA : S.Admissible) (hdiv : ∀ i, S.m i ∣ p * M) :
    False := by
  have h1 := fibre_lemma_sigma S hS hA p M hp hpM hdiv
  have h2 := card_uncov_ge S hA M T ds hds hmin
  have h3 : p * T ≤ p * (uncov S M).card := Nat.mul_le_mul_left p h2
  omega

/-! ## Part 2: kernel-checkable lower bounds on uncovered sets -/

/-- `cntR P n` = number of `x < n` with `P x`. -/
def cntR (P : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cntR P n + if P n then 1 else 0

theorem cntR_eq (P : ℕ → Bool) (n : ℕ) : cntR P n = ((range n).filter fun x => P x = true).card := by
  rw [card_filter]
  induction n with
  | zero => rfl
  | succ n ih => rw [cntR, ih, sum_range_succ]

/-- `maxR f n = max_{b < n} f b` (and `0` for `n = 0`). -/
def maxR (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => max (maxR f n) (f n)

theorem le_maxR (f : ℕ → ℕ) (n b : ℕ) (hb : b < n) : f b ≤ maxR f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [maxR]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with h | rfl
    · exact le_trans (ih h) (le_max_left _ _)
    · exact le_max_right _ _

/-- `allR f n = true` iff `f b = true` for all `b < n`. -/
def allR (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => allR f n && f n

theorem allR_spec (f : ℕ → Bool) (n : ℕ) (h : allR f n = true) (b : ℕ) (hb : b < n) : f b = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allR, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with h' | rfl
    · exact ih h.1 h'
    · exact h.2

/-- `cmaxB P N d` = the largest number of `x < N` with `P x` in one class mod `d` (for `d ∣ N`), computed by
walking each class `b, b + d, b + 2d, …`. -/
def cmaxB (P : ℕ → Bool) (N d : ℕ) : ℕ :=
  maxR (fun b => cntR (fun k => P (b + k * d)) (N / d)) d

theorem card_class_le_cmaxB (P : ℕ → Bool) (N d b : ℕ) (_hd : 0 < d) (hdN : d ∣ N) (hb : b < d) :
    ((range N).filter fun x => P x = true ∧ x % d = b).card ≤ cmaxB P N d := by
  refine le_trans ?_ (le_maxR _ d b hb)
  rw [cntR_eq]
  apply Finset.card_le_card_of_injOn (fun x => x / d)
  · intro x hx
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx ⊢
    refine ⟨Nat.div_lt_div_of_lt_of_dvd hdN hx.1, ?_⟩
    have h1 := Nat.mod_add_div x d
    rw [hx.2.2, Nat.mul_comm] at h1
    rw [h1]; exact hx.2.1
  · intro x hx y hy hxy
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx hy
    simp only at hxy
    rw [← Nat.mod_add_div x d, ← Nat.mod_add_div y d, hxy, hx.2.2, hy.2.2]

/-- The points not in the listed classes: `inV fixed x = true` iff `x % d ≠ b` for every `(d, b) ∈ fixed`. -/
def inV (fixed : List (ℕ × ℕ)) (x : ℕ) : Bool := fixed.all fun q => x % q.1 != q.2

theorem inV_append (fixed : List (ℕ × ℕ)) (d b x : ℕ) :
    inV (fixed ++ [(d, b)]) x = true ↔ inV fixed x = true ∧ x % d ≠ b := by
  simp [inV, List.all_append]

theorem inV_mod (fixed : List (ℕ × ℕ)) (L : ℕ) (hL : ∀ q ∈ fixed, q.1 ∣ L) (x : ℕ) :
    inV fixed (x % L) = inV fixed x := by
  induction fixed with
  | nil => rfl
  | cons q fs ih =>
    simp only [inV, List.all_cons] at ih ⊢
    rw [Nat.mod_mod_of_dvd _ (hL q List.mem_cons_self), ih (fun q' hq' => hL q' (List.mem_cons_of_mem _ hq'))]

/-- **Periodic lower bound.** If `P` has period `L ∣ N`, then `#{x < N : P x} ≥ (N / L) · #{y < L : P y}`. -/
theorem card_ge_of_periodic (P : ℕ → Bool) (N L : ℕ) (hL : 0 < L) (hLN : L ∣ N)
    (hP : ∀ x, P (x % L) = P x) :
    N / L * cntR P L ≤ ((range N).filter fun x => P x = true).card := by
  rw [cntR_eq, ← card_range (N / L), ← card_product]
  apply Finset.card_le_card_of_injOn (fun kq : ℕ × ℕ => kq.1 * L + kq.2)
  · rintro ⟨k, y⟩ hky
    simp only [coe_product, coe_range, coe_filter, Set.mem_prod, Set.mem_Iio, mem_range,
      Set.mem_ofPred_eq] at hky ⊢
    refine ⟨?_, ?_⟩
    · have h1 : k + 1 ≤ N / L := hky.1
      have h2 : (k + 1) * L ≤ N / L * L := Nat.mul_le_mul_right L h1
      rw [Nat.div_mul_cancel hLN] at h2
      nlinarith [hky.2.1]
    · rw [← hP, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hky.2.1]; exact hky.2.2
  · rintro ⟨k, y⟩ hky ⟨k', y'⟩ hky' h
    simp only [coe_product, coe_range, coe_filter, Set.mem_prod, Set.mem_Iio, mem_range,
      Set.mem_ofPred_eq] at hky hky' h
    have hy : y = y' := by
      have := congrArg (· % L) h
      simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hky.2.1, Nat.mod_eq_of_lt hky'.2.1] at this
      exact this
    subst hy
    have : k * L = k' * L := by omega
    rw [Nat.mul_left_inj hL.ne'] at this
    rw [this]

/-- **Periodic class bound.** If `P` has period `L`, with `L, d ∣ N`, `l = lcm L d`, `g = gcd L d`, then one class
mod `d` contains at most `(N / l) · c_g(P on [0, L))` points `x < N` with `P x`. -/
theorem card_class_le_of_periodic (P : ℕ → Bool) (N L d b : ℕ) (hL : 0 < L) (_hd : 0 < d) (hLN : L ∣ N)
    (hdN : d ∣ N) (hP : ∀ x, P (x % L) = P x) :
    ((range N).filter fun x => P x = true ∧ x % d = b).card ≤
      N / Nat.lcm L d * cmaxB P L (Nat.gcd L d) := by
  set l := Nat.lcm L d
  set g := Nat.gcd L d
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hL
  have hgL : g ∣ L := Nat.gcd_dvd_left L d
  have hgd : g ∣ d := Nat.gcd_dvd_right L d
  have hlN : l ∣ N := Nat.lcm_dvd hLN hdN
  calc ((range N).filter fun x => P x = true ∧ x % d = b).card
      ≤ (((range L).filter fun y => P y = true ∧ y % g = b % g) ×ˢ range (N / l)).card := by
        apply Finset.card_le_card_of_injOn (fun x => (x % L, x / l))
        · intro x hx
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq, coe_product, coe_range, Set.mem_prod,
            Set.mem_Iio] at hx ⊢
          refine ⟨⟨Nat.mod_lt _ hL, by rw [hP]; exact hx.2.1, ?_⟩, Nat.div_lt_div_of_lt_of_dvd hlN hx.1⟩
          rw [Nat.mod_mod_of_dvd _ hgL, ← hx.2.2, Nat.mod_mod_of_dvd _ hgd]
        · intro x hx x' hx' h
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq, Prod.mk.injEq] at hx hx' h
          have h1 : x ≡ x' [MOD l] := Nat.mod_lcm h.1 (hx.2.2.trans hx'.2.2.symm)
          rw [← Nat.mod_add_div x l, ← Nat.mod_add_div x' l, h1, h.2]
    _ = ((range L).filter fun y => P y = true ∧ y % g = b % g).card * (N / l) := by
        rw [card_product, card_range]
    _ ≤ cmaxB P L g * (N / l) :=
        Nat.mul_le_mul_right _ (card_class_le_cmaxB P L g (b % g) hg hgL (Nat.mod_lt _ hg))
    _ = N / l * cmaxB P L g := Nat.mul_comm _ _

/-- Sum over the remaining moduli of the class bounds (computed on one period `[0, L)`). -/
def bndP (P : ℕ → Bool) (N L : ℕ) (rest : List (ℕ × ℕ)) : ℕ :=
  (rest.map fun q => N / Nat.lcm L q.1 * cmaxB P L (Nat.gcd L q.1)).sum

/-- The search. A node is `fixed` (classes chosen so far, all moduli dividing the period `L`) and `rest`
(remaining moduli `(d, k)`; the class of `d` is branched over `b < k`). It succeeds if the uncovered count minus
the class bounds of all remaining moduli is at least `T`; otherwise it branches on the first remaining modulus. -/
def check (N T : ℕ) : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) → Bool
  | fixed, L, [] => Nat.ble T (N / L * cntR (inV fixed) L)
  | fixed, L, (d, k) :: rest =>
      Nat.ble (T + bndP (inV fixed) N L ((d, k) :: rest)) (N / L * cntR (inV fixed) L) ||
        allR (fun b => check N T (fixed ++ [(d, b)]) (Nat.lcm L d) rest) k

/-- Each remaining modulus removes at most its class count. -/
theorem card_le_card_add_sum (N : ℕ) (P : ℕ → Prop) [DecidablePred P] (c : ℕ → ℕ) :
    ∀ rest : List (ℕ × ℕ), ((range N).filter P).card ≤
      ((range N).filter fun x => P x ∧ ∀ q ∈ rest, x % q.1 ≠ c q.1).card +
        (rest.map fun q => ((range N).filter fun x => P x ∧ x % q.1 = c q.1).card).sum
  | [] => by simp
  | q :: rest => by
    have ih := card_le_card_add_sum N P c rest
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (range N).filter fun x => P x ∧ ∀ q ∈ rest, x % q.1 ≠ c q.1) (fun x => x % q.1 ≠ c q.1)
    rw [Finset.filter_filter, Finset.filter_filter] at hsplit
    have h1 : ((range N).filter fun x => (P x ∧ ∀ q ∈ rest, x % q.1 ≠ c q.1) ∧ x % q.1 ≠ c q.1) =
        (range N).filter fun x => P x ∧ ∀ q' ∈ q :: rest, x % q'.1 ≠ c q'.1 := by
      apply Finset.filter_congr
      intro x _
      simp only [List.mem_cons, forall_eq_or_imp]
      tauto
    have h2 : ((range N).filter fun x => (P x ∧ ∀ q ∈ rest, x % q.1 ≠ c q.1) ∧ ¬ x % q.1 ≠ c q.1).card ≤
        ((range N).filter fun x => P x ∧ x % q.1 = c q.1).card := by
      apply card_le_card
      intro x
      simp only [mem_filter, not_not]
      tauto
    rw [h1] at hsplit
    simp only [List.map_cons, List.sum_cons]
    omega

theorem check_sound (N T : ℕ) : ∀ (rest fixed : List (ℕ × ℕ)) (L : ℕ), check N T fixed L rest = true →
    0 < L → L ∣ N → (∀ q ∈ fixed, q.1 ∣ L) →
    ∀ c : ℕ → ℕ, (∀ q ∈ rest, 0 < q.1 ∧ q.1 ∣ N ∧ c q.1 < q.2) →
    T ≤ ((range N).filter fun x => inV fixed x = true ∧ ∀ q ∈ rest, x % q.1 ≠ c q.1).card
  | [], fixed, L, h, hL, hLN, hfix, c, _ => by
    simp only [check, Nat.ble_eq] at h
    have := card_ge_of_periodic (inV fixed) N L hL hLN (inV_mod fixed L hfix)
    simpa using le_trans h this
  | (d, k) :: rest, fixed, L, h, hL, hLN, hfix, c, hc => by
    simp only [check, Bool.or_eq_true, Nat.ble_eq] at h
    rcases h with h | h
    · -- the bound closes the node
      have key := card_le_card_add_sum N (fun x => inV fixed x = true) c ((d, k) :: rest)
      have hV := card_ge_of_periodic (inV fixed) N L hL hLN (inV_mod fixed L hfix)
      have hsum : (((d, k) :: rest).map fun q =>
          ((range N).filter fun x => inV fixed x = true ∧ x % q.1 = c q.1).card).sum ≤
          bndP (inV fixed) N L ((d, k) :: rest) := by
        unfold bndP
        apply List.sum_le_sum
        intro q hq
        obtain ⟨h0, h1, -⟩ := hc q hq
        exact card_class_le_of_periodic _ N L q.1 (c q.1) hL h0 hLN h1 (inV_mod fixed L hfix)
      omega
    · -- branch on the class of `d`
      have hd := hc (d, k) List.mem_cons_self
      have hb := allR_spec _ k h (c d) hd.2.2
      have ih := check_sound N T rest (fixed ++ [(d, c d)]) (Nat.lcm L d) hb
        (Nat.lcm_pos hL hd.1) (Nat.lcm_dvd hLN hd.2.1)
        (by
          intro q hq
          rcases List.mem_append.mp hq with hq | hq
          · exact (hfix q hq).trans (Nat.dvd_lcm_left L d)
          · simp only [List.mem_singleton] at hq; subst hq; exact Nat.dvd_lcm_right L d)
        c (fun q hq => hc q (List.mem_cons_of_mem _ hq))
      refine le_trans ih (le_of_eq ?_)
      congr 1
      apply Finset.filter_congr
      intro x _
      rw [inV_append]
      simp only [List.mem_cons, forall_eq_or_imp]
      tauto

/-! ### Translation normalisation -/

/-- Translating every class by the same amount does not change the number of uncovered residues; we need one
inequality, in the form: shifting the classes by `N - v` (with `v ≤ N`) cannot increase it. -/
theorem card_unc_shift_le (N v : ℕ) (hv : v ≤ N) (ds : List ℕ) (hds : ∀ d ∈ ds, d ∣ N) (r : ℕ → ℕ) :
    ((range N).filter fun x => ∀ d ∈ ds, x % d ≠ (r d + (N - v)) % d).card ≤
      ((range N).filter fun x => ∀ d ∈ ds, x % d ≠ r d % d).card := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  apply Finset.card_le_card_of_injOn (fun y => (y + v) % N)
  · intro y hy
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hy ⊢
    refine ⟨Nat.mod_lt _ hN, fun d hd heq => hy.2 d hd ?_⟩
    obtain ⟨k, hk⟩ := hds d hd
    rw [Nat.mod_mod_of_dvd _ (hds d hd)] at heq
    -- `y + v ≡ r d`, so `y + N ≡ r d + (N - v)`, and `y + N ≡ y` (mod d)
    have h1 : (y + v + (N - v)) % d = (r d + (N - v)) % d := by
      rw [Nat.add_mod, heq, ← Nat.add_mod]
    rw [show y + v + (N - v) = y + d * k by omega, Nat.add_mul_mod_self_left] at h1
    exact h1
  · intro y1 hy1 y2 hy2 h
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hy1 hy2
    have : y1 ≡ y2 [MOD N] := Nat.ModEq.add_right_cancel' v h
    rw [Nat.ModEq, Nat.mod_eq_of_lt hy1.1, Nat.mod_eq_of_lt hy2.1] at this
    exact this

/-! ### The two instances -/

/-- The divisors `> 1` of `945`, in search order. The first three classes are normalised by translation. -/
def rest945 : List (ℕ × ℕ) :=
  [(3, 1), (5, 1), (9, 3)] ++ [15, 27, 45, 135, 7, 21, 35, 63, 105, 189, 315, 945].map fun d => (d, d)

/-- The divisors `> 1` of `1575`, in search order. -/
def rest1575 : List (ℕ × ℕ) :=
  [(3, 1), (5, 1), (9, 3), (15, 15), (25, 5)] ++
    [45, 75, 225, 7, 21, 35, 63, 105, 175, 315, 525, 1575].map fun d => (d, d)

/-- The divisors `> 1` of `945`. -/
def divs945 : List ℕ := rest945.map Prod.fst

/-- The divisors `> 1` of `1575`. -/
def divs1575 : List ℕ := rest1575.map Prod.fst

theorem check_945 : check 945 175 [] 1 rest945 = true := by decide +kernel

theorem check_1575 : check 1575 294 [] 1 rest1575 = true := by decide +kernel

/-- From a successful search with normalised classes to a bound for every choice `r'` whose classes satisfy the
normalisation. -/
theorem minU_of_check (N T : ℕ) (rest : List (ℕ × ℕ)) (hchk : check N T [] 1 rest = true)
    (hrest : ∀ q ∈ rest, 0 < q.1 ∧ q.1 ∣ N) (r : ℕ → ℕ) (hnorm : ∀ q ∈ rest, r q.1 % q.1 < q.2) :
    T ≤ ((range N).filter fun x => ∀ d ∈ rest.map Prod.fst, x % d ≠ r d % d).card := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have := check_sound 0 T rest [] 1 hchk Nat.one_pos (dvd_zero 1) (by simp) (fun d => r d % d)
      (fun q hq => ⟨(hrest q hq).1, (hrest q hq).2, hnorm q hq⟩)
    simpa using this
  have := check_sound N T rest [] 1 hchk Nat.one_pos (one_dvd N) (by simp) (fun d => r d % d)
    (fun q hq => ⟨(hrest q hq).1, (hrest q hq).2, hnorm q hq⟩)
  refine le_trans this (le_of_eq ?_)
  congr 1
  apply Finset.filter_congr
  intro x _
  simp [inV]

/-- **`minU(945) ≥ 175`** (kernel-checked): every choice of one class mod `d` for each divisor `d > 1` of `945`
leaves at least `175` of the residues mod `945` uncovered. (The exact value is `191`, computed in Brief 97.) -/
theorem minU_945_ge_175 (r : ℕ → ℕ) :
    175 ≤ ((range 945).filter fun x => ∀ d ∈ divs945, x % d ≠ r d % d).card := by
  have hnorm : ∀ a < 3, ∀ b < 5, ∀ c < 9, ∃ v < 46,
      (a + (945 - v)) % 3 = 0 ∧ (b + (945 - v)) % 5 = 0 ∧ (c + (945 - v)) % 9 < 3 := by decide
  obtain ⟨v, hv, h3, h5, h9⟩ := hnorm (r 3 % 3) (Nat.mod_lt _ (by norm_num)) (r 5 % 5)
    (Nat.mod_lt _ (by norm_num)) (r 9 % 9) (Nat.mod_lt _ (by norm_num))
  have hrest : ∀ q ∈ rest945, 0 < q.1 ∧ q.1 ∣ 945 := by decide
  have hk : ∀ q ∈ rest945, q.2 = q.1 ∨ q = (3, 1) ∨ q = (5, 1) ∨ q = (9, 3) := by decide
  refine le_trans ?_ (card_unc_shift_le 945 v (by omega) divs945 (fun d hd => ?_) r)
  · refine minU_of_check 945 175 rest945 check_945 hrest _ (fun q hq => ?_)
    rcases hk q hq with h | rfl | rfl | rfl
    · rw [h]; exact Nat.mod_lt _ (hrest q hq).1
    · simp only; omega
    · simp only; omega
    · simp only; omega
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
    exact (hrest q hq).2

/-- **`minU(1575) ≥ 294`** (kernel-checked). (The exact value is `314`, computed in Brief 97.) -/
theorem minU_1575_ge_294 (r : ℕ → ℕ) :
    294 ≤ ((range 1575).filter fun x => ∀ d ∈ divs1575, x % d ≠ r d % d).card := by
  have hnorm1 : ∀ a < 3, ∀ b < 5, ∀ c < 9, ∃ v < 46,
      (a + (1575 - v)) % 3 = 0 ∧ (b + (1575 - v)) % 5 = 0 ∧ (c + (1575 - v)) % 9 < 3 := by decide
  have hnorm2 : ∀ e < 25, ∃ j < 5, (e + (1575 - 45 * j)) % 25 < 5 := by decide
  obtain ⟨v, hv, h3, h5, h9⟩ := hnorm1 (r 3 % 3) (Nat.mod_lt _ (by norm_num)) (r 5 % 5)
    (Nat.mod_lt _ (by norm_num)) (r 9 % 9) (Nat.mod_lt _ (by norm_num))
  set r' : ℕ → ℕ := fun d => r d + (1575 - v) with hr'
  obtain ⟨j, hj, h25⟩ := hnorm2 (r' 25 % 25) (Nat.mod_lt _ (by norm_num))
  have hrest : ∀ q ∈ rest1575, 0 < q.1 ∧ q.1 ∣ 1575 := by decide
  have hk : ∀ q ∈ rest1575, q.2 = q.1 ∨ q = (3, 1) ∨ q = (5, 1) ∨ q = (9, 3) ∨ q = (25, 5) := by decide
  have hds : ∀ d ∈ divs1575, d ∣ 1575 := by
    intro d hd
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
    exact (hrest q hq).2
  refine le_trans ?_ (card_unc_shift_le 1575 v (by omega) divs1575 hds r)
  refine le_trans ?_ (card_unc_shift_le 1575 (45 * j) (by omega) divs1575 hds r')
  refine minU_of_check 1575 294 rest1575 check_1575 hrest _ (fun q hq => ?_)
  rcases hk q hq with h | rfl | rfl | rfl | rfl
  · rw [h]; exact Nat.mod_lt _ (hrest q hq).1
  all_goals (simp only [hr'] at h25 ⊢; omega)

theorem divs945_spec : ∀ d, d ∣ 945 → 1 < d → d ∈ divs945 := by
  have h : ∀ d < 946, d ∣ 945 ∧ 1 < d → d ∈ divs945 := by decide +kernel
  intro d hd hd1
  exact h d (Nat.lt_succ_of_le (Nat.le_of_dvd (by norm_num) hd)) ⟨hd, hd1⟩

theorem divs1575_spec : ∀ d, d ∣ 1575 → 1 < d → d ∈ divs1575 := by
  have h : ∀ d < 1576, d ∣ 1575 ∧ 1 < d → d ∈ divs1575 := by decide +kernel
  intro d hd hd1
  exact h d (Nat.lt_succ_of_le (Nat.le_of_dvd (by norm_num) hd)) ⟨hd, hd1⟩

theorem sigma_945 : σ 1 945 = 1920 := by rw [sigma_one_eq_sdiv]; decide +kernel

theorem sigma_1575 : σ 1 1575 = 3224 := by rw [sigma_one_eq_sdiv]; decide +kernel

/-! ## The three exclusions -/

/-- **No covering with distinct moduli `> 1` has all its moduli dividing `10395 = 11 · 945`**
(`11 · 175 = 1925 > σ(945) = 1920`). -/
theorem no_covering_dvd_10395 (S : CongSys) (hS : S.Covers) (hA : S.Admissible)
    (hdiv : ∀ i, S.m i ∣ 10395) : False :=
  no_covering_of_minU 11 945 175 (by norm_num) (by norm_num) divs945 divs945_spec minU_945_ge_175
    (by rw [sigma_945]; norm_num) S hS hA hdiv

/-- **No covering with distinct moduli `> 1` has all its moduli dividing `12285 = 13 · 945`**
(`13 · 175 = 2275 > 1920`). -/
theorem no_covering_dvd_12285 (S : CongSys) (hS : S.Covers) (hA : S.Admissible)
    (hdiv : ∀ i, S.m i ∣ 12285) : False :=
  no_covering_of_minU 13 945 175 (by norm_num) (by norm_num) divs945 divs945_spec minU_945_ge_175
    (by rw [sigma_945]; norm_num) S hS hA hdiv

/-- **No covering with distinct moduli `> 1` has all its moduli dividing `17325 = 11 · 1575`**
(`11 · 294 = 3234 > σ(1575) = 3224`). -/
theorem no_covering_dvd_17325 (S : CongSys) (hS : S.Covers) (hA : S.Admissible)
    (hdiv : ∀ i, S.m i ∣ 17325) : False :=
  no_covering_of_minU 11 1575 294 (by norm_num) (by norm_num) divs1575 divs1575_spec minU_1575_ge_294
    (by rw [sigma_1575]; norm_num) S hS hA hdiv

/-- **No covering with distinct moduli `> 1` has lcm `10395`, `12285` or `17325`** (in particular no odd one). -/
theorem not_lcm_10395_12285_17325 (S : CongSys) (hS : S.Covers) (hA : S.Admissible) :
    S.lcmModuli ≠ 10395 ∧ S.lcmModuli ≠ 12285 ∧ S.lcmModuli ≠ 17325 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact no_covering_dvd_10395 S hS hA fun i => by simpa [h] using S.dvd_lcmModuli i
  · exact no_covering_dvd_12285 S hS hA fun i => by simpa [h] using S.dvd_lcmModuli i
  · exact no_covering_dvd_17325 S hS hA fun i => by simpa [h] using S.dvd_lcmModuli i

/-! ## Every prime `p ≥ 11` -/

theorem not_dvd_945_of_prime (p : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) : ¬ p ∣ 945 := by
  intro h
  rw [show (945 : ℕ) = 3 * 3 * 3 * 5 * 7 by norm_num] at h
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · rcases (Nat.Prime.dvd_mul hp).mp h with h | h <;> have := Nat.le_of_dvd (by norm_num) h <;> omega
      · have := Nat.le_of_dvd (by norm_num) h; omega
    · have := Nat.le_of_dvd (by norm_num) h; omega
  · have := Nat.le_of_dvd (by norm_num) h; omega

theorem not_dvd_1575_of_prime (p : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) : ¬ p ∣ 1575 := by
  intro h
  rw [show (1575 : ℕ) = 945 * 5 / 3 by norm_num] at h
  rw [show (945 * 5 / 3 : ℕ) = 3 * 3 * 5 * 5 * 7 by norm_num] at h
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · rcases (Nat.Prime.dvd_mul hp).mp h with h | h <;> have := Nat.le_of_dvd (by norm_num) h <;> omega
      · have := Nat.le_of_dvd (by norm_num) h; omega
    · have := Nat.le_of_dvd (by norm_num) h; omega
  · have := Nat.le_of_dvd (by norm_num) h; omega

/-- **For every prime `p ≥ 11`, no covering with distinct moduli `> 1` has all its moduli dividing `945 p`**
(`p · 175 ≥ 1925 > σ(945)`). This includes `10395 = 11 · 945`, `12285 = 13 · 945`, `16065 = 17 · 945`, … -/
theorem no_covering_dvd_945_mul (p : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) (S : CongSys) (hS : S.Covers)
    (hA : S.Admissible) (hdiv : ∀ i, S.m i ∣ p * 945) : False :=
  no_covering_of_minU p 945 175 hp (not_dvd_945_of_prime p hp h11) divs945 divs945_spec minU_945_ge_175
    (by rw [sigma_945]; omega) S hS hA hdiv

/-- **For every prime `p ≥ 11`, no covering with distinct moduli `> 1` has all its moduli dividing `1575 p`**
(`p · 294 ≥ 3234 > σ(1575) = 3224`). This includes `17325 = 11 · 1575`, `20475 = 13 · 1575`,
`26775 = 17 · 1575`, … -/
theorem no_covering_dvd_1575_mul (p : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) (S : CongSys) (hS : S.Covers)
    (hA : S.Admissible) (hdiv : ∀ i, S.m i ∣ p * 1575) : False :=
  no_covering_of_minU p 1575 294 hp (not_dvd_1575_of_prime p hp h11) divs1575 divs1575_spec minU_1575_ge_294
    (by rw [sigma_1575]; omega) S hS hA hdiv

/-- In particular no covering with distinct moduli `> 1` has lcm `20475 = 13 · 1575` or `26775 = 17 · 1575`. -/
theorem not_lcm_20475_26775 (S : CongSys) (hS : S.Covers) (hA : S.Admissible) :
    S.lcmModuli ≠ 20475 ∧ S.lcmModuli ≠ 26775 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact no_covering_dvd_1575_mul 13 (by norm_num) (by norm_num) S hS hA fun i => by simpa [h] using S.dvd_lcmModuli i
  · exact no_covering_dvd_1575_mul 17 (by norm_num) (by norm_num) S hS hA fun i => by simpa [h] using S.dvd_lcmModuli i

end Erdos7
