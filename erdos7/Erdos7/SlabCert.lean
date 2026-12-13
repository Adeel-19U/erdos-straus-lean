import Erdos7.SlabB
import Erdos7.BFF2Cert
import Erdos7.ZCert

/-!
# Theorem B per `n`: the certificate `slabCheck` (Brief 129)

`slabCheck n l drop K` checks, by one kernel computation, that `l = [(p₁, s₁), …]` is a factorisation of `n` into
distinct primes (verified by multiplication and trial division), and then evaluates Theorem B (`SlabB.lean`) for
the enlargement given by `drop` (as data: `drop S = a` means "a modulus whose support is exactly `S` and with
`v_a = 1` drops `p_a`"; `0` = no rule), in `ℚ`:

* the divisors of `n` (`divsL`, from `l`), the enlarged moduli `φ(m)` (`phiR`), and the table of
  `α_φ(I) = Σ Q_I/φ(m)` by support (`tbl`, keyed by the list of primes of `I`);
* `y_p = p^{s_p} − α_φ({p}) > 0`, `ū_I = α_φ(I)/∏ y_p`;
* the coefficients of `Z(λū)` (`zP`, the recursion on the least prime), cleared of denominators, and positivity on
  `[0, 1]` by Bernstein coefficients after degree elevation to `K` (`evalL_pos_of_hom`, Brief 104).

`not_covers_of_slabCheck`: then no system with distinct moduli `> 1`, all dividing `n`, covers `ℤ`.
-/

namespace Erdos7

open Finset

set_option linter.unusedSectionVars false

/-! ## Computable pieces -/

/-- All divisors of `lprod l` (with repetitions if `l` has repeated primes). -/
def divsL : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | x :: r => (List.range (x.2 + 1)).flatMap fun e => (divsL r).map (x.1 ^ e * ·)

/-- The primes of `pl` dividing `d`, in order. -/
def suppL (pl : List ℕ) (d : ℕ) : List ℕ := pl.filter fun p => d % p == 0

/-- The enlargement by a rule function: if `drop (supp m) = a ≠ 0`, `a ∣ m`, `a² ∤ m` and `m / a > 1`, then
`m ↦ m / a`; otherwise `m`. -/
def phiR (drop : List ℕ → ℕ) (pl : List ℕ) (m : ℕ) : ℕ :=
  let a := drop (suppL pl m)
  if a ≠ 0 && m % a == 0 && (m / a) % a != 0 && 1 < m / a then m / a else m

theorem phiR_dvd (drop : List ℕ → ℕ) (pl : List ℕ) (m : ℕ) : phiR drop pl m ∣ m := by
  unfold phiR
  simp only
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at h
    exact Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h.1.1.2)
  · exact dvd_rfl

theorem phiR_gt (drop : List ℕ → ℕ) (pl : List ℕ) (m : ℕ) (hm : 1 < m) : 1 < phiR drop pl m := by
  unfold phiR
  simp only
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  · exact hm

/-- `Q_{supp d} / d` from the factorisation list. -/
def blkC (l : List (ℕ × ℕ)) (d : ℕ) : ℕ := (l.map fun x => if d % x.1 == 0 then x.1 ^ x.2 else 1).prod / d

/-- Sum of the values stored under key `k`. -/
def lookT : List (List ℕ × ℕ) → List ℕ → ℕ
  | [], _ => 0
  | e :: r, k => if e.1 == k then e.2 + lookT r k else lookT r k

/-- Add `w` under key `k`. -/
def addT (k : List ℕ) (w : ℕ) : List (List ℕ × ℕ) → List (List ℕ × ℕ)
  | [] => [(k, w)]
  | e :: r => if e.1 == k then (e.1, e.2 + w) :: r else e :: addT k w r

theorem lookT_addT (k : List ℕ) (w : ℕ) (K : List ℕ) :
    ∀ T, lookT (addT k w T) K = lookT T K + if k = K then w else 0
  | [] => by by_cases hK : k = K <;> simp [addT, lookT, hK]
  | (k', v) :: r => by
    have ih := lookT_addT k w K r
    by_cases h : k' = k
    · subst h
      by_cases hK : k' = K
      · simp only [addT, lookT, beq_self_eq_true, ite_true, hK]; ring
      · simp [addT, lookT, hK]
    · by_cases hK : k' = K
      · subst hK; simp only [addT, lookT, beq_iff_eq, h, ite_false, ite_true, ih]; simp [Ne.symm h]
      · simp only [addT, lookT, beq_iff_eq, h, hK, ite_false, ih]

/-- The table of `α_φ` by support. -/
def tblOf (drop : List ℕ → ℕ) (l : List (ℕ × ℕ)) : List (List ℕ × ℕ) :=
  ((divsL l).filter (1 < ·)).foldr
    (fun m T => let d := phiR drop (l.map Prod.fst) m; addT (suppL (l.map Prod.fst) d) (blkC l d) T) []

theorem lookT_tblOf (drop : List ℕ → ℕ) (l : List (ℕ × ℕ)) (K : List ℕ) :
    lookT (tblOf drop l) K = (((divsL l).filter (1 < ·)).map fun m =>
      if suppL (l.map Prod.fst) (phiR drop (l.map Prod.fst) m) = K then
        blkC l (phiR drop (l.map Prod.fst) m) else 0).sum := by
  unfold tblOf
  induction (divsL l).filter (1 < ·) with
  | nil => simp [lookT]
  | cons m r ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons]; rw [lookT_addT, ih]; ring

/-- The exponent of `p` in the list. -/
def expOf : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | x :: r, p => if x.1 == p then x.2 else expOf r p

theorem expOf_eq : ∀ (l : List (ℕ × ℕ)), (l.map Prod.fst).Nodup → ∀ x ∈ l, expOf l x.1 = x.2
  | [], _, x, hx => by simp at hx
  | y :: r, hnd, x, hx => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp [expOf]
    · have hne : y.1 ≠ x.1 := fun e => hnd.1 x hx' e.symm
      simp only [expOf, beq_iff_eq, hne, ite_false]
      exact expOf_eq r hnd.2 x hx'

/-- `y_p = p^s − α_φ({p})`. -/
def yOf (l : List (ℕ × ℕ)) (T : List (List ℕ × ℕ)) (p : ℕ) : ℚ :=
  ((p : ℚ) ^ (expOf l p)) - (lookT T [p] : ℚ)

/-- `ū_I = α_φ(I) / ∏_{p ∈ I} y_p`. -/
def uOf (l : List (ℕ × ℕ)) (T : List (List ℕ × ℕ)) (k : List ℕ) : ℚ :=
  (lookT T k : ℚ) / (k.map (yOf l T)).prod

/-- Common denominator. -/
def denL (z : List ℚ) : ℕ := z.foldr (fun c a => Nat.lcm c.den a) 1

/-- **The per-`n` certificate for Theorem B.** -/
def slabCheck (n : ℕ) (l : List (ℕ × ℕ)) (drop : List ℕ → ℕ) (K : ℕ) : Bool :=
  l.all (fun x => primeB x.1 && decide (1 ≤ x.2)) && decide ((l.map Prod.fst).Nodup) && lprod l == n &&
    (let T := tblOf drop l
     let pl := l.map Prod.fst
     pl.all (fun p => decide (0 < yOf l T p)) &&
     (let z := zP (uOf l T) pl.length pl
      let D := denL z
      let zs := z.map fun c : ℚ => (c * (D : ℚ)).num
      decide (0 < D) && z.all (fun c : ℚ => (c * (D : ℚ)).den == 1) && decide (zs.length ≤ K + 1) &&
        posL (hom zs K) && decide (0 < zs.sum)))

/-! ## Soundness -/

theorem mem_divsL_of_dvd : ∀ (l : List (ℕ × ℕ)), (∀ x ∈ l, x.1.Prime) → ∀ d, d ∣ lprod l → d ∈ divsL l
  | [], _, d, hd => by simp [lprod] at hd; simp [divsL, hd]
  | x :: r, hp, d, hd => by
    simp only [lprod, List.map_cons, List.prod_cons] at hd
    obtain ⟨k₁, k₂, h1, h2, rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨e, he, rfl⟩ := (Nat.dvd_prime_pow (hp x (by simp))).mp h1
    have := mem_divsL_of_dvd r (fun y hy => hp y (by simp [hy])) k₂ h2
    simp only [divsL, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨e, by omega, k₂, this, rfl⟩

theorem sum_toFinset_le_list (g : ℕ → ℕ) : ∀ (l : List ℕ), ∑ x ∈ l.toFinset, g x ≤ (l.map g).sum
  | [] => by simp
  | a :: l => by
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    have ih := sum_toFinset_le_list g l
    by_cases ha : a ∈ l.toFinset
    · rw [insert_eq_of_mem ha]; omega
    · rw [sum_insert ha]; omega

theorem evalL_num (z : List ℚ) (D : ℕ) (h : ∀ c ∈ z, (c * (D : ℚ)).den = 1) (t : ℝ) :
    evalL (z.map fun c : ℚ => (c * (D : ℚ)).num) t = D * evalQ z t := by
  induction z with
  | nil => simp [evalL, evalQ]
  | cons c z ih =>
    simp only [List.map_cons, evalL_cons, evalQ, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    have : ((c * D).num : ℚ) = c * D := Rat.intCast_num_of_den_eq_one (h c (by simp))
    have : (((c * D).num : ℤ) : ℝ) = (c : ℝ) * D := by exact_mod_cast this
    rw [this]; ring

/-- **Soundness of `slabCheck`** (Theorem B). -/
theorem not_covers_of_slabCheck {n : ℕ} {l : List (ℕ × ℕ)} {drop : List ℕ → ℕ} {K : ℕ}
    (h : slabCheck n l drop K = true) (S : CongSys) (hA : S.Admissible) (hdiv : ∀ i, S.m i ∣ n) :
    ¬ S.Covers := by
  classical
  simp only [slabCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hall, hnd⟩, hprod⟩, hrest⟩ := h
  obtain ⟨hy, hrest⟩ := hrest
  obtain ⟨⟨⟨⟨hD, hden⟩, hK⟩, hposL⟩, hsum⟩ := hrest
  have hp : ∀ x ∈ l, x.1.Prime := fun x hx => prime_of_primeB (hall x hx).1
  have hs : ∀ x ∈ l, 1 ≤ x.2 := fun x hx => (hall x hx).2
  subst hprod
  set N := lprod l
  set pl := l.map Prod.fst with hpl
  set T := tblOf drop l
  set φ := phiR drop pl
  obtain ⟨hexp, hPF⟩ := lprod_facts hp hs hnd
  have hN : N ≠ 0 := lprod_ne_zero l hp
  have hplp : ∀ p ∈ pl, p.Prime := fun p hp' => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp'; exact hp x hx
  -- `suppL` is the canonical list of the support
  have hsupp : ∀ d, d ≠ 0 → suppL pl d = canon pl d.primeFactors := fun d hd0 =>
    List.filter_congr fun p hp' => by
      have hpp := hplp p hp'
      by_cases hpd : p ∣ d
      · have : d % p = 0 := Nat.mod_eq_zero_of_dvd hpd
        simp [this, Nat.mem_primeFactors, hpp, hpd, hd0]
      · have : d % p ≠ 0 := fun h => hpd (Nat.dvd_of_mod_eq_zero h)
        simp [this, Nat.mem_primeFactors, hpd]
  -- `blkC = blk`
  have hblk : ∀ d, d ∣ N → blkC l d = blk N d := by
    intro d hd
    have hd0 : d ≠ 0 := fun h => hN (Nat.eq_zero_of_zero_dvd (h ▸ hd))
    unfold blkC blk Qt qL
    congr 1
    have hfilt : pl.toFinset.filter (· ∣ d) = d.primeFactors := by
      ext p
      simp only [mem_filter, List.mem_toFinset, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp', hpd⟩; exact ⟨hplp p hp', hpd, hd0⟩
      · rintro ⟨hpp, hpd, -⟩
        have : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpd.trans hd, hN⟩
        rw [hPF] at this
        exact ⟨List.mem_toFinset.mp this, hpd⟩
    rw [← hfilt, prod_filter, List.prod_toFinset _ hnd, hpl, List.map_map]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    simp only [Function.comp_apply]
    by_cases hxd : x.1 ∣ d
    · simp [hxd, Nat.mod_eq_zero_of_dvd hxd]
      rw [show N.factorization x.1 = x.2 from hexp x hx]
    · have : d % x.1 ≠ 0 := fun h => hxd (Nat.dvd_of_mod_eq_zero h)
      simp [hxd, this]
  -- `α_φ(I) ≤ lookT T (canon I)`
  have halpha : ∀ I : Finset ℕ, alphaN N φ I ≤ (lookT T (canon pl I) : ℚ) := by
    intro I
    rw [lookT_tblOf]
    unfold alphaN
    set L := (divsL l).filter (1 < ·)
    set g : ℕ → ℕ := fun m => if suppL pl (φ m) = canon pl I then blkC l (φ m) else 0
    set F := N.divisors.filter (fun m => 1 < m ∧ (φ m).primeFactors = I)
    have e1 : ∑ m ∈ F, (blk N (φ m) : ℚ) = ((∑ m ∈ F, g m : ℕ) : ℚ) := by
      push_cast
      refine sum_congr rfl fun m hm => ?_
      simp only [F, mem_filter, Nat.mem_divisors] at hm
      have hφN : φ m ∣ N := (phiR_dvd _ _ _).trans hm.1.1
      have hφ0 : φ m ≠ 0 := (Nat.lt_trans Nat.zero_lt_one (phiR_gt drop pl m hm.2.1)).ne'
      simp only [g, hsupp _ hφ0, hm.2.2, ite_true, hblk _ hφN]
    rw [e1]
    have hFL : F ⊆ L.toFinset := by
      intro m hm
      simp only [F, mem_filter, Nat.mem_divisors] at hm
      simp only [L, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨mem_divsL_of_dvd l hp m hm.1.1, hm.2.1⟩
    exact_mod_cast (sum_le_sum_of_subset hFL).trans (sum_toFinset_le_list g L)
  have hPeq : N.primeFactors = pl.toFinset := hPF
  have hplnd : pl.Nodup := hnd
  have hexpP : ∀ p ∈ pl, expOf l p = N.factorization p := by
    intro p hp'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp'
    rw [expOf_eq l hnd x hx, hexp x hx]
  have hcanon1 : ∀ p ∈ pl, canon pl {p} = [p] := fun p hp' => by
    have := canon_toFinset (List.singleton_sublist.mpr hp') hplnd
    simpa using this
  have hcanonP : ∀ I ⊆ pl.toFinset, ((canon pl I).map (yOf l T)).prod = ∏ p ∈ I, yOf l T p := by
    intro I hI
    have hnd' : (canon pl I).Nodup := hplnd.filter _
    rw [← List.prod_toFinset _ hnd']
    congr 1
    ext x
    simp only [canon, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hI h), h⟩⟩
  have hy0 : ∀ p ∈ N.primeFactors, 0 < yOf l T p := fun p hp' =>
    hy p (List.mem_toFinset.mp (hPeq ▸ hp'))
  have hyle : ∀ p ∈ N.primeFactors, yOf l T p ≤ (p : ℚ) ^ N.factorization p - alphaN N φ {p} := by
    intro p hp'
    have hpl' := List.mem_toFinset.mp (hPeq ▸ hp')
    have := halpha {p}
    rw [hcanon1 p hpl'] at this
    unfold yOf
    rw [hexpP p hpl']
    linarith
  have hu : ∀ I ∈ VS N.primeFactors, alphaN N φ I / ∏ p ∈ I, yOf l T p ≤ uOf l T (canon pl I) := by
    intro I hI
    have hIP : I ⊆ pl.toFinset := hPeq ▸ (mem_VS.mp hI).1
    unfold uOf
    rw [hcanonP I hIP]
    exact div_le_div_of_nonneg_right (halpha I) (prod_pos fun p hp' => hy0 p (hPeq ▸ hIP hp')).le
  have hZ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < ZG DisjR (fun I => ((uOf l T (canon pl I) : ℚ) : ℝ)) (VS N.primeFactors) t := by
    intro t ht
    rw [hPeq, ← evalQ_zP pl hplnd (uOf l T) t pl.length pl (List.Sublist.refl _) le_rfl]
    have h1 := evalL_pos_of_hom _ K hK hposL hsum t ht
    rw [evalL_num _ _ hden t] at h1
    have hD' : (0 : ℝ) < denL (zP (uOf l T) pl.length pl) := by exact_mod_cast hD
    exact pos_of_mul_pos_right h1 hD'.le
  exact S.not_covers_slabB hA hN hdiv φ (phiR_dvd drop pl) (phiR_gt drop pl) (yOf l T) hy0 hyle
    (fun I => uOf l T (canon pl I)) hu hZ

end Erdos7
