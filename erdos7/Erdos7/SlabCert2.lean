import Erdos7.SlabRange

/-!
# A leaner Theorem B certificate: `slabCheck2` (Brief 144)

`slabCheck` (Brief 129) runs the least-prime recursion `zP` with `ū = uOf l T`, and every call of `uOf` scans the
association-list table `T` (keyed by lists of primes) once for `α_φ(I)` and once per prime of `I` for `y_p`. With 8
primes that is about 4,100 calls of `uOf` on a 255-key table, and the kernel runs out of memory (Brief 140).

`slabCheck2` computes `ū` once per sub-list of the primes (`uTabL`, 256 calls of `uOf` for 8 primes), stores the
values in a list indexed by a binary code of the sub-list (`codeL`, first prime = highest bit), and runs `zP` on the
lookup `uLk` (a walk down that list). The index is not proved correct: instead the check verifies
`uOf l T s ≤ uLk l T s` for every sub-list `s` (`sublistsC`), which is all the soundness proof needs (Theorem B only
uses upper bounds for `ū`). The rest is `slabCheck` unchanged; `not_covers_of_slabCheck2` is its soundness proof with
that one extra step.
-/

namespace Erdos7

open Finset

set_option linter.unusedSectionVars false

/-- All sub-lists of a list; the sub-lists without the head come first. -/
def sublistsC : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: r => sublistsC r ++ (sublistsC r).map (a :: ·)

theorem mem_sublistsC {s l : List ℕ} (h : s.Sublist l) : s ∈ sublistsC l := by
  induction h with
  | slnil => simp [sublistsC]
  | cons a _ ih => simp only [sublistsC, List.mem_append, List.mem_map]; exact Or.inl ih
  | cons_cons a _ ih => simp only [sublistsC, List.mem_append, List.mem_map]; exact Or.inr ⟨_, ih, rfl⟩

/-- The binary code of a sub-list `S` of `pl`: the first prime of `pl` is the highest bit. With this code the
position of `S` in `sublistsC pl` is `codeL pl S` (not needed for soundness, which is checked instead). -/
def codeL : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | p :: r, S => (if S.contains p then 2 ^ r.length else 0) + codeL r S

/-- `ū` on every sub-list of the primes, in the order of `sublistsC`. -/
def uTabL (l : List (ℕ × ℕ)) (T : List (List ℕ × ℕ)) : List ℚ := (sublistsC (l.map Prod.fst)).map (uOf l T)

/-- `ū` by table lookup. -/
def uLk (l : List (ℕ × ℕ)) (T : List (List ℕ × ℕ)) (k : List ℕ) : ℚ :=
  (uTabL l T).getD (codeL (l.map Prod.fst) k) 0

/-- **The per-`n` certificate for Theorem B, with `ū` tabulated.** -/
def slabCheck2 (n : ℕ) (l : List (ℕ × ℕ)) (drop : List ℕ → ℕ) (K : ℕ) : Bool :=
  l.all (fun x => primeB x.1 && decide (1 ≤ x.2)) && decide ((l.map Prod.fst).Nodup) && lprod l == n &&
    (let T := tblOf drop l
     let pl := l.map Prod.fst
     pl.all (fun p => decide (0 < yOf l T p)) &&
     (sublistsC pl).all (fun s => decide (uOf l T s ≤ uLk l T s)) &&
     (let z := zP (uLk l T) pl.length pl
      let D := denL z
      let zs := z.map fun c : ℚ => (c * (D : ℚ)).num
      decide (0 < D) && z.all (fun c : ℚ => (c * (D : ℚ)).den == 1) && decide (zs.length ≤ K + 1) &&
        posL (hom zs K) && decide (0 < zs.sum)))

/-- **Soundness of `slabCheck2`** (Theorem B). -/
theorem not_covers_of_slabCheck2 {n : ℕ} {l : List (ℕ × ℕ)} {drop : List ℕ → ℕ} {K : ℕ}
    (h : slabCheck2 n l drop K = true) (S : CongSys) (hA : S.Admissible) (hdiv : ∀ i, S.m i ∣ n) :
    ¬ S.Covers := by
  classical
  simp only [slabCheck2, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hall, hnd⟩, hprod⟩, hrest⟩ := h
  obtain ⟨⟨hy, hUA⟩, hrest⟩ := hrest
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
  have hu : ∀ I ∈ VS N.primeFactors, alphaN N φ I / ∏ p ∈ I, yOf l T p ≤ uLk l T (canon pl I) := by
    intro I hI
    have hIP : I ⊆ pl.toFinset := hPeq ▸ (mem_VS.mp hI).1
    refine le_trans ?_ (hUA _ (mem_sublistsC (List.filter_sublist)))
    unfold uOf
    rw [hcanonP I hIP]
    exact div_le_div_of_nonneg_right (halpha I) (prod_pos fun p hp' => hy0 p (hPeq ▸ hIP hp')).le
  have hZ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < ZG DisjR (fun I => ((uLk l T (canon pl I) : ℚ) : ℝ)) (VS N.primeFactors) t := by
    intro t ht
    rw [hPeq, ← evalQ_zP pl hplnd (uLk l T) t pl.length pl (List.Sublist.refl _) le_rfl]
    have h1 := evalL_pos_of_hom _ K hK hposL hsum t ht
    rw [evalL_num _ _ hden t] at h1
    have hD' : (0 : ℝ) < denL (zP (uLk l T) pl.length pl) := by exact_mod_cast hD
    exact pos_of_mul_pos_right h1 hD'.le
  exact S.not_covers_slabB hA hN hdiv φ (phiR_dvd drop pl) (phiR_gt drop pl) (yOf l T) hy0 hyle
    (fun I => uLk l T (canon pl I)) hu hZ

theorem slabGood_of_check2 {n : ℕ} {l : List (ℕ × ℕ)} {drop : List ℕ → ℕ} {K : ℕ}
    (h : slabCheck2 n l drop K = true) : SlabGood n :=
  fun S hA hdiv => not_covers_of_slabCheck2 h S hA hdiv

end Erdos7
