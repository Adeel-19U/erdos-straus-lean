import Erdos7.BFF1Cert
import Erdos7.BFF2

/-!
# BFF condition II per `n`: the certificate `gCheck` (Brief 123)

Berger–Felzenbaum–Fraenkel, *Necessary condition for the existence of an incongruent covering system with odd
moduli II*, Acta Arith. 48 (1987) 73–79 (condition II, `bff2` in `BFF2.lean`); condition I is Acta Arith. 45 (1986)
375–379 (`bff1`).

`gCheck n l` checks, by one kernel computation, that the list `l = [(p₁, s₁), …, (p_k, s_k)]` is a factorisation
of `n` into distinct primes (verified by multiplication and trial division, as in `psiCheck`), that `k ≥ 5`, that
`p₂, …, p₅ ≠ 3`, and that `g(w̄, z̄) < 2` for the labelling `p_i = lab i` read off the list (`gList`, evaluated in
`ℚ`). Then `bff2` says no covering with distinct odd moduli `> 1` has lcm `n` (`not_covers_of_gCheck`). The
labelling used by `notes/e7/bff-data/bffcheck.py` is the increasing one (`p₁ = 3` whenever `3 ∣ n`).

`ExclII n` (`ψ(n) < 1`, or a valid labelling with `g < 2`) is the per-`n` exclusion used by the range search in
`BFF2Range.lean`.
-/

namespace Erdos7

open Finset

/-- `g(w̄, z̄)` (eq. II.1.11) for the labelled list `(p₁, s₁) :: (p₂, s₂) :: …`; `2` (no certificate) if `k < 5`. -/
def gList : List (ℕ × ℕ) → ℚ
  | x1 :: x2 :: x3 :: x4 :: x5 :: rest =>
    ((1 + xbar x1.1 x1.2) * ((x2 :: x3 :: x4 :: x5 :: rest).map fun x => 1 + zbarQ x.1 x.2).prod -
      xbar x1.1 x1.2 -
      (1 + xbar x1.1 x1.2 - z1barQ x1.1 x1.2) * ((x2 :: x3 :: x4 :: x5 :: rest).map fun x => zbarQ x.1 x.2).sum -
      z1barQ x1.1 x1.2 * (3 * zbarQ x2.1 x2.2 * zbarQ x3.1 x3.2 * zbarQ x4.1 x4.2 +
        3 * zbarQ x2.1 x2.2 * zbarQ x3.1 x3.2 * zbarQ x5.1 x5.2 +
        2 * zbarQ x2.1 x2.2 * zbarQ x4.1 x4.2 * zbarQ x5.1 x5.2 +
        zbarQ x3.1 x3.2 * zbarQ x4.1 x4.2 * zbarQ x5.1 x5.2))
  | _ => 2

/-- `lab i = p_i`, read off the list (`i ≥ 1`). -/
def labOf (l : List (ℕ × ℕ)) (i : ℕ) : ℕ := (l.getD (i - 1) (0, 0)).1

section
variable (x1 x2 x3 x4 x5 : ℕ × ℕ) (rest : List (ℕ × ℕ))
theorem labOf_1 : labOf (x1 :: x2 :: x3 :: x4 :: x5 :: rest) 1 = x1.1 := rfl
theorem labOf_2 : labOf (x1 :: x2 :: x3 :: x4 :: x5 :: rest) 2 = x2.1 := rfl
theorem labOf_3 : labOf (x1 :: x2 :: x3 :: x4 :: x5 :: rest) 3 = x3.1 := rfl
theorem labOf_4 : labOf (x1 :: x2 :: x3 :: x4 :: x5 :: rest) 4 = x4.1 := rfl
theorem labOf_5 : labOf (x1 :: x2 :: x3 :: x4 :: x5 :: rest) 5 = x5.1 := rfl
end

/-- The hypotheses of `bff2` on a labelling of the primes of `n`. -/
def ValidLab (n : ℕ) (lab : ℕ → ℕ) : Prop :=
  (∀ i ∈ Icc 1 5, lab i ∈ n.primeFactors) ∧ Set.InjOn lab (Icc 1 5 : Finset ℕ) ∧ (∀ i ∈ Icc 2 5, lab i ≠ 3)

/-- **Excluded by BFF I or II:** `ψ(n) < 1`, or `g(w̄, z̄) < 2` for some valid labelling. -/
def ExclII (n : ℕ) : Prop := psiN n < 1 ∨ ∃ lab, ValidLab n lab ∧ gN n lab < 2

/-- No covering with distinct odd moduli `> 1` has an lcm excluded by BFF I or II (Berger–Felzenbaum–Fraenkel
1986, 1987: `bff1`, `bff2`). -/
theorem CongSys.not_covers_of_exclII (S : CongSys) (hS : S.Covers) (hA : S.Admissible) (hO : S.OddModuli)
    {n : ℕ} (hn : S.lcmModuli = n) (h : ExclII n) : False := by
  rcases h with h | ⟨lab, ⟨h1, h2, h3⟩, hg⟩
  · exact not_covers_of_psiN_lt S hA hn h hS
  · subst hn
    have := bff2 S hS hA hO lab h1 h2 h3
    linarith

/-- Exponents and prime factors of `lprod l`. -/
theorem lprod_facts {l : List (ℕ × ℕ)} (hp : ∀ x ∈ l, x.1.Prime) (hs : ∀ x ∈ l, 1 ≤ x.2)
    (hnd : (l.map Prod.fst).Nodup) :
    (∀ x ∈ l, (lprod l).factorization x.1 = x.2) ∧ (lprod l).primeFactors = (l.map Prod.fst).toFinset := by
  have hfac := factorization_lprod l hp
  have hexp : ∀ x ∈ l, (lprod l).factorization x.1 = x.2 := by
    intro x hx
    rw [hfac]; exact sum_filter_key l hnd x hx
  refine ⟨hexp, ?_⟩
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, List.mem_toFinset, List.mem_map]
  constructor
  · intro hq
    by_contra hc
    apply hq
    rw [hfac, List.filter_eq_nil_iff.mpr (fun z hz h => hc ⟨z, hz, by simpa using h⟩)]
    rfl
  · rintro ⟨x, hx, rfl⟩
    rw [hexp x hx]; have := hs x hx; omega

/-- `gN` of `lprod l`, for the labelling read off `l`, is `gList l`. -/
theorem gN_lprod (x1 x2 x3 x4 x5 : ℕ × ℕ) (rest : List (ℕ × ℕ))
    (hp : ∀ x ∈ x1 :: x2 :: x3 :: x4 :: x5 :: rest, x.1.Prime)
    (hs : ∀ x ∈ x1 :: x2 :: x3 :: x4 :: x5 :: rest, 1 ≤ x.2)
    (hnd : ((x1 :: x2 :: x3 :: x4 :: x5 :: rest).map Prod.fst).Nodup) :
    gN (lprod (x1 :: x2 :: x3 :: x4 :: x5 :: rest)) (labOf (x1 :: x2 :: x3 :: x4 :: x5 :: rest)) =
      gList (x1 :: x2 :: x3 :: x4 :: x5 :: rest) := by
  set T := x2 :: x3 :: x4 :: x5 :: rest with hT
  set n := lprod (x1 :: T)
  obtain ⟨hexp, hPF⟩ := lprod_facts hp hs hnd
  have hndT : (T.map Prod.fst).Nodup := (List.nodup_cons.mp (by simpa using hnd)).2
  have hx1T : x1.1 ∉ T.map Prod.fst := (List.nodup_cons.mp (by simpa using hnd)).1
  have hE : n.primeFactors.erase x1.1 = (T.map Prod.fst).toFinset := by
    rw [hPF, List.map_cons, List.toFinset_cons, erase_insert (by simpa using hx1T)]
  have eT : ∀ x ∈ T, n.factorization x.1 = x.2 := fun x hx => hexp x (List.mem_cons_of_mem _ hx)
  have hP : ∏ q ∈ n.primeFactors.erase x1.1, (1 + zbarQ q (n.factorization q)) =
      (T.map fun x => 1 + zbarQ x.1 x.2).prod := by
    rw [hE, List.prod_toFinset _ hndT, List.map_map]
    congr 1
    exact List.map_congr_left fun x hx => by simp [eT x hx]
  have hS : ∑ q ∈ n.primeFactors.erase x1.1, zbarQ q (n.factorization q) =
      (T.map fun x => zbarQ x.1 x.2).sum := by
    rw [hE, List.sum_toFinset _ hndT, List.map_map]
    congr 1
    exact List.map_congr_left fun x hx => by simp [eT x hx]
  have e1 : n.factorization x1.1 = x1.2 := hexp x1 (by simp)
  have e2 : n.factorization x2.1 = x2.2 := eT x2 (by simp [hT])
  have e3 : n.factorization x3.1 = x3.2 := eT x3 (by simp [hT])
  have e4 : n.factorization x4.1 = x4.2 := eT x4 (by simp [hT])
  have e5 : n.factorization x5.1 = x5.2 := eT x5 (by simp [hT])
  have l1 : labOf (x1 :: T) 1 = x1.1 := rfl
  have l2 : labOf (x1 :: T) 2 = x2.1 := rfl
  have l3 : labOf (x1 :: T) 3 = x3.1 := rfl
  have l4 : labOf (x1 :: T) 4 = x4.1 := rfl
  have l5 : labOf (x1 :: T) 5 = x5.1 := rfl
  unfold gN g1N zLab
  simp only [l1, l2, l3, l4, l5, e1, e2, e3, e4, e5, hP, hS, mem_Icc]
  simp only [hT, gList]
  norm_num

/-- **The per-`n` certificate for BFF II.** -/
def gCheck (n : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  l.all (fun x => primeB x.1 && decide (1 ≤ x.2)) && decide ((l.map Prod.fst).Nodup) && lprod l == n &&
    [1, 2, 3, 4].all (fun i => (l.getD i (0, 0)).1 != 3) && decide (gList l < 2)

/-- **Soundness of `gCheck`:** a valid labelling with `g < 2`. -/
theorem exclII_of_gCheck {n : ℕ} {l : List (ℕ × ℕ)} (h : gCheck n l = true) : ExclII n := by
  simp only [gCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hall, hnd⟩, hprod⟩, h3⟩, hg⟩ := h
  have hp : ∀ x ∈ l, x.1.Prime := fun x hx => prime_of_primeB (hall x hx).1
  have hs : ∀ x ∈ l, 1 ≤ x.2 := fun x hx => (hall x hx).2
  subst hprod
  match l, hp, hs, hnd, h3, hg with
  | x1 :: x2 :: x3 :: x4 :: x5 :: rest, hp, hs, hnd, h3, hg =>
    right
    refine ⟨labOf (x1 :: x2 :: x3 :: x4 :: x5 :: rest), ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [(lprod_facts hp hs hnd).2]
      intro i hi
      simp only [mem_Icc] at hi
      rw [List.mem_toFinset]
      obtain ⟨hi1, hi2⟩ := hi
      interval_cases i <;> simp [labOf_1, labOf_2, labOf_3, labOf_4, labOf_5]
    · intro i hi j hj hij
      simp only [coe_Icc, Set.mem_Icc] at hi hj
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      obtain ⟨⟨h12, h13, h14, h15, -⟩, ⟨h23, h24, h25, -⟩, ⟨h34, h35, -⟩, ⟨h45, -⟩, -⟩ := hnd
      obtain ⟨hi1, hi2⟩ := hi
      obtain ⟨hj1, hj2⟩ := hj
      interval_cases i <;> interval_cases j <;> simp only [labOf_1, labOf_2, labOf_3, labOf_4, labOf_5] at hij <;>
        omega
    · have g : ∀ k ∈ [1, 2, 3, 4], ((x1 :: x2 :: x3 :: x4 :: x5 :: rest).getD k (0, 0)).1 ≠ 3 := fun k hk => by
        simpa using h3 k hk
      have g2 : x2.1 ≠ 3 := g 1 (by simp)
      have g3 : x3.1 ≠ 3 := g 2 (by simp)
      have g4 : x4.1 ≠ 3 := g 3 (by simp)
      have g5 : x5.1 ≠ 3 := g 4 (by simp)
      intro i hi
      simp only [mem_Icc] at hi
      obtain ⟨hi1, hi2⟩ := hi
      interval_cases i <;> simp only [labOf_2, labOf_3, labOf_4, labOf_5] <;> assumption
    · rw [gN_lprod x1 x2 x3 x4 x5 rest hp hs hnd]; exact hg
  | [], _, _, _, _, hg => simp [gList] at hg
  | [_], _, _, _, _, hg => simp [gList] at hg
  | [_, _], _, _, _, _, hg => simp [gList] at hg
  | [_, _, _], _, _, _, _, hg => simp [gList] at hg
  | [_, _, _, _], _, _, _, _, hg => simp [gList] at hg

/-- No covering with distinct odd moduli `> 1` has lcm `n` when `gCheck n l` passes (BFF 1987, condition II). -/
theorem CongSys.not_covers_of_gCheck (S : CongSys) (hA : S.Admissible) (hO : S.OddModuli) {n : ℕ}
    (hn : S.lcmModuli = n) {l : List (ℕ × ℕ)} (h : gCheck n l = true) : ¬ S.Covers := fun hS =>
  S.not_covers_of_exclII hS hA hO hn (exclII_of_gCheck h)

/-- `g(11,486,475) = 2713/1430 ≈ 1.897 < 2` (labelling `3, 5, 7, 11, 13`); `ψ(11,486,475) + 1 ≈ 2.092`, so BFF I
alone does not exclude it. -/
theorem gCheck_11486475 : gCheck 11486475 [(3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] = true := by
  decide +kernel

theorem gList_11486475 : gList [(3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] = 2713 / 1430 := by
  decide +kernel

/-- **No covering with distinct odd moduli `> 1` has lcm `11,486,475 = 3³·5²·7·11·13·17`** (excluded by BFF II,
not by BFF I). -/
theorem not_covers_lcm_11486475 (S : CongSys) (hA : S.Admissible) (hO : S.OddModuli)
    (hn : S.lcmModuli = 11486475) : ¬ S.Covers :=
  S.not_covers_of_gCheck hA hO hn gCheck_11486475

end Erdos7
