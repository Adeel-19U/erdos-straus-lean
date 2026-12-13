import Erdos7.Basic

/-!
# The density lemma and the 945 floor for odd coverings

All proofs in this file are our own (nothing is ported from Mian–Siddique's `centurion`).

* `card_filter_modEq_le`: at most `L / m` of `0, …, L - 1` lie in one residue class mod `m` (for `m ∣ L`).
* `lcm_le_sum_div`: **density lemma.** If `S` covers `ℤ` and `L` is the lcm of its moduli, then
  `L ≤ ∑ᵢ L / mᵢ` (count the residues `0, …, L - 1`). Equivalently `1 ≤ ∑ᵢ 1 / mᵢ` (`one_le_sum_inv`).
* `sum_div_add_le_sigma`: for distinct moduli `> 1` (all dividing `L`), `∑ᵢ L / mᵢ + L ≤ σ(L)`.
* `two_mul_lcm_le_sigma`: hence every covering with distinct moduli `> 1` has `2 L ≤ σ(L)` (`L` is not deficient).
* `ge_945_of_odd_of_two_mul_le_sigma`: no odd `L < 945` has `2 L ≤ σ(L)` (kernel check, `decide +kernel`).
* `odd_covering_lcm_ge_945`: **every odd covering has lcm `≥ 945`.**

The second half records literature results as `Prop`s, with references. They are **not proved here and are not
axioms**; nothing in this file assumes them, except the explicitly conditional corollaries at the end, which take
the statement as a hypothesis.
-/

namespace Erdos7

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-! ## Counting one residue class in `[0, L)` -/

/-- If `m ∣ L`, at most `L / m` of the numbers `0, …, L - 1` are `≡ a (mod m)`. -/
theorem card_filter_modEq_le (L m : ℕ) (hmL : m ∣ L) (a : ℤ) :
    ((range L).filter (fun x : ℕ => (x : ℤ) ≡ a [ZMOD (m : ℤ)])).card ≤ L / m := by
  calc ((range L).filter (fun x : ℕ => (x : ℤ) ≡ a [ZMOD (m : ℤ)])).card
      ≤ (range (L / m)).card := by
        apply Finset.card_le_card_of_injOn (fun x => x / m)
        · intro x hx
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx
          simp only [coe_range, Set.mem_Iio]
          exact Nat.div_lt_div_of_lt_of_dvd hmL hx.1
        · intro x hx y hy hxy
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx hy
          have h1 : x % m = y % m := Int.natCast_modEq_iff.mp (hx.2.trans hy.2.symm)
          simp only at hxy
          rw [← Nat.div_add_mod x m, ← Nat.div_add_mod y m, hxy, h1]
    _ = L / m := card_range _

/-! ## The density lemma -/

/-- Every modulus divides the lcm. -/
theorem CongSys.dvd_lcmModuli (S : CongSys) (i : Fin S.n) : S.m i ∣ S.lcmModuli :=
  Finset.dvd_lcm (Finset.mem_univ i)

/-- **Density lemma** (counting on `ℤ / L`): if `S` covers `ℤ` and `L` is the lcm of its moduli, then
`L ≤ ∑ᵢ L / mᵢ`. No hypothesis on the moduli is needed (if some modulus is `0` then `L = 0`). -/
theorem lcm_le_sum_div (S : CongSys) (hS : S.Covers) :
    S.lcmModuli ≤ ∑ i, S.lcmModuli / S.m i := by
  set L := S.lcmModuli with hLdef
  rcases Nat.eq_zero_or_pos L with hL | hL
  · rw [hL]; exact Nat.zero_le _
  have hpos : ∀ i, 0 < S.m i := fun i => Nat.pos_of_dvd_of_pos (S.dvd_lcmModuli i) hL
  calc L = (range L).card := (card_range L).symm
    _ ≤ (univ.biUnion fun i =>
          (range L).filter (fun x : ℕ => (x : ℤ) ≡ S.a i [ZMOD (S.m i : ℤ)])).card := by
        apply card_le_card
        intro x hx
        obtain ⟨i, hi⟩ := hS x
        simp only [mem_biUnion, mem_filter, mem_univ, true_and]
        exact ⟨i, hx, hi⟩
    _ ≤ ∑ i, ((range L).filter (fun x : ℕ => (x : ℤ) ≡ S.a i [ZMOD (S.m i : ℤ)])).card :=
        card_biUnion_le
    _ ≤ ∑ i, L / S.m i :=
        sum_le_sum fun i _ => card_filter_modEq_le L (S.m i) (S.dvd_lcmModuli i) (S.a i)

/-- The density lemma in its usual form: the reciprocals of the moduli of a covering sum to at least `1`. -/
theorem one_le_sum_inv (S : CongSys) (hS : S.Covers) (hpos : ∀ i, 0 < S.m i) :
    1 ≤ ∑ i, (1 : ℚ) / S.m i := by
  set L := S.lcmModuli
  have hL : 0 < L := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    rw [show L = S.lcmModuli from rfl, CongSys.lcmModuli, Finset.lcm_eq_zero_iff] at h0
    obtain ⟨i, -, hi⟩ := h0
    exact (hpos i).ne' hi
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL
  have key : (L : ℚ) ≤ ∑ i, ((L / S.m i : ℕ) : ℚ) := by exact_mod_cast lcm_le_sum_div S hS
  have hcast : ∀ i, ((L / S.m i : ℕ) : ℚ) = L * ((1 : ℚ) / S.m i) := by
    intro i
    rw [Nat.cast_div (S.dvd_lcmModuli i) (by exact_mod_cast (hpos i).ne')]
    ring
  simp only [hcast, ← Finset.mul_sum] at key
  by_contra hlt
  push Not at hlt
  have := mul_lt_mul_of_pos_left hlt hLq
  linarith

/-! ## From the density lemma to `σ` -/

/-- For distinct moduli `> 1`, the terms `L / mᵢ` are `L / d` for distinct divisors `d > 1` of `L`, so
`∑ᵢ L / mᵢ + L ≤ ∑_{d ∣ L} L / d = σ(L)`. -/
theorem sum_div_add_le_sigma (S : CongSys) (hA : S.Admissible) (hL : S.lcmModuli ≠ 0) :
    ∑ i, S.lcmModuli / S.m i + S.lcmModuli ≤ σ 1 S.lcmModuli := by
  set L := S.lcmModuli
  have h1 : ∑ i, L / S.m i = ∑ d ∈ univ.image S.m, L / d :=
    (Finset.sum_image (fun i _ j _ h => hA.1 h)).symm
  have hsub : univ.image S.m ⊆ L.divisors.erase 1 := by
    intro d hd
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_erase.mpr ⟨(hA.2 i).ne', Nat.mem_divisors.mpr ⟨S.dvd_lcmModuli i, hL⟩⟩
  have h2 : ∑ d ∈ univ.image S.m, L / d ≤ ∑ d ∈ L.divisors.erase 1, L / d :=
    Finset.sum_le_sum_of_subset hsub
  have h3 : ∑ d ∈ L.divisors.erase 1, L / d + L / 1 = ∑ d ∈ L.divisors, L / d :=
    Finset.sum_erase_add _ _ (Nat.one_mem_divisors.mpr hL)
  have h4 : ∑ d ∈ L.divisors, L / d = σ 1 L := by
    rw [sigma_one_apply]
    exact Nat.sum_div_divisors L id
  rw [Nat.div_one] at h3
  omega

/-- **Every covering with distinct moduli `> 1` has non-deficient lcm:** `2 L ≤ σ(L)`. -/
theorem two_mul_lcm_le_sigma (S : CongSys) (hS : S.Covers) (hA : S.Admissible) :
    2 * S.lcmModuli ≤ σ 1 S.lcmModuli := by
  by_cases hL : S.lcmModuli = 0
  · rw [hL]; simp
  have h1 := lcm_le_sum_div S hS
  have h2 := sum_div_add_le_sigma S hA hL
  omega

/-! ## The least odd non-deficient number is 945 -/

/-- `sdiv n k = ∑_{1 ≤ d ≤ k, d ∣ n} d`, by plain recursion (so the kernel can evaluate it quickly). -/
def sdiv (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sdiv n k + if n % (k + 1) = 0 then k + 1 else 0

theorem sdiv_eq_sum (n k : ℕ) :
    sdiv n k = ∑ i ∈ range k, if (1 + i) ∣ n then 1 + i else 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, sdiv, Nat.add_comm 1 k]
    by_cases h : n % (k + 1) = 0 <;> simp [h, Nat.dvd_iff_mod_eq_zero]

theorem sigma_one_eq_sdiv (n : ℕ) : σ 1 n = sdiv n n := by
  rw [sigma_one_apply, sdiv_eq_sum, Nat.divisors, Finset.sum_filter, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]

/-- `chkOdd N = true` iff every odd `L < N` has `σ(L) < 2 L` (checked with `sdiv`). -/
def chkOdd : ℕ → Bool
  | 0 => true
  | L + 1 => chkOdd L && (L % 2 == 0 || Nat.ble (sdiv L L + 1) (2 * L))

theorem chkOdd_spec (N : ℕ) (h : chkOdd N = true) (L : ℕ) (hL : L < N) (hodd : L % 2 = 1) :
    sdiv L L < 2 * L := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [chkOdd, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hL with hlt | rfl
    · exact ih h.1 hlt
    · rcases h.2 with h2 | h2
      · omega
      · omega

theorem chkOdd_945 : chkOdd 945 = true := by decide +kernel

/-- **No odd number below 945 is non-deficient**: an odd `L` with `2 L ≤ σ(L)` has `L ≥ 945`. -/
theorem ge_945_of_odd_of_two_mul_le_sigma (L : ℕ) (hodd : Odd L) (h : 2 * L ≤ σ 1 L) : 945 ≤ L := by
  by_contra hlt
  push Not at hlt
  have := chkOdd_spec 945 chkOdd_945 L hlt (Nat.odd_iff.mp hodd)
  rw [sigma_one_eq_sdiv] at h
  omega

/-- 945 is non-deficient (`σ(945) = 1920 ≥ 1890`), so the floor is sharp for the density test (not, of course,
for coverings: no covering with lcm 945 exists, but that is not proved here). -/
theorem two_mul_945_le_sigma : 2 * 945 ≤ σ 1 945 := by
  rw [sigma_one_eq_sdiv]; decide +kernel

/-! ## Odd coverings -/

/-- The lcm of odd moduli is odd. -/
theorem CongSys.odd_lcmModuli (S : CongSys) (hO : S.OddModuli) : Odd S.lcmModuli := by
  have hprod : Odd (∏ i, S.m i) :=
    Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one (fun i _ => hO i)
  exact hprod.of_dvd_nat (Finset.lcm_dvd_prod _ _)

/-- **Every odd covering has lcm at least 945** (the least odd non-deficient number). -/
theorem odd_covering_lcm_ge_945 (S : CongSys) (hS : S.Covers) (hA : S.Admissible) (hO : S.OddModuli) :
    945 ≤ S.lcmModuli :=
  ge_945_of_odd_of_two_mul_le_sigma _ (S.odd_lcmModuli hO) (two_mul_lcm_le_sigma S hS hA)

/-! ## Literature results, stated only

Each of the following is a `def … : Prop`. They are **not proved in this project and are not axioms.** References
are as checked in `notes/e7/literature.md` (branch `research-notes`, Brief 96); see that note for which parts were
read in the paper and which are second-hand. "Distinct covering" = covering system with distinct moduli `> 1`
(our `Covers ∧ Admissible`). -/

/-- **Hough–Nielsen**, Theorem 1: every covering system with distinct moduli `> 1` has a modulus divisible by 2 or
by 3. R. D. Hough and P. P. Nielsen, *Covering systems with restricted divisibility*, Duke Math. J. **168** (2019),
no. 17, 3261–3295; arXiv:1703.02133. (Also reproved by BBMST, Invent. Math. 2022, via Theorem 1.4.) -/
def HoughNielsenStatement : Prop :=
  ∀ S : CongSys, S.Covers → S.Admissible → ∃ i, 2 ∣ S.m i ∨ 3 ∣ S.m i

/-- **Balister–Bollobás–Morris–Sahasrabudhe–Tiba**, square-free case, Theorem 1.1: a covering system with distinct
square-free moduli `> 1` has an even modulus; so there is no odd covering with square-free moduli.
P. Balister, B. Bollobás, R. Morris, J. Sahasrabudhe and M. Tiba, *The Erdős–Selfridge problem with square-free
moduli*, Algebra & Number Theory **15** (2021), no. 3, 609–626; arXiv:1901.11465. -/
def BBMSTSquarefreeStatement : Prop :=
  ∀ S : CongSys, S.Covers → S.Admissible → (∀ i, Squarefree (S.m i)) → ∃ i, 2 ∣ S.m i

/-- **Balister–Bollobás–Morris–Sahasrabudhe–Tiba**, Theorem 1.4 (as summarised in the literature note; the exact
wording was not re-read): for a covering with distinct moduli `> 1`, the lcm is even, or some modulus is divisible
by 9, or some modulus is divisible by 3 and some (possibly other) modulus by 5.
P. Balister, B. Bollobás, R. Morris, J. Sahasrabudhe and M. Tiba, *On the Erdős covering problem: the density of the
uncovered set*, Invent. Math. **228** (2022), 377–414; arXiv:1811.03547. -/
def BBMSTLcmStatement : Prop :=
  ∀ S : CongSys, S.Covers → S.Admissible →
    2 ∣ S.lcmModuli ∨ (∃ i, 9 ∣ S.m i) ∨ ((∃ i, 3 ∣ S.m i) ∧ ∃ j, 5 ∣ S.m j)

/-- **Dai–Li–Li–Yi**, Theorem 1.1 (preprint, computer-assisted, not refereed): the lcm of the moduli of an odd
covering is divisible by 45. *On the moduli of distinct covering systems*, arXiv:2611.15110 (v1, 11 Nov 2026). -/
def DaiLiLiYi45Statement : Prop :=
  ∀ S : CongSys, S.Covers → S.Admissible → S.OddModuli → 45 ∣ S.lcmModuli

/-- **Dai–Li–Li–Yi**, Theorem 1.2 (same preprint, same caveats): an odd covering has a modulus `≤ 9`. -/
def DaiLiLiYiMinModulusStatement : Prop :=
  ∀ S : CongSys, S.Covers → S.Admissible → S.OddModuli → ∃ i, S.m i ≤ 9

/-- **Mian–Siddique**: every odd covering has lcm `> 10000`. Proved in Lean 4.30 in their repository
github.com/ibrahimmian36/centurion (theorem `odd_covering_lcm_gt_10000`, standard axioms), arXiv:2607.25628.
Not imported or re-proved here; stated for reference. -/
def MianSiddiqueStatement : Prop :=
  ∀ S : CongSys, S.Covers → S.Admissible → S.OddModuli → 10000 < S.lcmModuli

/-! ### Conditional corollaries (each takes the literature statement as a hypothesis) -/

/-- Assuming Hough–Nielsen, every odd covering has a modulus divisible by 3, hence `3 ∣ lcm`. -/
theorem three_dvd_lcm_of_houghNielsen (hHN : HoughNielsenStatement) (S : CongSys) (hS : S.Covers)
    (hA : S.Admissible) (hO : S.OddModuli) : 3 ∣ S.lcmModuli := by
  obtain ⟨i, hi⟩ := hHN S hS hA
  rcases hi with h2 | h3
  · exact absurd h2 (Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp (hO i)))
  · exact h3.trans (S.dvd_lcmModuli i)

/-- Assuming the BBMST square-free theorem, every odd covering has a modulus that is not square-free. -/
theorem exists_not_squarefree_of_BBMST (hB : BBMSTSquarefreeStatement) (S : CongSys) (hS : S.Covers)
    (hA : S.Admissible) (hO : S.OddModuli) : ∃ i, ¬ Squarefree (S.m i) := by
  by_contra h
  push Not at h
  obtain ⟨i, hi⟩ := hB S hS hA h
  exact Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp (hO i)) hi

end Erdos7
