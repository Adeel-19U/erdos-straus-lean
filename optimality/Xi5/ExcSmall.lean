import Xi5.HardResidues

/-!
# The exceptional pairs for τ ≤ 13 are covered (brief 43)

Brief 39 (`Xi5/HardResidues.lean`) shows that for 1 ≤ τ ≤ 13 the point ξ_ℓ(τ) (τ at the prime ℓ,
1 at every other prime) and ξ_ℓ(τ⁻¹) lie in no witness class, for every prime ℓ outside a short
exceptional list, and claims nothing at the exceptional ℓ. For ℓ ≥ 5 (and ℓ ∤ τ) there are 26
exceptional pairs (τ, ℓ), so 52 points. Brief 47 found an explicit II1 or I4 witness for each
(`notes/consistency.md` §3 on `research-notes`). Here each is checked in Lean.

**The table** `excRows`: one row per point, with the witness `w` in `witOK` form. A Type II row
(2, a, b, e) is the class n ≡ −e (mod 4ab) with e ∣ a + b. A Type I row (1, a, b, c) is the class
4abc ∣ n(a + b) + c. The note's I(a, b, e) (ne ≡ −1 mod 4ab, e ∣ a + b) is the row
(1, a, b, (a + b)/e). The row also records the ℓ-part ℓ^j and the rest R of `w.modulus`, and the
residue r mod `w.modulus` that agrees with the point. `ExcRow.check`, run once by `decide +kernel`
over the whole table, checks these numbers and `witOK r`.

**Results.**
* `exc_covered`: for every row and every n that agrees with the row's point modulo `w.modulus`,
  `witOK (n % w.modulus) w.modulus w = true`. So the whole class of the point at that modulus
  lies in the witness class;
* `exc_not_noWitnessAt`, `exc_not_noWitnessAtInv`: for every pair (τ, ℓ) in `excPairs`, ξ_ℓ(τ)
  and ξ_ℓ(τ⁻¹) lie in a witness class (¬ `NoWitnessAt`, ¬ `NoWitnessAtInv`);
* `hard_iff_not_exc`, `hard_inv_iff_not_exc`: **the τ ≤ 13 picture is exact for ℓ ≥ 5**. For
  1 ≤ τ ≤ 13 and every prime ℓ ≥ 5 with ℓ ∤ τ, ξ_ℓ(τ) lies in no witness class iff
  (τ, ℓ) ∉ `excPairs`, and the same for ξ_ℓ(τ⁻¹). (Brief 39 gives "if", this file "only if".)

As everywhere in `Xi5`, this is about the covering method (which witness classes contain these
points), not about the conjecture itself.
-/

namespace Xi5

/-- One exceptional point: ξ_ℓ(τ) (`inv = false`) or ξ_ℓ(τ⁻¹) (`inv = true`), a witness `w`,
`w.modulus = ℓ^j · R` with ℓ ∤ R, and the residue `r` of the point modulo `w.modulus`. -/
structure ExcRow where
  τ : ℕ
  ℓ : ℕ
  inv : Bool
  w : Wit
  j : ℕ
  R : ℕ
  r : ℕ

/-- n agrees with the row's point modulo m. -/
def ExcRow.Agrees (x : ExcRow) (m n : ℕ) : Prop :=
  if x.inv then AgreesInvL x.ℓ x.τ m n else AgreesL x.ℓ x.τ m n

/-- The finite check for one row. -/
def ExcRow.check (x : ExcRow) : Bool :=
  [5, 7, 11, 13, 17, 19, 23, 47].contains x.ℓ && x.w.modulus == x.ℓ ^ x.j * x.R &&
    x.R % x.ℓ != 0 && Nat.gcd (x.ℓ ^ x.j) x.τ == 1 &&
    (if x.inv then (x.τ * x.r) % x.ℓ ^ x.j == 1 % x.ℓ ^ x.j
     else x.r % x.ℓ ^ x.j == x.τ % x.ℓ ^ x.j) &&
    x.r % x.R == 1 % x.R && witOK (x.r % x.w.modulus) x.w.modulus x.w

/-- The 52 exceptional points with ℓ ≥ 5, τ ≤ 13, and their witnesses (brief 47, §3). -/
def excRows : List ExcRow := [
  ⟨2, 5, false, (2, 1, 5, 3), 1, 4, 17⟩,
  ⟨2, 5, true, (1, 1, 5, 2), 1, 8, 33⟩,
  ⟨3, 5, false, (1, 1, 5, 2), 1, 8, 33⟩,
  ⟨3, 5, true, (2, 1, 5, 3), 1, 4, 17⟩,
  ⟨3, 7, false, (2, 1, 21, 11), 1, 12, 73⟩,
  ⟨3, 7, true, (1, 1, 21, 2), 1, 24, 145⟩,
  ⟨5, 7, false, (1, 1, 21, 2), 1, 24, 145⟩,
  ⟨5, 7, true, (2, 1, 21, 11), 1, 12, 73⟩,
  ⟨6, 7, false, (2, 1, 14, 15), 1, 8, 41⟩,
  ⟨6, 7, true, (2, 1, 14, 15), 1, 8, 41⟩,
  ⟨6, 13, false, (2, 1, 13, 7), 1, 4, 45⟩,
  ⟨6, 13, true, (1, 1, 13, 2), 1, 8, 89⟩,
  ⟨7, 5, false, (2, 1, 5, 3), 1, 4, 17⟩,
  ⟨7, 5, true, (1, 1, 5, 2), 1, 8, 33⟩,
  ⟨7, 11, false, (1, 1, 11, 4), 1, 16, 161⟩,
  ⟨7, 11, true, (2, 1, 11, 3), 1, 4, 41⟩,
  ⟨7, 23, false, (2, 2, 115, 39), 1, 40, 881⟩,
  ⟨7, 23, true, (1, 2, 115, 3), 1, 120, 1321⟩,
  ⟨8, 5, false, (1, 1, 5, 2), 1, 8, 33⟩,
  ⟨8, 5, true, (2, 1, 5, 3), 1, 4, 17⟩,
  ⟨8, 11, false, (2, 1, 11, 3), 1, 4, 41⟩,
  ⟨8, 11, true, (1, 1, 11, 4), 1, 16, 161⟩,
  ⟨8, 19, false, (1, 2, 19, 3), 1, 24, 217⟩,
  ⟨8, 19, true, (2, 2, 19, 7), 1, 8, 145⟩,
  ⟨10, 7, false, (2, 1, 21, 11), 1, 12, 73⟩,
  ⟨10, 7, true, (1, 1, 21, 2), 1, 24, 145⟩,
  ⟨10, 11, false, (2, 1, 22, 23), 1, 8, 65⟩,
  ⟨10, 11, true, (2, 1, 22, 23), 1, 8, 65⟩,
  ⟨10, 17, false, (2, 1, 34, 7), 1, 8, 129⟩,
  ⟨10, 17, true, (1, 1, 34, 5), 1, 40, 641⟩,
  ⟨10, 23, false, (1, 2, 115, 3), 1, 120, 1321⟩,
  ⟨10, 23, true, (2, 2, 115, 39), 1, 40, 881⟩,
  ⟨11, 13, false, (1, 1, 13, 2), 1, 8, 89⟩,
  ⟨11, 13, true, (2, 1, 13, 7), 1, 4, 45⟩,
  ⟨11, 17, false, (1, 1, 17, 6), 1, 24, 385⟩,
  ⟨11, 17, true, (2, 1, 17, 3), 1, 4, 65⟩,
  ⟨11, 23, false, (2, 1, 69, 35), 1, 12, 241⟩,
  ⟨11, 23, true, (1, 1, 69, 2), 1, 24, 481⟩,
  ⟨11, 47, false, (2, 3, 329, 83), 1, 84, 3865⟩,
  ⟨11, 47, true, (1, 3, 329, 4), 1, 336, 10417⟩,
  ⟨12, 5, false, (2, 1, 5, 3), 1, 4, 17⟩,
  ⟨12, 5, true, (1, 1, 5, 2), 1, 8, 33⟩,
  ⟨12, 7, false, (1, 1, 21, 2), 1, 24, 145⟩,
  ⟨12, 7, true, (2, 1, 21, 11), 1, 12, 73⟩,
  ⟨12, 17, false, (1, 1, 34, 5), 1, 40, 641⟩,
  ⟨12, 17, true, (2, 1, 34, 7), 1, 8, 129⟩,
  ⟨12, 19, false, (2, 2, 19, 7), 1, 8, 145⟩,
  ⟨12, 19, true, (1, 2, 19, 3), 1, 24, 217⟩,
  ⟨13, 5, false, (1, 1, 5, 2), 1, 8, 33⟩,
  ⟨13, 5, true, (2, 1, 5, 3), 1, 4, 17⟩,
  ⟨13, 7, false, (2, 1, 14, 15), 1, 8, 41⟩,
  ⟨13, 7, true, (2, 1, 14, 15), 1, 8, 41⟩]

/-- The 26 exceptional pairs (τ, ℓ) with 1 ≤ τ ≤ 13, ℓ ≥ 5 prime, ℓ ∤ τ (brief 39's lists). -/
def excPairs : List (ℕ × ℕ) :=
  [(2, 5), (3, 5), (3, 7), (5, 7), (6, 7), (6, 13), (7, 5), (7, 11), (7, 23), (8, 5), (8, 11), (8, 19),
   (10, 7), (10, 11), (10, 17), (10, 23), (11, 13), (11, 17), (11, 23), (11, 47), (12, 5), (12, 7),
   (12, 17), (12, 19), (13, 5), (13, 7)]

theorem excRows_check : excRows.all ExcRow.check = true := by decide +kernel

/-- Every pair has both of its rows. -/
theorem excPairs_rows : excPairs.all (fun p => excRows.any (fun x => x.τ == p.1 && x.ℓ == p.2 &&
    x.inv == false) && excRows.any (fun x => x.τ == p.1 && x.ℓ == p.2 && x.inv == true)) = true := by
  decide +kernel

/-! ## From the check to the class -/

theorem factorization_powL_mul {ℓ j R : ℕ} (hℓ : ℓ.Prime) (hR : ¬ ℓ ∣ R) :
    (ℓ ^ j * R).factorization ℓ = j := by
  have hR0 : R ≠ 0 := by rintro rfl; exact hR (dvd_zero ℓ)
  rw [Nat.factorization_mul (pow_ne_zero _ hℓ.ne_zero) hR0, Finsupp.add_apply,
    hℓ.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hR]
  simp

theorem prime_of_mem_list {ℓ : ℕ} (h : [5, 7, 11, 13, 17, 19, 23, 47].contains ℓ = true) :
    ℓ.Prime := by
  simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- For a checked row, n agrees with the point modulo `w.modulus` iff n ≡ r. -/
theorem ExcRow.agrees_iff {x : ExcRow} (hc : x.check = true) (n : ℕ) :
    x.Agrees x.w.modulus n ↔ n ≡ x.r [MOD x.w.modulus] := by
  simp only [ExcRow.check, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hmem, hM⟩, hR⟩, hg⟩, hT⟩, hr1⟩, -⟩ := hc
  have hℓ := prime_of_mem_list hmem
  have hRℓ : ¬ x.ℓ ∣ x.R := fun h => hR (Nat.mod_eq_zero_of_dvd h)
  have hcop : Nat.Coprime (x.ℓ ^ x.j) x.R :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hRℓ)
  have hfac := factorization_powL_mul (j := x.j) hℓ hRℓ
  have hdiv : x.ℓ ^ x.j * x.R / x.ℓ ^ x.j = x.R :=
    Nat.mul_div_cancel_left _ (pow_pos hℓ.pos _)
  have hr1' : x.r ≡ 1 [MOD x.R] := hr1
  rw [hM, ← Nat.modEq_and_modEq_iff_modEq_mul hcop]
  unfold ExcRow.Agrees AgreesL AgreesInvL
  rw [hfac, hdiv]
  cases hinv : x.inv
  · simp only [hinv, Bool.false_eq_true, ↓reduceIte] at hT ⊢
    have hT' : x.r ≡ x.τ [MOD x.ℓ ^ x.j] := beq_iff_eq.mp hT
    exact ⟨fun h => ⟨h.1.trans hT'.symm, h.2.trans hr1'.symm⟩,
      fun h => ⟨h.1.trans hT', h.2.trans hr1'⟩⟩
  · simp only [hinv, ↓reduceIte] at hT ⊢
    have hT' : x.τ * x.r ≡ 1 [MOD x.ℓ ^ x.j] := beq_iff_eq.mp hT
    refine ⟨fun h => ⟨Nat.ModEq.cancel_left_of_coprime hg (h.1.trans hT'.symm),
      h.2.trans hr1'.symm⟩, fun h => ⟨(h.1.mul_left _).trans hT', h.2.trans hr1'⟩⟩

/-- **The table.** For every row and every n agreeing with the row's point modulo the witness's
modulus, the witness passes `witOK` on the class of n. -/
theorem exc_covered : ∀ x ∈ excRows, ∀ n, x.Agrees x.w.modulus n →
    witOK (n % x.w.modulus) x.w.modulus x.w = true := by
  intro x hx n hn
  have hc : x.check = true := List.all_eq_true.mp excRows_check x hx
  have hn' := (ExcRow.agrees_iff hc n).mp hn
  have hw : witOK (x.r % x.w.modulus) x.w.modulus x.w = true := by
    simp only [ExcRow.check, Bool.and_eq_true] at hc; exact hc.2
  rw [hn']; exact hw

theorem modulus_pos_of_witOK {r M : ℕ} {w : Wit} (h : witOK r M w = true) : 0 < w.modulus := by
  obtain ⟨k, a, b, c⟩ := w
  simp only [witOK, Wit.modulus, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨ha, hb⟩, hc⟩, -⟩, -⟩ := h
  split
  · exact Nat.mul_pos (Nat.mul_pos (by norm_num) ha) hb
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) ha) hb) hc

/-- A checked row's point lies in a witness class. -/
theorem ExcRow.not_noWitness {x : ExcRow} (hx : x ∈ excRows) :
    ¬ (∀ M n, 0 < M → x.Agrees M n → ∀ w, witOK (n % M) M w = false) := by
  intro H
  have hc : x.check = true := List.all_eq_true.mp excRows_check x hx
  have hM : 0 < x.w.modulus := by
    simp only [ExcRow.check, Bool.and_eq_true] at hc; exact modulus_pos_of_witOK hc.2
  have := H x.w.modulus x.r hM ((ExcRow.agrees_iff hc x.r).mpr rfl) x.w
  rw [exc_covered x hx x.r ((ExcRow.agrees_iff hc x.r).mpr rfl)] at this
  exact Bool.noConfusion this

theorem exc_row_of_pair {τ ℓ : ℕ} (h : (τ, ℓ) ∈ excPairs) (inv : Bool) :
    ∃ x ∈ excRows, x.τ = τ ∧ x.ℓ = ℓ ∧ x.inv = inv := by
  have := List.all_eq_true.mp excPairs_rows _ h
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at this
  cases inv
  · obtain ⟨⟨x, hx, ⟨h1, h2⟩, h3⟩, -⟩ := this; exact ⟨x, hx, h1, h2, h3⟩
  · obtain ⟨-, ⟨x, hx, ⟨h1, h2⟩, h3⟩⟩ := this; exact ⟨x, hx, h1, h2, h3⟩

/-- Every exceptional pair: ξ_ℓ(τ) lies in a witness class. -/
theorem exc_not_noWitnessAt {τ ℓ : ℕ} (h : (τ, ℓ) ∈ excPairs) : ¬ NoWitnessAt ℓ τ := by
  obtain ⟨x, hx, rfl, rfl, hi⟩ := exc_row_of_pair h false
  intro H; apply ExcRow.not_noWitness hx
  intro M n hM hn; simp only [ExcRow.Agrees, hi, Bool.false_eq_true, ↓reduceIte] at hn
  exact H M n hM hn

/-- Every exceptional pair: ξ_ℓ(τ⁻¹) lies in a witness class. -/
theorem exc_not_noWitnessAtInv {τ ℓ : ℕ} (h : (τ, ℓ) ∈ excPairs) : ¬ NoWitnessAtInv ℓ τ := by
  obtain ⟨x, hx, rfl, rfl, hi⟩ := exc_row_of_pair h true
  intro H; apply ExcRow.not_noWitness hx
  intro M n hM hn; simp only [ExcRow.Agrees, hi, ↓reduceIte] at hn
  exact H M n hM hn

/-! ## The τ ≤ 13 picture is exact for ℓ ≥ 5 -/

/-- Outside `excPairs` (ℓ ≥ 5 prime, ℓ ∤ τ, 1 ≤ τ ≤ 13), both points are hard: brief 39's
theorems, collected. -/
theorem hard_of_not_exc {τ ℓ : ℕ} (h1 : 1 ≤ τ) (h13 : τ ≤ 13) (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ)
    (hτ : ¬ ℓ ∣ τ) (hE : (τ, ℓ) ∉ excPairs) : NoWitnessAt ℓ τ ∧ NoWitnessAtInv ℓ τ := by
  have ne : ∀ q, (τ, q) ∈ excPairs → ℓ ≠ q := fun q hq h => hE (h ▸ hq)
  have nd : ∀ q, q ∣ τ → ℓ ≠ q := fun q hq h => hτ (h ▸ hq)
  have hL : ∀ L : List ℕ, (∀ q ∈ L, q < 5 ∨ q ∣ τ ∨ (τ, q) ∈ excPairs) → ℓ ∉ L := by
    intro L hL hm
    rcases hL ℓ hm with h | h | h
    · omega
    · exact nd ℓ h rfl
    · exact ne ℓ h rfl
  have hge : ∀ L : List ℕ, (∀ q, 5 ≤ q → q < 11 → q.Prime → q ∈ L) →
      (∀ q ∈ L, q ∣ τ ∨ (τ, q) ∈ excPairs) → 11 ≤ ℓ := by
    intro L hc hL
    by_contra hlt
    have hm := hc ℓ h5 (by omega) hℓ
    rcases hL ℓ hm with h | h
    · exact nd ℓ h rfl
    · exact ne ℓ h rfl
  have pr : ∀ q, 5 ≤ q → q < 11 → q.Prime → q ∈ [5, 7] := by
    intro q h5 h11 hq
    interval_cases q <;> first | decide | norm_num at hq
  interval_cases τ
  · exact ⟨fun M n hM hn w => one_not_in_witness hℓ (hL _ (by decide)) hM hn w,
      fun M n hM hn w => one_inv_not_in_witness hℓ (hL _ (by decide)) hM hn w⟩
  · have h7 : 7 ≤ ℓ := by
      have h5' := ne 5 (by decide)
      by_contra h
      have h6 : ℓ = 6 := by omega
      subst h6; norm_num at hℓ
    exact ⟨fun M n hM hn w => two_not_in_witness hℓ h7 hM hn w,
      fun M n hM hn w => two_inv_not_in_witness hℓ h7 hM hn w⟩
  · have h11 := hge _ pr (by decide)
    exact ⟨fun M n hM hn w => three_not_in_witness hℓ h11 hM hn w,
      fun M n hM hn w => three_inv_not_in_witness hℓ h11 hM hn w⟩
  · exact ⟨fun M n hM hn w => four_not_in_witness hℓ (hL _ (by decide)) hM hn w,
      fun M n hM hn w => four_inv_not_in_witness hℓ (hL _ (by decide)) hM hn w⟩
  · have h11 := hge _ pr (by decide)
    exact ⟨fun M n hM hn w => five_not_in_witness hℓ h11 hM hn w,
      fun M n hM hn w => five_inv_not_in_witness hℓ h11 hM hn w⟩
  · exact ⟨fun M n hM hn w => six_not_in_witness hℓ (hL _ (by decide)) hM hn w,
      fun M n hM hn w => six_inv_not_in_witness hℓ (hL _ (by decide)) hM hn w⟩
  · exact ⟨fun M n hM hn w => seven_not_in_witness hℓ (hL _ (by decide)) hM hn w,
      fun M n hM hn w => seven_inv_not_in_witness hℓ (hL _ (by decide)) hM hn w⟩
  · exact ⟨fun M n hM hn w => eight_not_in_witness hℓ (hL _ (by decide)) hM hn w,
      fun M n hM hn w => eight_inv_not_in_witness hℓ (hL _ (by decide)) hM hn w⟩
  · exact ⟨fun M n hM hn w => nine_not_in_witness hℓ (hL _ (by decide)) hM hn w,
      fun M n hM hn w => nine_inv_not_in_witness hℓ (hL _ (by decide)) hM hn w⟩
  · exact ⟨fun M n hM hn w => ten_not_in_witness hℓ (hL _ (by decide)) hM hn w,
      fun M n hM hn w => ten_inv_not_in_witness hℓ (hL _ (by decide)) hM hn w⟩
  · exact ⟨fun M n hM hn w => eleven_not_in_witness hℓ (hL _ (by decide)) hM hn w,
      fun M n hM hn w => eleven_inv_not_in_witness hℓ (hL _ (by decide)) hM hn w⟩
  · exact ⟨fun M n hM hn w => twelve_not_in_witness hℓ (hL _ (by decide)) hM hn w,
      fun M n hM hn w => twelve_inv_not_in_witness hℓ (hL _ (by decide)) hM hn w⟩
  · have h2 : ℓ ≠ 2 := by omega
    exact ⟨fun M n hM hn w => thirteen_not_in_witness hℓ h2 (ne 5 (by decide)) (ne 7 (by decide))
        (nd 13 (dvd_refl _)) hM hn w,
      fun M n hM hn w => thirteen_inv_not_in_witness hℓ h2 (ne 5 (by decide)) (ne 7 (by decide))
        (nd 13 (dvd_refl _)) hM hn w⟩

/-- **Exactness, ξ_ℓ(τ).** For 1 ≤ τ ≤ 13 and every prime ℓ ≥ 5 with ℓ ∤ τ: ξ_ℓ(τ) lies in no
witness class iff (τ, ℓ) is not one of the 26 pairs in `excPairs`. -/
theorem hard_iff_not_exc {τ ℓ : ℕ} (h1 : 1 ≤ τ) (h13 : τ ≤ 13) (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ)
    (hτ : ¬ ℓ ∣ τ) : NoWitnessAt ℓ τ ↔ (τ, ℓ) ∉ excPairs :=
  ⟨fun H hE => exc_not_noWitnessAt hE H, fun hE => (hard_of_not_exc h1 h13 hℓ h5 hτ hE).1⟩

/-- **Exactness, ξ_ℓ(τ⁻¹).** The same for the inverse point. -/
theorem hard_inv_iff_not_exc {τ ℓ : ℕ} (h1 : 1 ≤ τ) (h13 : τ ≤ 13) (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ)
    (hτ : ¬ ℓ ∣ τ) : NoWitnessAtInv ℓ τ ↔ (τ, ℓ) ∉ excPairs :=
  ⟨fun H hE => exc_not_noWitnessAtInv hE H, fun hE => (hard_of_not_exc h1 h13 hℓ h5 hτ hE).2⟩

end Xi5
