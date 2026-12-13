import Optimality.GFamily

/-!
# The G side of the hard-primes table in Lean (Brief 48)

`notes/hard-primes.md` (Brief 22, §4, on `research-notes`) lists, for each prime 11 ≤ ℓ ≤ 61, the
residues G_ℓ mod ℓ covered by one G_ℓ witness (Theorem 1 of the note, `GFamily.lean`). This file
proves that table, and adds ℓ = 5, 7 (not in the note's table; same definition):

* `G_table_ℓ` (one theorem per prime 5 ≤ ℓ ≤ 61) [Lean]: for every residue r in the listed `Finset`
  and every n ≡ 1 (mod 24) with n ≡ r (mod ℓ), `ES n`. The witness is the note's (for ℓ = 5, 7: the
  one with least ab), stored in `gTable ℓ` and checked by `decide` against the hypotheses of
  `G_family_II_witOK_of_coprime` / `G_family_I_witOK_of_coprime` (`gEntryOK`); `gEntry_sound` also
  gives the `witOK` check itself.
* `gSet_eq_ℓ` [Lean]: the listed `Finset` is exactly G_ℓ as the note defines it: all −e and −1/e mod ℓ
  over k ∈ {1, 2, 3, 6}, a·b = kℓ with ℓ ∣ b, e ∣ a + b, e ≡ −1 (mod 4k) (`gEnum`, `gSet`). So the
  table has neither missing nor extra residues.

Nothing here is about the W or P columns of the note's table.
-/

namespace ErdosStrausOptimality.GTable

open GFamily

/-- One row of the table: residue `r` mod ℓ, type `t` (2 = Type II, n ≡ −e; 1 = Type I, n·e ≡ −1),
and the parameters (k, a, b, e) of Theorem 1. -/
structure GEntry where
  r : ℕ
  t : ℕ
  k : ℕ
  a : ℕ
  b : ℕ
  e : ℕ
deriving DecidableEq, Repr

/-- k ∈ {1, 2, 3, 6}. -/
def admB (k : ℕ) : Bool := k == 1 || k == 2 || k == 3 || k == 6

theorem admK_of_admB {k : ℕ} (h : admB k = true) : AdmK k := by
  simp only [admB, Bool.or_eq_true, beq_iff_eq] at h
  unfold AdmK; tauto

/-- The hypotheses of `G_family_II_witOK_of_coprime` (t = 2) or `G_family_I_witOK_of_coprime`
(t = 1) for the entry, with n ≡ r (mod ℓ). -/
def gEntryOK (ℓ : ℕ) (x : GEntry) : Bool :=
  admB x.k && Nat.gcd ℓ (4 * x.k) == 1 && x.a * x.b == x.k * ℓ && 0 < x.a && 0 < x.b &&
    (x.a + x.b) % x.e == 0 && x.e % (4 * x.k) == 4 * x.k - 1 &&
    (if x.t == 2 then (x.r + x.e) % ℓ == 0 else x.t == 1 && (x.r * x.e + 1) % ℓ == 0)

/-- The entry's `witOK` witness: `(2, a, b, e)` or `(1, a, b, (a+b)/e)`. -/
def GEntry.wit (x : GEntry) : Wit :=
  if x.t = 2 then (2, x.a, x.b, x.e) else (1, x.a, x.b, (x.a + x.b) / x.e)

/-- Its modulus: `4ab` or `4ab·(a+b)/e`. -/
def GEntry.mod (x : GEntry) : ℕ :=
  if x.t = 2 then 4 * x.a * x.b else 4 * x.a * x.b * ((x.a + x.b) / x.e)

/-- A checked entry gives the witness for every n ≡ 1 (mod 24) with n ≡ r (mod ℓ). -/
theorem gEntry_sound {ℓ n : ℕ} {x : GEntry} (h : gEntryOK ℓ x = true) (hn : n % 24 = 1)
    (hr : n % ℓ = x.r) : witOK (n % x.mod) x.mod x.wit = true ∧ ES n := by
  obtain ⟨r, t, k, a, b, e⟩ := x
  simp only [gEntryOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h hr
  obtain ⟨⟨⟨⟨⟨⟨⟨hk, hcop⟩, hab⟩, ha⟩, hb⟩, hdiv⟩, he⟩, ht⟩ := h
  have hk' := admK_of_admB hk
  have hdiv' : e ∣ a + b := Nat.dvd_of_mod_eq_zero hdiv
  have hn0 : 0 < n := by omega
  by_cases h2 : t = 2
  · subst h2
    simp only [ite_true, beq_iff_eq] at ht
    have hnℓ : (n + e) % ℓ = 0 := by rw [← Nat.mod_add_mod, hr]; exact ht
    have hw := G_family_II_witOK_of_coprime hk' hcop hab ha hb hdiv' he hn hnℓ
    simp only [GEntry.mod, GEntry.wit, ite_true]
    exact ⟨hw, witOK_sound hn0 hw⟩
  · simp only [h2, ↓reduceIte] at ht
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    obtain ⟨rfl, ht⟩ := ht
    have hnℓ : (n * e + 1) % ℓ = 0 := by
      have : (n * e + 1) % ℓ = ((n % ℓ) * e + 1) % ℓ := by
        simp [Nat.add_mod, Nat.mul_mod]
      rw [this, hr, ht]
    have hw := G_family_I_witOK_of_coprime hk' hcop hab ha hb hdiv' he hn hnℓ
    simp only [GEntry.mod, GEntry.wit, show ¬ (1 = 2) from by decide, ite_false]
    exact ⟨hw, witOK_sound hn0 hw⟩

/-- A checked table covering every residue of S gives `ES n` on all of S. -/
theorem of_table {ℓ : ℕ} (tbl : List GEntry) (S : Finset ℕ) (h1 : tbl.all (gEntryOK ℓ) = true)
    (h2 : ∀ r ∈ S, ∃ x ∈ tbl, x.r = r) :
    ∀ r ∈ S, ∀ n, n % 24 = 1 → n % ℓ = r → ES n := by
  intro r hrS n hn hnr
  obtain ⟨x, hx, rfl⟩ := h2 r hrS
  exact (gEntry_sound (List.all_eq_true.mp h1 x hx) hn hnr).2

/-! ### G_ℓ by its definition -/

/-- All rows of Theorem 1 for ℓ: k ∈ {1, 2, 3, 6}, a ∣ k, b = (k/a)·ℓ, e ∣ a + b with
e ≡ −1 (mod 4k); residue −e (Type II) and the r < ℓ with r·e ≡ −1 (Type I). -/
def gEnum (ℓ : ℕ) : List GEntry :=
  [1, 2, 3, 6].flatMap fun k =>
    ((List.range (k + 1)).filter fun a => 0 < a && k % a == 0).flatMap fun a =>
      ((List.range (a + k / a * ℓ + 1)).filter fun e =>
          0 < e && (a + k / a * ℓ) % e == 0 && e % (4 * k) == 4 * k - 1).flatMap fun e =>
        [⟨(ℓ - e % ℓ) % ℓ, 2, k, a, k / a * ℓ, e⟩,
         ⟨((List.range ℓ).find? fun r => (r * e + 1) % ℓ == 0).getD 0, 1, k, a, k / a * ℓ, e⟩]

/-- G_ℓ as defined in `notes/hard-primes.md` §2. -/
def gSet (ℓ : ℕ) : Finset ℕ := ((gEnum ℓ).map GEntry.r).toFinset

/-! ### ℓ = 5 -/

/-- The witnesses for ℓ = 5 (least ab; ℓ = 5, 7 are not in the note's table). -/
def gTable5 : List GEntry :=
  [⟨2, 2, 1, 1, 5, 3⟩, ⟨3, 1, 1, 1, 5, 3⟩]

theorem gTable5_ok : gTable5.all (gEntryOK 5) = true := by decide +kernel

/-- **G side of the table, ℓ = 5** [Lean]: every n ≡ 1 (mod 24) with n mod 5 ∈ {2, 3} has `ES n`. -/
theorem G_table_5 : ∀ r ∈ ({2, 3} : Finset ℕ), ∀ n, n % 24 = 1 → n % 5 = r → ES n :=
  of_table gTable5 _ gTable5_ok (by decide +kernel)

/-- The listed residues are exactly G_5 [Lean]. -/
theorem gSet_eq_5 : gSet 5 = {2, 3} := by decide +kernel

/-! ### ℓ = 7 -/

/-- The witnesses for ℓ = 7 (least ab; ℓ = 5, 7 are not in the note's table). -/
def gTable7 : List GEntry :=
  [⟨3, 2, 3, 1, 21, 11⟩, ⟨5, 1, 3, 1, 21, 11⟩, ⟨6, 2, 2, 1, 14, 15⟩]

theorem gTable7_ok : gTable7.all (gEntryOK 7) = true := by decide +kernel

/-- **G side of the table, ℓ = 7** [Lean]: every n ≡ 1 (mod 24) with n mod 7 ∈ {3, 5, 6} has `ES n`. -/
theorem G_table_7 : ∀ r ∈ ({3, 5, 6} : Finset ℕ), ∀ n, n % 24 = 1 → n % 7 = r → ES n :=
  of_table gTable7 _ gTable7_ok (by decide +kernel)

/-- The listed residues are exactly G_7 [Lean]. -/
theorem gSet_eq_7 : gSet 7 = {3, 5, 6} := by decide +kernel

/-! ### ℓ = 11 -/

/-- The witnesses for ℓ = 11 (the note's table). -/
def gTable11 : List GEntry :=
  [⟨7, 1, 1, 1, 11, 3⟩, ⟨8, 2, 1, 1, 11, 3⟩, ⟨10, 2, 2, 1, 22, 23⟩]

theorem gTable11_ok : gTable11.all (gEntryOK 11) = true := by decide +kernel

/-- **G side of the table, ℓ = 11** [Lean]: every n ≡ 1 (mod 24) with n mod 11 ∈ {7, 8, 10} has `ES n`. -/
theorem G_table_11 : ∀ r ∈ ({7, 8, 10} : Finset ℕ), ∀ n, n % 24 = 1 → n % 11 = r → ES n :=
  of_table gTable11 _ gTable11_ok (by decide +kernel)

/-- The listed residues are exactly G_11 [Lean]. -/
theorem gSet_eq_11 : gSet 11 = {7, 8, 10} := by decide +kernel

/-! ### ℓ = 13 -/

/-- The witnesses for ℓ = 13 (the note's table). -/
def gTable13 : List GEntry :=
  [⟨6, 2, 1, 1, 13, 7⟩, ⟨11, 1, 1, 1, 13, 7⟩]

theorem gTable13_ok : gTable13.all (gEntryOK 13) = true := by decide +kernel

/-- **G side of the table, ℓ = 13** [Lean]: every n ≡ 1 (mod 24) with n mod 13 ∈ {6, 11} has `ES n`. -/
theorem G_table_13 : ∀ r ∈ ({6, 11} : Finset ℕ), ∀ n, n % 24 = 1 → n % 13 = r → ES n :=
  of_table gTable13 _ gTable13_ok (by decide +kernel)

/-- The listed residues are exactly G_13 [Lean]. -/
theorem gSet_eq_13 : gSet 13 = {6, 11} := by decide +kernel

/-! ### ℓ = 17 -/

/-- The witnesses for ℓ = 17 (the note's table). -/
def gTable17 : List GEntry :=
  [⟨10, 2, 2, 1, 34, 7⟩, ⟨11, 1, 1, 1, 17, 3⟩, ⟨12, 1, 2, 1, 34, 7⟩, ⟨14, 2, 1, 1, 17, 3⟩]

theorem gTable17_ok : gTable17.all (gEntryOK 17) = true := by decide +kernel

/-- **G side of the table, ℓ = 17** [Lean]: every n ≡ 1 (mod 24) with n mod 17 ∈ {10, 11, 12, 14} has `ES n`. -/
theorem G_table_17 : ∀ r ∈ ({10, 11, 12, 14} : Finset ℕ), ∀ n, n % 24 = 1 → n % 17 = r → ES n :=
  of_table gTable17 _ gTable17_ok (by decide +kernel)

/-- The listed residues are exactly G_17 [Lean]. -/
theorem gSet_eq_17 : gSet 17 = {10, 11, 12, 14} := by decide +kernel

/-! ### ℓ = 19 -/

/-- The witnesses for ℓ = 19 (the note's table). -/
def gTable19 : List GEntry :=
  [⟨8, 1, 2, 2, 19, 7⟩, ⟨12, 2, 2, 2, 19, 7⟩, ⟨14, 1, 6, 1, 114, 23⟩, ⟨15, 2, 6, 1, 114, 23⟩, ⟨18, 2, 2, 1, 38, 39⟩]

theorem gTable19_ok : gTable19.all (gEntryOK 19) = true := by decide +kernel

/-- **G side of the table, ℓ = 19** [Lean]: every n ≡ 1 (mod 24) with n mod 19 ∈ {8, 12, 14, 15, 18} has `ES n`. -/
theorem G_table_19 : ∀ r ∈ ({8, 12, 14, 15, 18} : Finset ℕ), ∀ n, n % 24 = 1 → n % 19 = r → ES n :=
  of_table gTable19 _ gTable19_ok (by decide +kernel)

/-- The listed residues are exactly G_19 [Lean]. -/
theorem gSet_eq_19 : gSet 19 = {8, 12, 14, 15, 18} := by decide +kernel

/-! ### ℓ = 23 -/

/-- The witnesses for ℓ = 23 (the note's table). -/
def gTable23 : List GEntry :=
  [⟨11, 2, 3, 1, 69, 35⟩, ⟨15, 1, 1, 1, 23, 3⟩, ⟨20, 2, 1, 1, 23, 3⟩, ⟨21, 1, 3, 1, 69, 35⟩, ⟨22, 2, 2, 1, 46, 47⟩]

theorem gTable23_ok : gTable23.all (gEntryOK 23) = true := by decide +kernel

/-- **G side of the table, ℓ = 23** [Lean]: every n ≡ 1 (mod 24) with n mod 23 ∈ {11, 15, 20, 21, 22} has `ES n`. -/
theorem G_table_23 : ∀ r ∈ ({11, 15, 20, 21, 22} : Finset ℕ), ∀ n, n % 24 = 1 → n % 23 = r → ES n :=
  of_table gTable23 _ gTable23_ok (by decide +kernel)

/-- The listed residues are exactly G_23 [Lean]. -/
theorem gSet_eq_23 : gSet 23 = {11, 15, 20, 21, 22} := by decide +kernel

/-! ### ℓ = 29 -/

/-- The witnesses for ℓ = 29 (the note's table). -/
def gTable29 : List GEntry :=
  [⟨14, 2, 1, 1, 29, 15⟩, ⟨18, 2, 3, 1, 87, 11⟩, ⟨19, 1, 1, 1, 29, 3⟩, ⟨21, 1, 3, 1, 87, 11⟩, ⟨26, 2, 1, 1, 29, 3⟩, ⟨27, 1, 1, 1, 29, 15⟩]

theorem gTable29_ok : gTable29.all (gEntryOK 29) = true := by decide +kernel

/-- **G side of the table, ℓ = 29** [Lean]: every n ≡ 1 (mod 24) with n mod 29 ∈ {14, 18, 19, 21, 26, 27} has `ES n`. -/
theorem G_table_29 : ∀ r ∈ ({14, 18, 19, 21, 26, 27} : Finset ℕ), ∀ n, n % 24 = 1 → n % 29 = r → ES n :=
  of_table gTable29 _ gTable29_ok (by decide +kernel)

/-- The listed residues are exactly G_29 [Lean]. -/
theorem gSet_eq_29 : gSet 29 = {14, 18, 19, 21, 26, 27} := by decide +kernel

/-! ### ℓ = 31 -/

/-- The witnesses for ℓ = 31 (the note's table). -/
def gTable31 : List GEntry :=
  [⟨15, 2, 3, 1, 93, 47⟩, ⟨22, 1, 2, 1, 62, 7⟩, ⟨24, 2, 2, 1, 62, 7⟩, ⟨29, 1, 3, 1, 93, 47⟩, ⟨30, 2, 2, 1, 62, 63⟩]

theorem gTable31_ok : gTable31.all (gEntryOK 31) = true := by decide +kernel

/-- **G side of the table, ℓ = 31** [Lean]: every n ≡ 1 (mod 24) with n mod 31 ∈ {15, 22, 24, 29, 30} has `ES n`. -/
theorem G_table_31 : ∀ r ∈ ({15, 22, 24, 29, 30} : Finset ℕ), ∀ n, n % 24 = 1 → n % 31 = r → ES n :=
  of_table gTable31 _ gTable31_ok (by decide +kernel)

/-- The listed residues are exactly G_31 [Lean]. -/
theorem gSet_eq_31 : gSet 31 = {15, 22, 24, 29, 30} := by decide +kernel

/-! ### ℓ = 37 -/

/-- The witnesses for ℓ = 37 (the note's table). -/
def gTable37 : List GEntry :=
  [⟨18, 2, 1, 1, 37, 19⟩, ⟨22, 2, 2, 1, 74, 15⟩, ⟨32, 1, 2, 1, 74, 15⟩, ⟨35, 1, 1, 1, 37, 19⟩]

theorem gTable37_ok : gTable37.all (gEntryOK 37) = true := by decide +kernel

/-- **G side of the table, ℓ = 37** [Lean]: every n ≡ 1 (mod 24) with n mod 37 ∈ {18, 22, 32, 35} has `ES n`. -/
theorem G_table_37 : ∀ r ∈ ({18, 22, 32, 35} : Finset ℕ), ∀ n, n % 24 = 1 → n % 37 = r → ES n :=
  of_table gTable37 _ gTable37_ok (by decide +kernel)

/-- The listed residues are exactly G_37 [Lean]. -/
theorem gSet_eq_37 : gSet 37 = {18, 22, 32, 35} := by decide +kernel

/-! ### ℓ = 41 -/

/-- The witnesses for ℓ = 41 (the note's table). -/
def gTable41 : List GEntry :=
  [⟨26, 1, 3, 3, 41, 11⟩, ⟨27, 1, 1, 1, 41, 3⟩, ⟨30, 2, 3, 3, 41, 11⟩, ⟨34, 2, 1, 1, 41, 7⟩, ⟨35, 1, 1, 1, 41, 7⟩, ⟨38, 2, 1, 1, 41, 3⟩]

theorem gTable41_ok : gTable41.all (gEntryOK 41) = true := by decide +kernel

/-- **G side of the table, ℓ = 41** [Lean]: every n ≡ 1 (mod 24) with n mod 41 ∈ {26, 27, 30, 34, 35, 38} has `ES n`. -/
theorem G_table_41 : ∀ r ∈ ({26, 27, 30, 34, 35, 38} : Finset ℕ), ∀ n, n % 24 = 1 → n % 41 = r → ES n :=
  of_table gTable41 _ gTable41_ok (by decide +kernel)

/-- The listed residues are exactly G_41 [Lean]. -/
theorem gSet_eq_41 : gSet 41 = {26, 27, 30, 34, 35, 38} := by decide +kernel

/-! ### ℓ = 43 -/

/-- The witnesses for ℓ = 43 (the note's table). -/
def gTable43 : List GEntry :=
  [⟨20, 1, 2, 2, 43, 15⟩, ⟨28, 2, 2, 2, 43, 15⟩, ⟨32, 2, 1, 1, 43, 11⟩, ⟨39, 1, 1, 1, 43, 11⟩, ⟨42, 2, 2, 1, 86, 87⟩]

theorem gTable43_ok : gTable43.all (gEntryOK 43) = true := by decide +kernel

/-- **G side of the table, ℓ = 43** [Lean]: every n ≡ 1 (mod 24) with n mod 43 ∈ {20, 28, 32, 39, 42} has `ES n`. -/
theorem G_table_43 : ∀ r ∈ ({20, 28, 32, 39, 42} : Finset ℕ), ∀ n, n % 24 = 1 → n % 43 = r → ES n :=
  of_table gTable43 _ gTable43_ok (by decide +kernel)

/-- The listed residues are exactly G_43 [Lean]. -/
theorem gSet_eq_43 : gSet 43 = {20, 28, 32, 39, 42} := by decide +kernel

/-! ### ℓ = 47 -/

/-- The witnesses for ℓ = 47 (the note's table). -/
def gTable47 : List GEntry :=
  [⟨20, 1, 2, 2, 47, 7⟩, ⟨23, 2, 3, 1, 141, 71⟩, ⟨31, 1, 1, 1, 47, 3⟩, ⟨40, 2, 2, 2, 47, 7⟩, ⟨44, 2, 1, 1, 47, 3⟩, ⟨45, 1, 3, 1, 141, 71⟩, ⟨46, 2, 2, 1, 94, 95⟩]

theorem gTable47_ok : gTable47.all (gEntryOK 47) = true := by decide +kernel

/-- **G side of the table, ℓ = 47** [Lean]: every n ≡ 1 (mod 24) with n mod 47 ∈ {20, 23, 31, 40, 44, 45, 46} has `ES n`. -/
theorem G_table_47 : ∀ r ∈ ({20, 23, 31, 40, 44, 45, 46} : Finset ℕ), ∀ n, n % 24 = 1 → n % 47 = r → ES n :=
  of_table gTable47 _ gTable47_ok (by decide +kernel)

/-- The listed residues are exactly G_47 [Lean]. -/
theorem gSet_eq_47 : gSet 47 = {20, 23, 31, 40, 44, 45, 46} := by decide +kernel

/-! ### ℓ = 53 -/

/-- The witnesses for ℓ = 53 (the note's table). -/
def gTable53 : List GEntry :=
  [⟨23, 1, 6, 2, 159, 23⟩, ⟨26, 2, 1, 1, 53, 27⟩, ⟨30, 2, 6, 2, 159, 23⟩, ⟨35, 1, 1, 1, 53, 3⟩, ⟨50, 2, 1, 1, 53, 3⟩, ⟨51, 1, 1, 1, 53, 27⟩]

theorem gTable53_ok : gTable53.all (gEntryOK 53) = true := by decide +kernel

/-- **G side of the table, ℓ = 53** [Lean]: every n ≡ 1 (mod 24) with n mod 53 ∈ {23, 26, 30, 35, 50, 51} has `ES n`. -/
theorem G_table_53 : ∀ r ∈ ({23, 26, 30, 35, 50, 51} : Finset ℕ), ∀ n, n % 24 = 1 → n % 53 = r → ES n :=
  of_table gTable53 _ gTable53_ok (by decide +kernel)

/-- The listed residues are exactly G_53 [Lean]. -/
theorem gSet_eq_53 : gSet 53 = {23, 26, 30, 35, 50, 51} := by decide +kernel

/-! ### ℓ = 59 -/

/-- The witnesses for ℓ = 59 (the note's table). -/
def gTable59 : List GEntry :=
  [⟨39, 1, 1, 1, 59, 3⟩, ⟨42, 1, 2, 1, 118, 7⟩, ⟨44, 2, 1, 1, 59, 15⟩, ⟨47, 2, 6, 1, 354, 71⟩, ⟨52, 2, 2, 1, 118, 7⟩, ⟨54, 1, 6, 1, 354, 71⟩, ⟨55, 1, 1, 1, 59, 15⟩, ⟨56, 2, 1, 1, 59, 3⟩, ⟨58, 2, 2, 1, 118, 119⟩]

theorem gTable59_ok : gTable59.all (gEntryOK 59) = true := by decide +kernel

/-- **G side of the table, ℓ = 59** [Lean]: every n ≡ 1 (mod 24) with n mod 59 ∈ {39, 42, 44, 47, 52, 54, 55, 56, 58} has `ES n`. -/
theorem G_table_59 : ∀ r ∈ ({39, 42, 44, 47, 52, 54, 55, 56, 58} : Finset ℕ), ∀ n, n % 24 = 1 → n % 59 = r → ES n :=
  of_table gTable59 _ gTable59_ok (by decide +kernel)

/-- The listed residues are exactly G_59 [Lean]. -/
theorem gSet_eq_59 : gSet 59 = {39, 42, 44, 47, 52, 54, 55, 56, 58} := by decide +kernel

/-! ### ℓ = 61 -/

/-- The witnesses for ℓ = 61 (the note's table). -/
def gTable61 : List GEntry :=
  [⟨26, 1, 2, 2, 61, 7⟩, ⟨30, 2, 1, 1, 61, 31⟩, ⟨38, 2, 3, 1, 183, 23⟩, ⟨53, 1, 3, 1, 183, 23⟩, ⟨54, 2, 2, 2, 61, 7⟩, ⟨59, 1, 1, 1, 61, 31⟩]

theorem gTable61_ok : gTable61.all (gEntryOK 61) = true := by decide +kernel

/-- **G side of the table, ℓ = 61** [Lean]: every n ≡ 1 (mod 24) with n mod 61 ∈ {26, 30, 38, 53, 54, 59} has `ES n`. -/
theorem G_table_61 : ∀ r ∈ ({26, 30, 38, 53, 54, 59} : Finset ℕ), ∀ n, n % 24 = 1 → n % 61 = r → ES n :=
  of_table gTable61 _ gTable61_ok (by decide +kernel)

/-- The listed residues are exactly G_61 [Lean]. -/
theorem gSet_eq_61 : gSet 61 = {26, 30, 38, 53, 54, 59} := by decide +kernel

/-! ### All sixteen primes at once -/

/-- **The G side of the table, 5 ≤ ℓ ≤ 61, in one statement** [Lean]: the conjunction of `G_table_ℓ`
and `gSet_eq_ℓ` for all sixteen primes 5 ≤ ℓ ≤ 61. The audit list (`Audit.lean`) names this theorem in
place of the 32 separate ones, so `#print axioms` still covers each of them. -/
theorem G_tables :
    (∀ r ∈ ({2, 3} : Finset ℕ), ∀ n, n % 24 = 1 → n % 5 = r → ES n) ∧ gSet 5 = {2, 3} ∧
    (∀ r ∈ ({3, 5, 6} : Finset ℕ), ∀ n, n % 24 = 1 → n % 7 = r → ES n) ∧ gSet 7 = {3, 5, 6} ∧
    (∀ r ∈ ({7, 8, 10} : Finset ℕ), ∀ n, n % 24 = 1 → n % 11 = r → ES n) ∧ gSet 11 = {7, 8, 10} ∧
    (∀ r ∈ ({6, 11} : Finset ℕ), ∀ n, n % 24 = 1 → n % 13 = r → ES n) ∧ gSet 13 = {6, 11} ∧
    (∀ r ∈ ({10, 11, 12, 14} : Finset ℕ), ∀ n, n % 24 = 1 → n % 17 = r → ES n) ∧ gSet 17 = {10, 11, 12, 14} ∧
    (∀ r ∈ ({8, 12, 14, 15, 18} : Finset ℕ), ∀ n, n % 24 = 1 → n % 19 = r → ES n) ∧ gSet 19 = {8, 12, 14, 15, 18} ∧
    (∀ r ∈ ({11, 15, 20, 21, 22} : Finset ℕ), ∀ n, n % 24 = 1 → n % 23 = r → ES n) ∧ gSet 23 = {11, 15, 20, 21, 22} ∧
    (∀ r ∈ ({14, 18, 19, 21, 26, 27} : Finset ℕ), ∀ n, n % 24 = 1 → n % 29 = r → ES n) ∧ gSet 29 = {14, 18, 19, 21, 26, 27} ∧
    (∀ r ∈ ({15, 22, 24, 29, 30} : Finset ℕ), ∀ n, n % 24 = 1 → n % 31 = r → ES n) ∧ gSet 31 = {15, 22, 24, 29, 30} ∧
    (∀ r ∈ ({18, 22, 32, 35} : Finset ℕ), ∀ n, n % 24 = 1 → n % 37 = r → ES n) ∧ gSet 37 = {18, 22, 32, 35} ∧
    (∀ r ∈ ({26, 27, 30, 34, 35, 38} : Finset ℕ), ∀ n, n % 24 = 1 → n % 41 = r → ES n) ∧ gSet 41 = {26, 27, 30, 34, 35, 38} ∧
    (∀ r ∈ ({20, 28, 32, 39, 42} : Finset ℕ), ∀ n, n % 24 = 1 → n % 43 = r → ES n) ∧ gSet 43 = {20, 28, 32, 39, 42} ∧
    (∀ r ∈ ({20, 23, 31, 40, 44, 45, 46} : Finset ℕ), ∀ n, n % 24 = 1 → n % 47 = r → ES n) ∧ gSet 47 = {20, 23, 31, 40, 44, 45, 46} ∧
    (∀ r ∈ ({23, 26, 30, 35, 50, 51} : Finset ℕ), ∀ n, n % 24 = 1 → n % 53 = r → ES n) ∧ gSet 53 = {23, 26, 30, 35, 50, 51} ∧
    (∀ r ∈ ({39, 42, 44, 47, 52, 54, 55, 56, 58} : Finset ℕ), ∀ n, n % 24 = 1 → n % 59 = r → ES n) ∧ gSet 59 = {39, 42, 44, 47, 52, 54, 55, 56, 58} ∧
    (∀ r ∈ ({26, 30, 38, 53, 54, 59} : Finset ℕ), ∀ n, n % 24 = 1 → n % 61 = r → ES n) ∧ gSet 61 = {26, 30, 38, 53, 54, 59} :=
  ⟨G_table_5, gSet_eq_5,
   G_table_7, gSet_eq_7,
   G_table_11, gSet_eq_11,
   G_table_13, gSet_eq_13,
   G_table_17, gSet_eq_17,
   G_table_19, gSet_eq_19,
   G_table_23, gSet_eq_23,
   G_table_29, gSet_eq_29,
   G_table_31, gSet_eq_31,
   G_table_37, gSet_eq_37,
   G_table_41, gSet_eq_41,
   G_table_43, gSet_eq_43,
   G_table_47, gSet_eq_47,
   G_table_53, gSet_eq_53,
   G_table_59, gSet_eq_59,
   G_table_61, gSet_eq_61⟩

end ErdosStrausOptimality.GTable
