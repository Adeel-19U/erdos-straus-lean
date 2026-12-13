import Optimality.GTable

/-!
# The G side for every prime ℓ ≥ 5 (Brief 62, item 2)

`GTable.lean` (Brief 48) proves the G side of the hard-primes table prime by prime for 5 ≤ ℓ ≤ 61, and
shows that each listed set is `gSet ℓ`, G_ℓ by the note's definition (`gEnum`). Here the same is
proved for every prime ℓ ≥ 5 at once:

* `gEnum_ok` [Lean]: for every prime ℓ ≥ 5, every row of `gEnum ℓ` passes `gEntryOK ℓ`. The only
  non-trivial point is the Type I row: its residue is the r < ℓ with r·e ≡ −1 (mod ℓ), found by
  `List.find?`, and it exists because ℓ ∤ e: e ∣ a + b with ℓ ∣ b, and ℓ ∤ a since a ∣ k ∣ 24.
* `G_general` [Lean]: for every prime ℓ ≥ 5, every r ∈ `gSet ℓ` and every n ≡ 1 (mod 24) with
  n ≡ r (mod ℓ), `ES n`; `G_general_witOK` gives the witness itself (from the row with residue r).
-/

namespace ErdosStrausOptimality.GTable

open GFamily

/-- A prime ℓ ≥ 5 is prime to 24. -/
theorem coprime_24 {ℓ : ℕ} (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) : Nat.Coprime ℓ 24 := by
  simpa using coprime_four_mul (k := 6) hℓ h5 (by unfold AdmK; omega)

/-- For a prime ℓ ∤ e there is r < ℓ with r·e ≡ −1 (mod ℓ). -/
theorem exists_inv_neg {ℓ e : ℕ} (hℓ : ℓ.Prime) (he : ¬ ℓ ∣ e) :
    ∃ r ∈ List.range ℓ, ((r * e + 1) % ℓ == 0) = true := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hne : (e : ZMod ℓ) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  refine ⟨(-(e : ZMod ℓ)⁻¹).val, List.mem_range.mpr (ZMod.val_lt _), ?_⟩
  simp only [beq_iff_eq]
  rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, neg_mul, inv_mul_cancel₀ hne]
  ring

/-- **Every row of `gEnum ℓ` passes the check**, for every prime ℓ ≥ 5 [Lean]. -/
theorem gEnum_ok {ℓ : ℕ} (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) : ∀ x ∈ gEnum ℓ, gEntryOK ℓ x = true := by
  intro x hx
  simp only [gEnum, List.mem_flatMap, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hx
  obtain ⟨k, hk, a, ⟨-, ha0, hka⟩, e, ⟨-, ⟨-, hdiv⟩, he⟩, hx⟩ := hx
  have hk' : AdmK k := by simp at hk; unfold AdmK; tauto
  have hk24 : k ∣ 24 := by rcases hk' with rfl | rfl | rfl | rfl <;> decide
  have had : a ∣ k := Nat.dvd_of_mod_eq_zero hka
  have hak : a ≤ k := Nat.le_of_dvd (by rcases hk' with rfl | rfl | rfl | rfl <;> norm_num) had
  have hb0 : 0 < k / a * ℓ := Nat.mul_pos (Nat.div_pos hak ha0) hℓ.pos
  have hab : a * (k / a * ℓ) = k * ℓ := by rw [← Nat.mul_assoc, Nat.mul_div_cancel' had]
  have hcop : Nat.gcd ℓ (4 * k) = 1 := coprime_four_mul hℓ h5 hk'
  have hadmB : admB k = true := by rcases hk' with rfl | rfl | rfl | rfl <;> rfl
  -- ℓ ∤ e: otherwise ℓ ∣ a + b, so ℓ ∣ a ∣ 24
  have heℓ : ¬ ℓ ∣ e := by
    intro hd
    have h1 : ℓ ∣ a + k / a * ℓ := hd.trans (Nat.dvd_of_mod_eq_zero hdiv)
    have h2 : ℓ ∣ a := (Nat.dvd_add_left (Dvd.intro_left _ rfl)).mp h1
    exact (Nat.Prime.coprime_iff_not_dvd hℓ).mp (coprime_24 hℓ h5) (h2.trans (had.trans hk24))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · simp only [gEntryOK, hadmB, hcop, hab, ha0, hb0, hdiv, he, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, true_and, ite_true]
    have hlt : e % ℓ < ℓ := Nat.mod_lt _ hℓ.pos
    rw [Nat.add_mod, Nat.mod_mod]
    rcases Nat.eq_zero_or_pos (e % ℓ) with h0 | h0
    · simp [h0]
    · rw [Nat.mod_eq_of_lt (by omega : ℓ - e % ℓ < ℓ), show ℓ - e % ℓ + e % ℓ = ℓ by omega,
        Nat.mod_self]
  · obtain ⟨r, hr, hre⟩ := exists_inv_neg hℓ heℓ
    obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp
      (List.find?_isSome.mpr ⟨r, hr, hre⟩ : ((List.range ℓ).find? fun r =>
        (r * e + 1) % ℓ == 0).isSome)
    have hp := List.find?_some hr'
    simp only [gEntryOK, hadmB, hcop, hab, ha0, hb0, hdiv, he, hr', Option.getD_some,
      Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, true_and]
    simp only [beq_iff_eq] at hp
    simp [hp]

/-- **The G side for every prime ℓ ≥ 5** [Lean]: for every r ∈ G_ℓ (`gSet ℓ`) and every n ≡ 1 (mod 24)
with n ≡ r (mod ℓ), `ES n`. -/
theorem G_general {ℓ : ℕ} (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) :
    ∀ r ∈ gSet ℓ, ∀ n, n % 24 = 1 → n % ℓ = r → ES n :=
  of_table (gEnum ℓ) (gSet ℓ) (List.all_eq_true.mpr (gEnum_ok hℓ h5)) (by
    intro r hr
    simpa [gSet, List.mem_toFinset, List.mem_map] using hr)

/-- The same with the witness: for r ∈ G_ℓ there is a row x of `gEnum ℓ` with residue r, and for every
n ≡ 1 (mod 24), n ≡ r (mod ℓ), `x.wit` passes `witOK` on the class of n mod `x.mod` [Lean]. -/
theorem G_general_witOK {ℓ : ℕ} (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) {r : ℕ} (hr : r ∈ gSet ℓ) :
    ∃ x ∈ gEnum ℓ, x.r = r ∧
      ∀ n, n % 24 = 1 → n % ℓ = r → witOK (n % x.mod) x.mod x.wit = true := by
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ gEnum ℓ, x.r = r := by
    simpa [gSet, List.mem_toFinset, List.mem_map] using hr
  exact ⟨x, hx, rfl, fun n hn hnr => (gEntry_sound (gEnum_ok hℓ h5 x hx) hn hnr).1⟩

end ErdosStrausOptimality.GTable
