import Optimality.GGeneral

/-!
# Every G hit has ℓ ≤ 12p + 6 (Brief 90; `notes/g-share.md` §3, Brief 71)

If p mod ℓ ∈ G_ℓ (`gSet ℓ`) for a prime ℓ ≥ 5, then ℓ ≤ 12p + 6, so ℓ ≤ 13p once p ≥ 6.

Proof (the note's, with the case split made linear). Take the row (k, a, a′ = k/a, b = a′ℓ, e) and
c = (a + a′ℓ)/e.
* Type II (ℓ ∣ p + e): c(p + e) = cp + a + a′ℓ, so ℓ ∣ cp + a and ℓ ≤ cp + a. If c ≤ 12 this is
  ℓ ≤ 12p + 6. If c ≥ 13, then 13(ℓ − p) ≤ 13e ≤ ce = a + a′ℓ ≤ 6 + 6ℓ (as ℓ ≤ p + e), so 7ℓ ≤ 13p + 6.
* Type I (ℓ ∣ pe + 1): c(pe + 1) = pa + c + pa′ℓ, so ℓ ≤ pa + c ≤ 6p + c; and (4k − 1)c ≤ ce ≤ k(ℓ + 1)
  gives 3c ≤ ℓ + 1, so ℓ ≤ 9p.

Results [Lean]:
* `gEnum_bound`, `gSet_bound`: the bound, for a row and for `gSet` membership (the note's 13p).
* `noG`, `noG_iff_bounded` (ℓ ≤ 13p, p ≥ 6), `noG_iff_bounded'` (ℓ ≤ 12p + 6, every p): "p is in no G_ℓ"
  is equivalent to a finite check, hence decidable (`noG_decidable`).
* `noG_upTo`: the bounded check as a `Bool` function; `noG_of_noG_upTo` turns a `true` value at
  L = 12p + 6 into `noG p`. For p = 40,238,641 that is L ≈ 4.8·10⁸ and is far out of kernel reach (see the
  Brief 90 report); `noG_upTo_40238641_200` checks ℓ ≤ 200 only, as a demonstration.
-/

namespace ErdosStrausOptimality.GTable

/-- Type II arithmetic: c·e = a + a′ℓ and ℓ ∣ p + e give ℓ ≤ 12p + 6. -/
theorem bound_II {ℓ p a a' e c : ℕ} (ha0 : 0 < a) (ha : a ≤ 6) (ha' : a' ≤ 6)
    (hce : c * e = a + a' * ℓ) (hd : ℓ ∣ p + e) (hpe : 0 < p + e) : ℓ ≤ 12 * p + 6 := by
  have h1 : ℓ ∣ c * p + a + a' * ℓ := by
    have : c * p + a + a' * ℓ = c * (p + e) := by rw [mul_add, hce]; ring
    rw [this]; exact Dvd.dvd.mul_left hd c
  have h2 : ℓ ∣ c * p + a := (Nat.dvd_add_left (Dvd.intro_left a' rfl)).mp h1
  have h3 : ℓ ≤ c * p + a := Nat.le_of_dvd (by omega) h2
  have h4 : ℓ ≤ p + e := Nat.le_of_dvd hpe hd
  have h5 : a' * ℓ ≤ 6 * ℓ := Nat.mul_le_mul_right ℓ ha'
  rcases le_or_gt c 12 with hc | hc
  · have : c * p ≤ 12 * p := Nat.mul_le_mul_right p hc
    omega
  · have : 13 * e ≤ c * e := Nat.mul_le_mul_right e hc
    omega

/-- Type I arithmetic: c·e = a + a′ℓ with a, a′ ≤ k ∈ {1, 2, 3, 6}, e ≥ 4k − 1, and ℓ ∣ pe + 1 give
ℓ ≤ 9p. -/
theorem bound_I {ℓ p k a a' e c : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 6) (ha : a ≤ k)
    (ha' : a' ≤ k) (he : 4 * k - 1 ≤ e) (hce : c * e = a + a' * ℓ) (hd : ℓ ∣ p * e + 1)
    (hpc : 0 < p * a + c) : ℓ ≤ 9 * p := by
  have h1 : ℓ ∣ p * a + c + p * a' * ℓ := by
    have : p * a + c + p * a' * ℓ = c * (p * e + 1) := by
      have : c * (p * e + 1) = p * (c * e) + c := by ring
      rw [this, hce]; ring
    rw [this]; exact Dvd.dvd.mul_left hd c
  have h2 : ℓ ∣ p * a + c := (Nat.dvd_add_left (Dvd.intro_left (p * a') rfl)).mp h1
  have h3 : ℓ ≤ p * a + c := Nat.le_of_dvd hpc h2
  have h4 : c * (4 * k - 1) ≤ c * e := Nat.mul_le_mul_left c he
  have h5 : a' * ℓ ≤ k * ℓ := Nat.mul_le_mul_right ℓ ha'
  have h6 : p * a ≤ p * k := Nat.mul_le_mul_left p ha
  rcases hk with rfl | rfl | rfl | rfl <;> omega

/-- **Every row of `gEnum ℓ` that p hits has ℓ ≤ 12p + 6** [Lean]. -/
theorem gEnum_bound {ℓ p : ℕ} (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) {x : GEntry} (hx : x ∈ gEnum ℓ)
    (hr : p % ℓ = x.r) : ℓ ≤ 12 * p + 6 := by
  have hok := gEnum_ok hℓ h5 x hx
  simp only [gEnum, List.mem_flatMap, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hx
  obtain ⟨k, hk, a, ⟨-, ha0, hka⟩, e, ⟨-, ⟨-, hdiv⟩, he⟩, hx⟩ := hx
  have hk' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 6 := by simpa using hk
  have had : a ∣ k := Nat.dvd_of_mod_eq_zero hka
  have hk0 : 0 < k := by rcases hk' with rfl | rfl | rfl | rfl <;> norm_num
  have hak : a ≤ k := Nat.le_of_dvd hk0 had
  have ha'k : k / a ≤ k := Nat.div_le_self k a
  have hk6 : k ≤ 6 := by rcases hk' with rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨c, hc⟩ : e ∣ a + k / a * ℓ := Nat.dvd_of_mod_eq_zero hdiv
  have hce : c * e = a + k / a * ℓ := by rw [hc]; ring
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, zero_mul] at hce; omega
    · exact h
  have he4 : 4 * k - 1 ≤ e := by
    have := Nat.mod_le e (4 * k); omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · -- Type II
    simp only [gEntryOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, ite_true] at hok hr
    have hII := hok.2
    have hd : ℓ ∣ p + e := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hr, ← Nat.mod_mod_of_dvd e (dvd_refl ℓ), ← Nat.add_mod]
      simpa [Nat.add_mod] using hII
    exact bound_II ha0 (by omega) (by omega) hce hd (by have := Nat.mod_le e (4 * k); omega)
  · -- Type I
    simp only [gEntryOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      show ((1 : ℕ) == 2) = false from rfl, Bool.false_eq_true, ite_false] at hok hr
    have hI := hok.2.2
    have hd : ℓ ∣ p * e + 1 := by
      apply Nat.dvd_of_mod_eq_zero
      have : (p * e + 1) % ℓ = ((p % ℓ) * e + 1) % ℓ := by simp [Nat.add_mod, Nat.mul_mod]
      rw [this, hr]; exact hI
    have := bound_I hk' hak ha'k he4 hce hd (by omega)
    omega

/-- **The bound of `g-share.md` §3** [Lean]: if p mod ℓ ∈ G_ℓ for a prime ℓ ≥ 5, then ℓ ≤ 12p + 6. -/
theorem gSet_bound' {ℓ p : ℕ} (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) (h : p % ℓ ∈ gSet ℓ) :
    ℓ ≤ 12 * p + 6 := by
  obtain ⟨x, hx, hxr⟩ : ∃ x ∈ gEnum ℓ, x.r = p % ℓ := by
    simpa [gSet, List.mem_toFinset, List.mem_map] using h
  exact gEnum_bound hℓ h5 hx hxr.symm

/-- **ℓ ≤ 13p** [Lean], for p ≥ 6 (every hard prime). -/
theorem gSet_bound {ℓ p : ℕ} (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) (hp : 6 ≤ p) (h : p % ℓ ∈ gSet ℓ) :
    ℓ ≤ 13 * p := by
  have := gSet_bound' hℓ h5 h; omega

/-! ### "p is in no G_ℓ" is a finite check -/

/-- p lies in G_ℓ for no prime ℓ ≥ 5. -/
def noG (p : ℕ) : Prop := ∀ ℓ, ℓ.Prime → 5 ≤ ℓ → p % ℓ ∉ gSet ℓ

/-- **`noG p` iff no prime 5 ≤ ℓ ≤ 13p has p mod ℓ ∈ G_ℓ** [Lean], for p ≥ 6. -/
theorem noG_iff_bounded {p : ℕ} (hp : 6 ≤ p) :
    noG p ↔ ∀ ℓ < 13 * p + 1, ℓ.Prime → 5 ≤ ℓ → p % ℓ ∉ gSet ℓ := by
  refine ⟨fun h ℓ _ => h ℓ, fun h ℓ hℓ h5 hmem => ?_⟩
  exact h ℓ (by have := gSet_bound hℓ h5 hp hmem; omega) hℓ h5 hmem

/-- `noG p` iff no prime 5 ≤ ℓ ≤ 12p + 6 has p mod ℓ ∈ G_ℓ [Lean], for every p. -/
theorem noG_iff_bounded' (p : ℕ) :
    noG p ↔ ∀ ℓ < 12 * p + 7, ℓ.Prime → 5 ≤ ℓ → p % ℓ ∉ gSet ℓ := by
  refine ⟨fun h ℓ _ => h ℓ, fun h ℓ hℓ h5 hmem => ?_⟩
  exact h ℓ (by have := gSet_bound' hℓ h5 hmem; omega) hℓ h5 hmem

/-- **"p is in no G_ℓ" is decidable** [Lean], by the finite check of `noG_iff_bounded'`. -/
instance noG_decidable (p : ℕ) : Decidable (noG p) :=
  decidable_of_iff _ (noG_iff_bounded' p).symm

/-! ### The check as a `Bool` function -/

/-- A kernel-friendly primality filter: no d with 2 ≤ d < ℓ divides ℓ. -/
def primeB (ℓ : ℕ) : Bool := 2 ≤ ℓ && (List.range ℓ).all fun d => d < 2 || ℓ % d != 0

theorem primeB_of_prime {ℓ : ℕ} (hℓ : ℓ.Prime) : primeB ℓ = true := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨hℓ.two_le, fun d hd => ?_⟩
  by_cases h2 : d < 2
  · exact Or.inl (by simpa using h2)
  · right; intro h0
    rcases hℓ.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega

/-- No prime 5 ≤ ℓ ≤ L has p mod ℓ ∈ G_ℓ (checked row by row on `gEnum ℓ`). -/
def noG_upTo (p L : ℕ) : Bool :=
  (List.range (L + 1)).all fun ℓ =>
    !(5 ≤ ℓ && primeB ℓ && (gEnum ℓ).any fun x => x.r == p % ℓ)

/-- A `true` check up to L excludes every G hit with ℓ ≤ L [Lean]. -/
theorem noG_upTo_sound {p L : ℕ} (h : noG_upTo p L = true) :
    ∀ ℓ ≤ L, ℓ.Prime → 5 ≤ ℓ → p % ℓ ∉ gSet ℓ := by
  intro ℓ hL hℓ h5 hmem
  obtain ⟨x, hx, hxr⟩ : ∃ x ∈ gEnum ℓ, x.r = p % ℓ := by
    simpa [gSet, List.mem_toFinset, List.mem_map] using hmem
  have := List.all_eq_true.mp h ℓ (List.mem_range.mpr (by omega))
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le,
    List.any_eq_false, beq_iff_eq] at this
  rcases this with (h1 | h1) | h1
  · omega
  · rw [primeB_of_prime hℓ] at h1; exact Bool.noConfusion h1
  · exact h1 x hx hxr

/-- **A `true` check up to 12p + 6 proves `noG p`** [Lean]. -/
theorem noG_of_noG_upTo {p : ℕ} (h : noG_upTo p (12 * p + 6) = true) : noG p :=
  (noG_iff_bounded' p).mpr fun ℓ hL => noG_upTo_sound h ℓ (by omega)

/-- **Demonstration** [Lean]: 40,238,641 is in no G_ℓ with ℓ ≤ 200 (kernel ≈ 12 s). The full check needs
ℓ ≤ 12p + 6 ≈ 4.8·10⁸; kernel time grows about like L² (≈ 3 s, 12 s, 39 s, 79 s at L = 100, 200, 400, 800),
so that is out of reach (Brief 90 report). -/
theorem noG_upTo_40238641_200 : noG_upTo 40238641 200 = true := by decide +kernel

end ErdosStrausOptimality.GTable
