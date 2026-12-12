import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

/-!
# Counting integers in residue classes

The counting half of the density bound in `Density.lean`, for an arbitrary property `P`:
if every positive `n` failing `P` lies, modulo `M = 892,371,480`, in one of the listed classes
`L` or in a class that is the square of a unit, then at most `(|L| + 142,560) · (X / M + 1)`
integers `1 ≤ n ≤ X` fail `P`. Here 142,560 is the number of squares of units modulo `M`
(an upper bound is proved below, by the Chinese remainder theorem). This file uses Mathlib only;
it does not import the main project.
-/

namespace ErdosStrausDensity

/-- The modulus G₇ = 840·11·13·17·19·23 of Salez's last sieve level. -/
abbrev G7 : ℕ := 892371480

/-- If a key `k n` determines `n mod M` and takes values in `s` on `A ⊆ [0, X]`, then
`|A| ≤ |s| · (X / M + 1)`: the map `n ↦ (k n, n / M)` is injective on `A`. -/
theorem card_le_of_key {α : Type*} (M X : ℕ) (A : Finset ℕ) (s : Finset α) (k : ℕ → α)
    (hA : ∀ n ∈ A, n ≤ X ∧ k n ∈ s) (hk : ∀ n n', k n = k n' → n % M = n' % M) :
    A.card ≤ s.card * (X / M + 1) := by
  have h := Finset.card_le_card_of_injOn (fun n => (k n, n / M))
    (s := A) (t := s ×ˢ Finset.range (X / M + 1)) ?_ ?_
  · simpa [Finset.card_product] using h
  · intro n hn
    obtain ⟨hX, hs⟩ := hA n hn
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
    exact ⟨hs, Nat.lt_succ_of_le (Nat.div_le_div_right hX)⟩
  · intro n _ n' _ he
    simp only [Prod.mk.injEq] at he
    rw [← Nat.div_add_mod n M, ← Nat.div_add_mod n' M, he.2, hk n n' he.1]

/-- Squares of units modulo 840 (Mordell's six classes), 11, 13, 17, 19 and 23. -/
def sq840 : Finset ℕ := {1, 121, 169, 289, 361, 529}
def sq11 : Finset ℕ := {1, 3, 4, 5, 9}
def sq13 : Finset ℕ := {1, 3, 4, 9, 10, 12}
def sq17 : Finset ℕ := {1, 2, 4, 8, 9, 13, 15, 16}
def sq19 : Finset ℕ := {1, 4, 5, 6, 7, 9, 11, 16, 17}
def sq23 : Finset ℕ := {1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18}

/-- The CRT key: residues modulo the six pairwise coprime factors of G₇. -/
def crtKey (n : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (n % 840, n % 11, n % 13, n % 17, n % 19, n % 23)

/-- The possible keys of a square of a unit: 6·5·6·8·9·11 = 142,560 of them. -/
def sqKeys : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  sq840 ×ˢ sq11 ×ˢ sq13 ×ˢ sq17 ×ˢ sq19 ×ˢ sq23

theorem card_sqKeys : sqKeys.card = 142560 := by
  simp only [sqKeys, Finset.card_product]
  rfl

/-- The key determines the class mod G₇ (Chinese remainder theorem). -/
theorem crtKey_inj (n n' : ℕ) (h : crtKey n = crtKey n') : n % G7 = n' % G7 := by
  simp only [crtKey, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have c : ∀ {m q : ℕ}, Nat.Coprime m q → n ≡ n' [MOD m] → n % q = n' % q →
      n ≡ n' [MOD m * q] := fun hc a b => (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨a, b⟩
  exact c (m := 840 * 11 * 13 * 17 * 19) (by decide)
    (c (m := 840 * 11 * 13 * 17) (by decide)
      (c (m := 840 * 11 * 13) (by decide)
        (c (m := 840 * 11) (by decide) (c (m := 840) (by decide) h1 h2) h3) h4) h5) h6

/-- Reduction of a unit square mod G₇ to a factor q of G₇: it is a unit square mod q. -/
theorem sq_mod_factor (q : ℕ) (hq : q ∣ G7) (S : Finset ℕ)
    (hS : ∀ b < q, Nat.gcd b q = 1 → b * b % q ∈ S) (hq0 : 0 < q)
    (a n : ℕ) (ha : Nat.gcd a G7 = 1) (hn : a * a % G7 = n % G7) : n % q ∈ S := by
  have hcop : Nat.Coprime a q := Nat.Coprime.coprime_dvd_right hq ha
  have e : n % q = (a % q) * (a % q) % q := by
    rw [← Nat.mod_mod_of_dvd n hq, ← hn, Nat.mod_mod_of_dvd _ hq, Nat.mul_mod]
  rw [e]
  apply hS _ (Nat.mod_lt _ hq0)
  rw [← Nat.gcd_rec]
  exact Nat.Coprime.symm hcop

theorem sq840_ok : ∀ b < 840, Nat.gcd b 840 = 1 → b * b % 840 ∈ sq840 := by decide +kernel
theorem sq11_ok : ∀ b < 11, Nat.gcd b 11 = 1 → b * b % 11 ∈ sq11 := by decide +kernel
theorem sq13_ok : ∀ b < 13, Nat.gcd b 13 = 1 → b * b % 13 ∈ sq13 := by decide +kernel
theorem sq17_ok : ∀ b < 17, Nat.gcd b 17 = 1 → b * b % 17 ∈ sq17 := by decide +kernel
theorem sq19_ok : ∀ b < 19, Nat.gcd b 19 = 1 → b * b % 19 ∈ sq19 := by decide +kernel
theorem sq23_ok : ∀ b < 23, Nat.gcd b 23 = 1 → b * b % 23 ∈ sq23 := by decide +kernel

/-- The key of a class that is the square of a unit mod G₇ lies in `sqKeys`. -/
theorem crtKey_mem (a n : ℕ) (ha : Nat.gcd a G7 = 1) (hn : a * a % G7 = n % G7) :
    crtKey n ∈ sqKeys := by
  simp only [crtKey, sqKeys, Finset.mem_product]
  exact ⟨sq_mod_factor 840 (by decide) _ sq840_ok (by decide) a n ha hn,
    sq_mod_factor 11 (by decide) _ sq11_ok (by decide) a n ha hn,
    sq_mod_factor 13 (by decide) _ sq13_ok (by decide) a n ha hn,
    sq_mod_factor 17 (by decide) _ sq17_ok (by decide) a n ha hn,
    sq_mod_factor 19 (by decide) _ sq19_ok (by decide) a n ha hn,
    sq_mod_factor 23 (by decide) _ sq23_ok (by decide) a n ha hn⟩

/-- The counting theorem for an arbitrary property `P` and list `L` of classes mod G₇: if every
`n ≥ 1` failing `P` has `n mod G₇` in `L` or equal to the square of a unit, then at most
`(|L| + 142,560) · (X / G₇ + 1)` integers `1 ≤ n ≤ X` fail `P`. -/
theorem card_fail_le (P : ℕ → Prop) [DecidablePred P] (L : List ℕ)
    (hP : ∀ n, 1 ≤ n → ¬ P n →
      n % G7 ∈ L ∨ ∃ a, Nat.gcd a G7 = 1 ∧ a * a % G7 = n % G7) (X : ℕ) :
    ((Finset.Icc 1 X).filter (fun n => ¬ P n)).card ≤ (L.length + 142560) * (X / G7 + 1) := by
  classical
  set A := (Finset.Icc 1 X).filter (fun n => ¬ P n)
  set A₁ := A.filter (fun n => n % G7 ∈ L)
  set A₂ := A.filter (fun n => ∃ a, Nat.gcd a G7 = 1 ∧ a * a % G7 = n % G7)
  have hsub : A ⊆ A₁ ∪ A₂ := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn'.1).1
    rcases hP n h1 hn'.2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, h⟩)
  have hX : ∀ n ∈ A, n ≤ X := fun n hn =>
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
  have c1 : A₁.card ≤ L.toFinset.card * (X / G7 + 1) :=
    card_le_of_key G7 X A₁ L.toFinset (fun n => n % G7)
      (fun n hn => by
        have h := Finset.mem_filter.mp hn
        exact ⟨hX n h.1, List.mem_toFinset.mpr h.2⟩)
      (fun _ _ h => h)
  have c2 : A₂.card ≤ sqKeys.card * (X / G7 + 1) :=
    card_le_of_key G7 X A₂ sqKeys crtKey
      (fun n hn => by
        have h := Finset.mem_filter.mp hn
        obtain ⟨a, ha, han⟩ := h.2
        exact ⟨hX n h.1, crtKey_mem a n ha han⟩)
      crtKey_inj
  calc A.card ≤ (A₁ ∪ A₂).card := Finset.card_le_card hsub
    _ ≤ A₁.card + A₂.card := Finset.card_union_le _ _
    _ ≤ L.toFinset.card * (X / G7 + 1) + sqKeys.card * (X / G7 + 1) := Nat.add_le_add c1 c2
    _ ≤ (L.length + 142560) * (X / G7 + 1) := by
      rw [card_sqKeys, Nat.add_mul]
      exact Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (List.toFinset_card_le L)) _

end ErdosStrausDensity
