import Xi5.NonSq
import Xi5.NonRes

/-!
# Exceptional = covered, at every odd prime (brief 79)

`star_covered` (Brief 67, `Xi5/NonSq.lean`) turns a solution of (★)

  4μk·abc = μa + μc + ab + τbc,  a + τc = μ·ℓ^t,  t ≥ 1,

into explicit covering witnesses for ξ_ℓ(τ) and ξ_ℓ(τ⁻¹), provided ℓ ∤ 4abc. This file shows the
proviso is automatic for odd ℓ ∤ τ:

* `star_coprime`: every such solution has ℓ ∤ 4abc. Proof (uses `star_nonres`, Brief 55):
  - ℓ ∣ a ⟺ ℓ ∣ c, since ℓ ∣ a + τc and ℓ ∤ τ. If ℓ divides both, (μ, kℓ, a/ℓ, b, c/ℓ) solves (★)
    with ℓ^(t−1) in place of ℓ^t (divide the equation by ℓ). For t = 1 that is impossible by size
    (4kℓ·a′bc′ > a′ + b + c′); for t ≥ 2 `star_nonres` would make both t and t − 1 odd.
  - If ℓ ∣ b then ℓ ∣ a + c (b(4kac − ℓ^t) = a + c, `div_of_star`), so ℓ ∣ (τ − 1)c; ℓ ∤ c by the
    first case, so τ ≡ 1 (mod ℓ), a residue, against `star_nonres`.
* `excCovered_of_not_starFree`: for an odd prime ℓ ∤ τ, ¬`StarFree τ ℓ` (some ℓ^t, t ≥ 1, in the
  Z-list) gives ¬`NoWitnessAt ℓ τ` and ¬`NoWitnessAtInv ℓ τ`.
* `noWitnessAt_iff_starFree`, `noWitnessAtInv_iff_starFree`: with `hard_of_starFree`, for every odd
  prime ℓ ∤ τ, ξ_ℓ(τ) (resp. ξ_ℓ(τ⁻¹)) lies in no witness class iff no ℓ^t is in the Z-list of τ.
  So "exceptional" and "covered" are the same thing at every odd prime ℓ ∤ τ.

As everywhere in `Xi5`, this is about the covering method, not about the conjecture itself.
-/

open scoped NumberTheorySymbols

namespace Xi5

/-- An odd prime does not divide 4. -/
theorem odd_prime_not_dvd_four {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) : ¬ ℓ ∣ 4 := fun h =>
  hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp (hℓ.dvd_of_dvd_pow (n := 2) (by simpa using h)))

/-- Dividing a solution of (★) with ℓ ∣ a, ℓ ∣ c by ℓ: (μ, kℓ, a′, b, c′) is again a solution,
with a′ + τc′ = ℓ^t·μ when a + τc = ℓ^(t+1)·μ. -/
theorem star_descend {τ ℓ t μ k a b c : ℕ} (hℓ : 0 < ℓ)
    (hstar : 4 * μ * k * (ℓ * a) * b * (ℓ * c) = μ * (ℓ * a) + μ * (ℓ * c) + (ℓ * a) * b +
      τ * b * (ℓ * c))
    (hZ : ℓ * a + τ * (ℓ * c) = ℓ ^ (t + 1) * μ) :
    4 * μ * (k * ℓ) * a * b * c = μ * a + μ * c + a * b + τ * b * c ∧ a + τ * c = ℓ ^ t * μ := by
  constructor
  · apply Nat.eq_of_mul_eq_mul_left hℓ
    calc ℓ * (4 * μ * (k * ℓ) * a * b * c) = 4 * μ * k * (ℓ * a) * b * (ℓ * c) := by ring
      _ = _ := hstar
      _ = ℓ * (μ * a + μ * c + a * b + τ * b * c) := by ring
  · apply Nat.eq_of_mul_eq_mul_left hℓ
    calc ℓ * (a + τ * c) = ℓ * a + τ * (ℓ * c) := by ring
      _ = _ := hZ
      _ = ℓ * (ℓ ^ t * μ) := by ring

/-- No solution of (★) has a + τc = μ (the case Z = 1 after descent) with k divisible by a
prime ℓ ≥ 3: the left side 4μkabc is then larger than the right. -/
theorem star_no_one {τ μ k a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hμ : 0 < μ)
    (hk : 3 ≤ k) (hstar : 4 * μ * k * a * b * c = μ * a + μ * c + a * b + τ * b * c)
    (hZ : a + τ * c = μ) : False := by
  -- substitute μ = a + τc: 4μkabc = μ(a + c + b) after using bτc + ab = b·μ
  subst hZ
  have key : 4 * (a + τ * c) * k * a * b * c = (a + τ * c) * (a + c + b) := by
    rw [hstar]; ring
  have h2 : k * a * b * c * 4 = a + c + b := by
    apply Nat.eq_of_mul_eq_mul_left hμ; rw [← key]; ring
  have hab : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hbc : 1 ≤ b * c := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hac : 1 ≤ a * c := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h1 : a ≤ a * b * c := by nlinarith
  have h1' : b ≤ a * b * c := by nlinarith
  have h1'' : c ≤ a * b * c := by nlinarith
  have : 12 * (a * b * c) ≤ k * a * b * c * 4 := by
    have : k * a * b * c * 4 = 4 * k * (a * b * c) := by ring
    rw [this]; exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- If τ ≡ 1 (mod ℓ) then J(τ | ℓ) = 1. -/
theorem jacobi_one_of_dvd_sub {τ ℓ : ℕ} (hτ : 1 ≤ τ) (h : ℓ ∣ τ - 1) : J((τ : ℤ) | ℓ) = 1 := by
  have h' : ((τ : ℤ)) % ℓ = 1 % ℓ := by
    have : (ℓ : ℤ) ∣ (τ : ℤ) - 1 := by
      have := Int.natCast_dvd_natCast.mpr h
      rwa [Nat.cast_sub hτ, Nat.cast_one] at this
    exact (Int.ModEq.symm ((Int.modEq_iff_dvd).mpr this))
  rw [jacobiSym.mod_left, h', ← jacobiSym.mod_left, jacobiSym.one_left]

/-- **Every solution of (★) at a power of an odd prime ℓ ∤ τ has ℓ ∤ 4abc.** -/
theorem star_coprime {τ ℓ t μ k a b c : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hτ : ¬ ℓ ∣ τ)
    (ht : 1 ≤ t) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hk : 0 < k) (hμ : 0 < μ)
    (hstar : 4 * μ * k * a * b * c = μ * a + μ * c + a * b + τ * b * c)
    (hZ : a + τ * c = ℓ ^ t * μ) : ¬ ℓ ∣ 4 * a * b * c := by
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  have hℓZ : ℓ ∣ a + τ * c := ⟨ℓ ^ (t - 1) * μ, by
    rw [hZ, show t = t - 1 + 1 by omega, pow_succ]; simp only [Nat.add_sub_cancel]; ring⟩
  -- Step 1: ℓ ∤ c (and hence ℓ ∤ a).
  have hc' : ¬ ℓ ∣ c := by
    intro hlc
    have hla : ℓ ∣ a := (Nat.dvd_add_left (hlc.mul_left τ)).mp hℓZ
    obtain ⟨a', rfl⟩ := hla
    obtain ⟨c', rfl⟩ := hlc
    have ha' : 0 < a' := Nat.pos_of_mul_pos_left ha
    have hc'' : 0 < c' := Nat.pos_of_mul_pos_left hc
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    obtain ⟨hE', hZ'⟩ := star_descend hℓ.pos hstar hZ
    rcases Nat.eq_zero_or_pos s with hs | hs
    · subst hs
      exact star_no_one ha' hb hc'' hμ (by nlinarith) hE' (by rw [hZ', pow_zero, one_mul])
    · have h1 := (star_nonres hℓ hℓ2 (by omega) ha hb hc hk hμ hstar hZ).1
      have h2 := (star_nonres hℓ hℓ2 hs ha' hb hc'' (by positivity) hμ hE' hZ').1
      rcases h2 with ⟨r, hr⟩
      rcases h1 with ⟨r', hr'⟩
      omega
  have ha' : ¬ ℓ ∣ a := fun hla =>
    hc' ((Nat.Prime.dvd_mul hℓ).mp ((Nat.dvd_add_right hla).mp hℓZ) |>.resolve_left hτ)
  -- Step 2: ℓ ∤ b.
  have hb' : ¬ ℓ ∣ b := by
    intro hlb
    obtain ⟨_, hbd⟩ := div_of_star (Nat.one_le_iff_ne_zero.mpr ha.ne')
      (Nat.one_le_iff_ne_zero.mpr hc.ne') (Nat.one_le_iff_ne_zero.mpr hμ.ne') hstar hZ
    have hlac : ℓ ∣ a + c := hbd ▸ hlb.mul_right _
    have hτ1 : 1 ≤ τ := Nat.one_le_iff_ne_zero.mpr (fun h => hτ (h ▸ dvd_zero ℓ))
    have hsub : ℓ ∣ (τ - 1) * c := by
      have := Nat.dvd_sub hℓZ hlac
      have e : a + τ * c - (a + c) = (τ - 1) * c := by
        rw [Nat.sub_mul, one_mul]
        have : c ≤ τ * c := Nat.le_mul_of_pos_left c hτ1
        omega
      rwa [e] at this
    rcases (Nat.Prime.dvd_mul hℓ).mp hsub with h | h
    · have hJ := (star_nonres hℓ hℓ2 ht ha hb hc hk hμ hstar hZ).2
      rw [jacobi_one_of_dvd_sub hτ1 h] at hJ
      exact absurd hJ (by decide)
    · exact hc' h
  -- Assemble: ℓ odd, so ℓ ∤ 4.
  intro h
  rcases (Nat.Prime.dvd_mul hℓ).mp h with h | h
  · rcases (Nat.Prime.dvd_mul hℓ).mp h with h | h
    · rcases (Nat.Prime.dvd_mul hℓ).mp h with h | h
      · exact odd_prime_not_dvd_four hℓ hℓ2 h
      · exact ha' h
    · exact hb' h
  · exact hc' h

/-- **Exceptional ⇒ covered**, at every odd prime ℓ ∤ τ: if some ℓ^t (t ≥ 1) is in the Z-list of τ,
both ξ_ℓ(τ) and ξ_ℓ(τ⁻¹) lie in witness classes. -/
theorem covered_of_not_starFree {τ ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hτ : ¬ ℓ ∣ τ)
    (h : ¬ StarFree τ ℓ) : ¬ NoWitnessAt ℓ τ ∧ ¬ NoWitnessAtInv ℓ τ := by
  unfold StarFree at h
  push Not at h
  obtain ⟨a, b, c, k, μ, Z, ha, hb, hc, hk, hμ, hE, hZ, hℓZ, ⟨t, rfl⟩, -⟩ := h
  have ht : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; simp at hℓZ; exact absurd hℓZ hℓ.ne_one
    · exact h0
  exact star_covered hℓ ht ha hb hc hk hμ hE hZ
    (star_coprime hℓ hℓ2 hτ ht ha hb hc hk hμ hE hZ)

/-- For every odd prime ℓ ∤ τ: ξ_ℓ(τ) is in no witness class iff no power ℓ^t (t ≥ 1) is in the
Z-list of τ. -/
theorem noWitnessAt_iff_starFree {τ ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hτ : ¬ ℓ ∣ τ) :
    NoWitnessAt ℓ τ ↔ StarFree τ ℓ := by
  have hℓ4 : ¬ ℓ ∣ 4 := odd_prime_not_dvd_four hℓ hℓ2
  constructor
  · intro H; by_contra hS; exact (covered_of_not_starFree hℓ hℓ2 hτ hS).1 H
  · intro hS; exact (hard_of_starFree hℓ hℓ4 hτ hS).1

/-- The same for the inverse point ξ_ℓ(τ⁻¹). -/
theorem noWitnessAtInv_iff_starFree {τ ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hτ : ¬ ℓ ∣ τ) :
    NoWitnessAtInv ℓ τ ↔ StarFree τ ℓ := by
  have hℓ4 : ¬ ℓ ∣ 4 := odd_prime_not_dvd_four hℓ hℓ2
  constructor
  · intro H; by_contra hS; exact (covered_of_not_starFree hℓ hℓ2 hτ hS).2 H
  · intro hS; exact (hard_of_starFree hℓ hℓ4 hτ hS).2

end Xi5
