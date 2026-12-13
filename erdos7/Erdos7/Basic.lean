import Mathlib

/-!
# Erdős Problem 7: covering systems with odd moduli

A *covering system* is a finite family of congruences `x ≡ aᵢ (mod mᵢ)` such that every integer satisfies at least
one of them. Erdős asked whether there is a covering system whose moduli are distinct, all greater than 1, and all
odd. The question is open. This file states it as a `Prop` (it is **not** proved here) and records the basic facts
the project builds on.
-/

namespace Erdos7

/-- A finite system of congruences `x ≡ a i (mod m i)`, `i : Fin n`. -/
structure CongSys where
  n : ℕ
  a : Fin n → ℤ
  m : Fin n → ℕ

namespace CongSys

/-- The system covers `ℤ`: every integer satisfies some congruence. -/
def Covers (S : CongSys) : Prop := ∀ x : ℤ, ∃ i, x ≡ S.a i [ZMOD (S.m i : ℤ)]

/-- The moduli are distinct and all greater than 1. -/
def Admissible (S : CongSys) : Prop := Function.Injective S.m ∧ ∀ i, 1 < S.m i

/-- All moduli are odd. -/
def OddModuli (S : CongSys) : Prop := ∀ i, Odd (S.m i)

/-- The least common multiple of the moduli. -/
def lcmModuli (S : CongSys) : ℕ := Finset.univ.lcm S.m

end CongSys

/-- **Erdős Problem 7** (open): there is a covering system with distinct odd moduli, all greater than 1.
Stated as a `Prop`; nothing in this project assumes it or its negation. -/
def OddCoveringExists : Prop := ∃ S : CongSys, S.Covers ∧ S.Admissible ∧ S.OddModuli

/-- Covering only depends on residues modulo the lcm `L` of the moduli: it suffices to check `x = 0, …, L - 1`. -/
theorem covers_of_covers_range (S : CongSys) (hL : 0 < S.lcmModuli)
    (h : ∀ x : ℕ, x < S.lcmModuli → ∃ i, (x : ℤ) ≡ S.a i [ZMOD (S.m i : ℤ)]) : S.Covers := by
  intro x
  set L := S.lcmModuli
  have hLz : (0 : ℤ) < L := by exact_mod_cast hL
  obtain ⟨i, hi⟩ := h (x % (L : ℤ)).toNat (by
    have h0 := Int.emod_nonneg x hLz.ne'
    have h1 := Int.emod_lt_of_pos x hLz
    omega)
  refine ⟨i, ?_⟩
  have hdvd : (S.m i : ℤ) ∣ (L : ℤ) := by
    exact_mod_cast Finset.dvd_lcm (Finset.mem_univ i)
  have hx : ((x % (L : ℤ)).toNat : ℤ) = x % (L : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg x hLz.ne')
  rw [hx] at hi
  have hmod : x ≡ x % (L : ℤ) [ZMOD (S.m i : ℤ)] :=
    ((Int.mod_modEq x (L : ℤ)).symm).of_dvd hdvd
  exact hmod.trans hi

/-- Erdős's classical example (distinct moduli, not all odd): `0 mod 2, 0 mod 3, 1 mod 4, 5 mod 6, 7 mod 12`. -/
def classical : CongSys where
  n := 5
  a := ![0, 0, 1, 5, 7]
  m := ![2, 3, 4, 6, 12]

theorem classical_lcm : classical.lcmModuli = 12 := by decide

theorem classical_covers : classical.Covers := by
  apply covers_of_covers_range _ (by rw [classical_lcm]; norm_num)
  rw [classical_lcm]
  intro x hx
  interval_cases x <;> simp [classical, Int.ModEq] <;> decide

theorem classical_admissible : classical.Admissible := by
  refine ⟨?_, ?_⟩
  · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [classical]
  · intro i; fin_cases i <;> simp [classical]

end Erdos7
