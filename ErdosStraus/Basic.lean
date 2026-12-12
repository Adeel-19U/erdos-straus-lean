module

@[expose] public section

/-!
# Erdős–Straus: core definitions and easy families

`ES n` says 4/n = 1/x + 1/y + 1/z for some positive integers x, y, z,
written without division: 4·x·y·z = n·(y·z + x·z + x·y).
`ES_iff_rat` proves this is the same as the statement with fractions, in Lean's rationals,
and `conjecture_iff_rat` does the same for the whole conjecture.
-/

/-- 4/n = 1/x + 1/y + 1/z has a solution in positive integers, without division. -/
def ES (n : Nat) : Prop :=
  ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (y * z + x * z + x * y)

/-- The open conjecture (Erdős–Straus, 1948). Not proved here. -/
def ErdosStrausConjecture : Prop := ∀ n, 2 ≤ n → ES n

/-- For positive n, x, y, z: 4/n = 1/x + 1/y + 1/z in the rationals iff
4·x·y·z = n·(y·z + x·z + x·y) in the naturals (multiply both sides by n·x·y·z). -/
theorem eq_iff_rat {n x y z : Nat} (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    4 * x * y * z = n * (y * z + x * z + x * y) ↔ (4 : Rat) / n = 1 / x + 1 / y + 1 / z := by
  have : (n : Rat) ≠ 0 := by simp; omega
  have : (x : Rat) ≠ 0 := by simp; omega
  have : (y : Rat) ≠ 0 := by simp; omega
  have : (z : Rat) ≠ 0 := by simp; omega
  constructor
  · intro h
    have h' : ((4 * x * y * z : Nat) : Rat) = ((n * (y * z + x * z + x * y) : Nat) : Rat) := by
      rw [h]
    simp only [Rat.natCast_mul, Rat.natCast_add] at h'
    grind
  · intro h
    apply Rat.natCast_inj.mp
    simp only [Rat.natCast_mul, Rat.natCast_add]
    grind

/-- `ES n` is exactly the usual statement with fractions. -/
theorem ES_iff_rat {n : Nat} (hn : 0 < n) :
    ES n ↔ ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : Rat) / n = 1 / x + 1 / y + 1 / z := by
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, h⟩
    exact ⟨x, y, z, hx, hy, hz, (eq_iff_rat hn hx hy hz).mp h⟩
  · rintro ⟨x, y, z, hx, hy, hz, h⟩
    exact ⟨x, y, z, hx, hy, hz, (eq_iff_rat hn hx hy hz).mpr h⟩

/-- Mordell's six classes mod 840: every n ≥ 2 outside them has a solution (`mordell`). They are
the squares 1, 11², 13², 17², 19², 23², and no identity of the kinds used here covers them. -/
def EXC : List Nat := [1, 121, 169, 289, 361, 529]

/-- The conjecture as usually written, with fractions. -/
def ErdosStrausConjectureRat : Prop :=
  ∀ n : Nat, 2 ≤ n → ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧
    (4 : Rat) / n = 1 / x + 1 / y + 1 / z

/-- The two forms of the conjecture are equivalent. -/
theorem conjecture_iff_rat : ErdosStrausConjecture ↔ ErdosStrausConjectureRat :=
  ⟨fun h n hn => (ES_iff_rat (by omega)).mp (h n hn),
   fun h n hn => (ES_iff_rat (by omega)).mpr (h n hn)⟩

/-- A solution for n scales to a solution for any multiple of n. -/
theorem ES.mul {n : Nat} (h : ES n) (m : Nat) (hm : 0 < m) : ES (n * m) := by
  obtain ⟨x, y, z, hx, hy, hz, e⟩ := h
  refine ⟨x * m, y * m, z * m, Nat.mul_pos hx hm, Nat.mul_pos hy hm, Nat.mul_pos hz hm, ?_⟩
  have : 4 * (x * m) * (y * m) * (z * m) = (4 * x * y * z) * (m * m * m) := by grind
  rw [this, e]; grind

/-- Even n: 4/(2m) = 1/m + 1/(2m) + 1/(2m). -/
theorem ES_even (m : Nat) (hm : 0 < m) : ES (2 * m) :=
  ⟨m, 2 * m, 2 * m, hm, by omega, by omega, by grind⟩

/-- n = 4k + 3: 4/n = 1/(k+1) + 1/(a+1) + 1/(a(a+1)) with a = n(k+1). -/
theorem ES_mod4_3 (k : Nat) : ES (4 * k + 3) := by
  refine ⟨k + 1, (4*k+3)*(k+1) + 1, ((4*k+3)*(k+1)) * ((4*k+3)*(k+1) + 1),
    by omega, by omega, Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega), by grind⟩
