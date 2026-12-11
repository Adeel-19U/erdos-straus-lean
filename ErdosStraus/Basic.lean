/-!
# Erdős–Straus: core definitions and easy families

`ES n` says 4/n = 1/x + 1/y + 1/z for some positive integers x, y, z,
written without division: 4·x·y·z = n·(y·z + x·z + x·y).
For n > 0 the two are equivalent (multiply both sides by n·x·y·z).
-/

def ES (n : Nat) : Prop :=
  ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (y * z + x * z + x * y)

/-- The open conjecture (Erdős–Straus, 1948). Not proved here. -/
def ErdosStrausConjecture : Prop := ∀ n, 2 ≤ n → ES n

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
