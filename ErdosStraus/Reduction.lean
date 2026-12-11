import ErdosStraus.Subclasses

/-!
# Reduction to primes, and the two parametric solution types

* `reduction_to_primes`: the full conjecture follows from proving `ES p` for primes p
  lying in the six hard residue classes mod 840.
* `ES_typeI`, `ES_typeII`: the classical parametric families. For any positive a, b, c, d,
  every n with n·(a+b) + c = 4abcd, or n·c + a + b = 4abcd, satisfies `ES n`.
  For a prime n every solution has one of these two shapes (n divides one or two of the
  denominators), which is why searches for prime cases use them.
-/

/-- Primality, stated directly so this file needs only Lean core. -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ m, m ∣ p → m = 1 ∨ m = p

theorem exists_prime_dvd : ∀ n, 2 ≤ n → ∃ p, IsPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hp : ∀ m, m ∣ n → m = 1 ∨ m = n
    · exact ⟨n, ⟨hn, hp⟩, Nat.dvd_refl n⟩
    · obtain ⟨m, hm, hne⟩ : ∃ m, m ∣ n ∧ ¬(m = 1 ∨ m = n) := by
        apply Classical.byContradiction; intro h; apply hp; intro m hm
        apply Classical.byContradiction; intro h'; exact h ⟨m, hm, h'⟩
      have hle : m ≤ n := Nat.le_of_dvd (by omega) hm
      have h0 : m ≠ 0 := by rintro rfl; simp at hm; omega
      obtain ⟨p, hp, hpm⟩ := ih m (by omega) (by omega)
      exact ⟨p, hp, Nat.dvd_trans hpm hm⟩

/-- **Reduction.** If every prime in the six hard classes mod 840 satisfies Erdős–Straus,
then the conjecture holds for every n ≥ 2. -/
theorem reduction_to_primes (h : ∀ p, IsPrime p → p % 840 ∈ EXC → ES p) :
    ErdosStrausConjecture := by
  intro n hn
  obtain ⟨p, hp, hd⟩ := exists_prime_dvd n hn
  by_cases he : p % 840 ∈ EXC
  · exact ES_of_dvd (h p hp he) hd (by omega)
  · exact ES_of_easy_divisor hp.1 he hd (by omega)

/-- Type I: n divides one denominator. If n(a+b) + c = 4abcd then
4/n = 1/(abdn) + 1/(acd) + 1/(bcd). -/
theorem ES_typeI {n a b c d : Nat} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (h : n * (a + b) + c = 4 * a * b * c * d) : ES n := by
  refine ⟨a * b * d * n, a * c * d, b * c * d, ?_, ?_, ?_, ?_⟩
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hb) hd) hn
  · exact Nat.mul_pos (Nat.mul_pos ha hc) hd
  · exact Nat.mul_pos (Nat.mul_pos hb hc) hd
  · have : n * ((a * c * d) * (b * c * d) + (a * b * d * n) * (b * c * d) + (a * b * d * n) * (a * c * d))
        = (a * b * c * d * d * n) * (n * (a + b) + c) := by grind
    rw [this, h]; grind

/-- Type II: n divides two denominators. If n·c + a + b = 4abcd then
4/n = 1/(abd) + 1/(acdn) + 1/(bcdn). -/
theorem ES_typeII {n a b c d : Nat} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (h : n * c + a + b = 4 * a * b * c * d) : ES n := by
  refine ⟨a * b * d, a * c * d * n, b * c * d * n, ?_, ?_, ?_, ?_⟩
  · exact Nat.mul_pos (Nat.mul_pos ha hb) hd
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hc) hd) hn
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hb hc) hd) hn
  · have : n * ((a * c * d * n) * (b * c * d * n) + (a * b * d) * (b * c * d * n) + (a * b * d) * (a * c * d * n))
        = (a * b * c * d * d * n * n) * (n * c + a + b) := by grind
    rw [this, h]; grind
