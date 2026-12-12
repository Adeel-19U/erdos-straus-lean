module

public import ErdosStraus.Covering

@[expose] public section

/-!
# Reduction to primes

`reduction_to_primes`: the full conjecture follows from proving `ES p` for primes p
lying in the six hard residue classes mod 840.
-/

/-- Primality, stated directly so this file needs only Lean core. -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ m, m ∣ p → m = 1 ∨ m = p

/-- Every n ≥ 2 has a prime divisor. -/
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
