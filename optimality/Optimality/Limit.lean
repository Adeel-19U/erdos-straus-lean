import ErdosTrackA
import Mathlib.NumberTheory.PrimesCongruentOne

/-!
# The limit of the covering method

The main project proves Erdős–Straus on residue classes, each by a polynomial identity: a
Type I/II congruence witness, an Elsholtz–Tao family, or scaling a solution for a divisor (for
n ≡ 0 mod q, take q's solution times n/q). Each of these makes its class *solvable by
polynomials* in Elsholtz and Tao's sense (`ErdosTrackA.SolvableByPolynomials`).

This file proves that the method cannot finish: however many such classes are used, with
whatever moduli, infinitely many primes lie in none of them. The reason is the obstruction for
squares of units (`ErdosTrackA.not_solvableByPolynomials_of_isSquare`): a prime p ≡ 1 modulo
the product of the moduli could only lie in a class r ≡ 1, and 1 is the square of a unit. The
primes p ≡ 1 come from Mathlib's elementary theorem `Nat.exists_prime_gt_modEq_one`.

So any proof of the conjecture must handle infinitely many primes by something other than a
finite set of polynomial identities, however fine the modulus.
-/

open ErdosTrackA

namespace ErdosStrausOptimality

/-- Solvability by polynomials depends only on the class: if r ≡ r' (mod M), then `r mod M` is
solvable by polynomials exactly when `r' mod M` is. -/
theorem solvableByPolynomials_congr {M : ℕ} {r r' : ℤ} (h : r ≡ r' [ZMOD M]) :
    SolvableByPolynomials M r ↔ SolvableByPolynomials M r' := by
  constructor
  · rintro ⟨P₁, P₂, P₃, N₀, hN₀, hP⟩
    exact ⟨P₁, P₂, P₃, N₀, hN₀, fun n hn hr => hP n hn (hr.trans h.symm)⟩
  · rintro ⟨P₁, P₂, P₃, N₀, hN₀, hP⟩
    exact ⟨P₁, P₂, P₃, N₀, hN₀, fun n hn hr => hP n hn (hr.trans h)⟩

/-- The class 1 is never solvable by polynomials, at any positive modulus. -/
theorem not_solvableByPolynomials_one {M : ℕ} (hM : 0 < M) : ¬ SolvableByPolynomials M 1 :=
  not_solvableByPolynomials_of_isSquare hM (by simp) ⟨1, by simp⟩

/-- **The limit of the covering method.** Given finitely many residue classes r mod M (M > 0),
each solvable by polynomials, infinitely many primes lie in none of them: above every bound
there is a prime p with p ≢ r (mod M) for every listed class. -/
theorem exists_prime_not_covered (L : List (ℕ × ℤ)) (hpos : ∀ c ∈ L, 0 < c.1)
    (hsol : ∀ c ∈ L, SolvableByPolynomials c.1 c.2) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ ∀ c ∈ L, ¬ ((p : ℤ) ≡ c.2 [ZMOD c.1]) := by
  set K := (L.map Prod.fst).prod with hK
  have hK0 : K ≠ 0 := by
    rw [hK, Ne, List.prod_eq_zero_iff]
    intro h0
    obtain ⟨c, hc, h⟩ := List.mem_map.mp h0
    exact (hpos c hc).ne' h
  obtain ⟨p, hp, hNp, hp1⟩ := Nat.exists_prime_gt_modEq_one N hK0
  refine ⟨p, hp, hNp, fun c hc hpc => ?_⟩
  -- c.1 divides K, so p ≡ 1 (mod c.1), hence c.2 ≡ 1 and the class is the class of 1.
  have hdvd : c.1 ∣ K := List.dvd_prod (List.mem_map.mpr ⟨c, hc, rfl⟩)
  have hp1' : (p : ℤ) ≡ 1 [ZMOD c.1] := by
    have := Int.natCast_modEq_iff.mpr (hp1.of_dvd hdvd)
    exact_mod_cast this
  have hr1 : c.2 ≡ 1 [ZMOD c.1] := hpc.symm.trans hp1'
  exact not_solvableByPolynomials_one (hpos c hc)
    ((solvableByPolynomials_congr hr1).mp (hsol c hc))

/-- The same, as an infinite set: the primes covered by no listed class form an infinite set. -/
theorem infinite_primes_not_covered (L : List (ℕ × ℤ)) (hpos : ∀ c ∈ L, 0 < c.1)
    (hsol : ∀ c ∈ L, SolvableByPolynomials c.1 c.2) :
    {p : ℕ | p.Prime ∧ ∀ c ∈ L, ¬ ((p : ℤ) ≡ c.2 [ZMOD c.1])}.Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨N, hN⟩
  obtain ⟨p, hp, hNp, hc⟩ := exists_prime_not_covered L hpos hsol N
  exact absurd (hN ⟨hp, hc⟩) (not_le.mpr hNp)

end ErdosStrausOptimality
