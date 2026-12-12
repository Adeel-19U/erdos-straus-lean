import ErdosTrackA
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Optimality.Squares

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


/-! ### Squares of units stay out of reach under every finite splitting -/

/-- A refinement of a solvable class is solvable: if r mod M is solvable by polynomials and
M ∣ M', then every class r' mod M' with r' ≡ r (mod M) is solvable by the same polynomials. -/
theorem solvableByPolynomials_of_dvd {M M' : ℕ} {r r' : ℤ} (hd : M ∣ M')
    (hr : r' ≡ r [ZMOD M]) (h : SolvableByPolynomials M r) : SolvableByPolynomials M' r' := by
  obtain ⟨P₁, P₂, P₃, N₀, hN₀, hP⟩ := h
  exact ⟨P₁, P₂, P₃, N₀, hN₀, fun n hn hn' =>
    hP n hn ((hn'.of_dvd (Int.natCast_dvd_natCast.mpr hd)).trans hr)⟩

/-- For every multiple M·Q of M, the class of a square of a unit a² mod M has a lift mod M·Q
that is not solvable by polynomials: by Dirichlet's theorem take a prime p ≡ a (mod M) with
p > M·Q, so p is a unit mod M·Q, and p² mod M·Q is a square of a unit lying over a² mod M. -/
theorem exists_unsolvable_lift {M Q n : ℕ} (hM : 0 < M) (hQ : 0 < Q) (a : ℕ)
    (hu : Nat.gcd a M = 1) (ha : a * a % M = n % M) :
    ∃ r : ℕ, r % M = n % M ∧ ¬ SolvableByPolynomials (M * Q) (r : ℤ) := by
  obtain ⟨p, hpn, hp, hpa⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (M * Q) (q := M) (a := a) hM.ne' hu
  have hMQ : 0 < M * Q := Nat.mul_pos hM hQ
  have hcop : Nat.gcd p (M * Q) = 1 :=
    (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => absurd (Nat.le_of_dvd hMQ hd) (by omega)
  refine ⟨p * p % (M * Q), ?_, no_poly_of_unit_square hMQ p hcop rfl⟩
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right M Q)]
  exact (Nat.ModEq.mul hpa hpa).trans ha

/-- **Squares of units are out of reach under every finite splitting.** If n ≡ a² (mod M) for
a unit a, then no finite list of classes solvable by polynomials (with any positive moduli)
covers the class of n mod M: some m ≡ n (mod M) lies in none of them. -/
theorem not_covered_of_unit_square {M n : ℕ} (hM : 0 < M) (a : ℕ) (hu : Nat.gcd a M = 1)
    (ha : a * a % M = n % M) (L : List (ℕ × ℤ)) (hpos : ∀ c ∈ L, 0 < c.1)
    (hsol : ∀ c ∈ L, SolvableByPolynomials c.1 c.2) :
    ∃ m : ℕ, m % M = n % M ∧ ∀ c ∈ L, ¬ ((m : ℤ) ≡ c.2 [ZMOD c.1]) := by
  set Q := (L.map Prod.fst).prod with hQ
  have hQ0 : 0 < Q := by
    rw [hQ, Nat.pos_iff_ne_zero, Ne, List.prod_eq_zero_iff]
    intro h0
    obtain ⟨c, hc, h⟩ := List.mem_map.mp h0
    exact (hpos c hc).ne' h
  obtain ⟨r, hr, hns⟩ := exists_unsolvable_lift (Q := Q) hM hQ0 a hu ha
  refine ⟨r, hr, fun c hc hrc => hns ?_⟩
  have hd : c.1 ∣ M * Q :=
    Dvd.dvd.mul_left (List.dvd_prod (List.mem_map.mpr ⟨c, hc, rfl⟩)) M
  exact solvableByPolynomials_of_dvd hd hrc (hsol c hc)

end ErdosStrausOptimality
