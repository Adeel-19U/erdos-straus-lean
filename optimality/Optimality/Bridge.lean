import ErdosTrackA
import Optimality.Limit
import ErdosStraus.Tree

/-!
# Every reason in the certificates is a polynomial identity

The main package (repository root) proves residue classes by *reasons*, all checked by
`entryOK` (`ErdosStraus/Tree.lean`) or by the same checkers in the tables of `Mordell.lean`,
`IonascuWilson.lean` and `Subclasses.lean`:

* a Type I / Type II congruence witness, checked by `witOK` (`ErdosStraus/Congruence.lean`);
* an Elsholtz–Tao family, checked by `famOK` (`ErdosStraus/Poly.lean`) in the tables, or by
  its defining congruences, `famLinOK` (`ErdosStraus/Families.lean`), in the tree;
* a divisor q ≥ 2 of the modulus and of the class, with q mod 840 outside Mordell's six classes
  `EXC` (scaling a solution for q, which exists by `mordell`).

This file proves that each of them makes its class *solvable by polynomials* in erdos-tracka's
sense (`ErdosTrackA.SolvableByPolynomials`, following Elsholtz and Tao): there are three
polynomials in ℚ[n] whose values at every large enough n in the class are positive integers
x, y, z with 4/n = 1/x + 1/y + 1/z. (Elsholtz and Tao define this only for primitive classes;
erdos-tracka's definition applies to every class, which is what lets the divisor reasons below,
whose classes are not primitive, count as well. Every result here that assumes solvability is
only stronger for it.) The definitions `witOK`, `famOK`, `famLinOK`, `entryOK`, `EXC` and `ES`
are the main package's own, imported from it (this project requires the root package by path),
not restatements.

Combined with `infinite_primes_not_covered` (`Optimality/Limit.lean`), this gives the corollary
`Reason.infinite_primes_not_covered`: no finite list of such reasons, at any moduli, covers all
primes. So no certificate of the main project's kind, at any modulus, proves the conjecture.
-/

open Polynomial ErdosTrackA

namespace ErdosStrausOptimality

/-! ### A general criterion -/

/-- To show a class solvable by polynomials it is enough to give three rational polynomials
whose values at every n ≥ N₀ in the class are positive naturals x, y, z satisfying the main
package's division-free equation 4xyz = n(yz + xz + xy) (`ES`). -/
theorem solvable_of_values {M : ℕ} {r : ℤ} (P₁ P₂ P₃ : ℚ[X]) (N₀ : ℕ) (h1 : 1 ≤ N₀)
    (h : ∀ n : ℕ, N₀ ≤ n → (n : ℤ) ≡ r [ZMOD M] →
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
        P₁.eval (n : ℚ) = x ∧ P₂.eval (n : ℚ) = y ∧ P₃.eval (n : ℚ) = z ∧
        4 * x * y * z = n * (y * z + x * z + x * y)) :
    SolvableByPolynomials M r := by
  refine ⟨P₁, P₂, P₃, N₀, h1, fun n hn hr => ?_⟩
  obtain ⟨x, y, z, hx, hy, hz, e₁, e₂, e₃, e⟩ := h n hn hr
  refine ⟨x, y, z, hx, hy, hz, e₁, e₂, e₃, ?_⟩
  have hn0 : (n : ℚ) ≠ 0 := by norm_cast; omega
  have hx0 : (x : ℚ) ≠ 0 := by norm_cast; omega
  have hy0 : (y : ℚ) ≠ 0 := by norm_cast; omega
  have hz0 : (z : ℚ) ≠ 0 := by norm_cast; omega
  have eq : (4 : ℚ) * x * y * z = n * (y * z + x * z + x * y) := by exact_mod_cast e
  field_simp
  linear_combination eq

/-- A congruence between naturals, read off from one between their casts to ℤ. -/
theorem natModEq_of_zmod {M n r : ℕ} (h : (n : ℤ) ≡ (r : ℤ) [ZMOD M]) : n ≡ r [MOD M] :=
  Int.natCast_modEq_iff.mp h

/-- The linear polynomial (A·n + B)/q takes the value d at n when A·n + B = q·d. -/
theorem eval_lin {A B q : ℚ} {n d : ℕ} (hq : q ≠ 0) (h : A * n + B = q * d) :
    (C (1 / q) * (C A * X + C B)).eval (n : ℚ) = (d : ℚ) := by
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
  rw [h]; field_simp

/-! ### 1. Congruence witnesses -/

/-- **Type I witnesses.** If n(a + b) ≡ −c (mod 4abc) on the class r mod M (with 4abc | M), then
the class is solvable by polynomials: with d = (n(a + b) + c)/(4abc), the identity
4/n = 1/(abdn) + 1/(acd) + 1/(bcd) of `ES_typeI` is one of polynomials in n. -/
theorem solvable_typeI {M r a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hM : 4 * a * b * c ∣ M) (hr : (r * (a + b) + c) % (4 * a * b * c) = 0) :
    SolvableByPolynomials M r := by
  set q : ℚ := 4 * a * b * c with hq
  have hq0 : q ≠ 0 := by rw [hq]; positivity
  let D : ℚ[X] := C (1 / q) * (C ((a : ℚ) + b) * X + C (c : ℚ))
  refine solvable_of_values (C ((a : ℚ) * b) * D * X) (C ((a : ℚ) * c) * D)
    (C ((b : ℚ) * c) * D) 1 le_rfl (fun n hn hnr => ?_)
  have hmod : n ≡ r [MOD 4 * a * b * c] := (natModEq_of_zmod hnr).of_dvd hM
  have hm : (n * (a + b) + c) % (4 * a * b * c) = 0 := by
    have := (hmod.mul_right (a + b)).add_right c
    unfold Nat.ModEq at this; rw [this, hr]
  obtain ⟨d, hd⟩ := Nat.dvd_of_mod_eq_zero hm
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hd; omega
    · exact h
  have hD : D.eval (n : ℚ) = (d : ℚ) :=
    eval_lin (A := (a : ℚ) + b) (B := (c : ℚ)) hq0 (by
      rw [hq]; exact_mod_cast (show (a + b) * n + c = 4 * a * b * c * d by rw [← hd]; ring))
  refine ⟨a * b * d * n, a * c * d, b * c * d, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hb) hd0) (by omega)
  · exact Nat.mul_pos (Nat.mul_pos ha hc) hd0
  · exact Nat.mul_pos (Nat.mul_pos hb hc) hd0
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hD]; push_cast; ring
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, hD]; push_cast; ring
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, hD]; push_cast; ring
  · have : n * ((a * c * d) * (b * c * d) + (a * b * d * n) * (b * c * d) +
        (a * b * d * n) * (a * c * d)) = (a * b * c * d * d * n) * (n * (a + b) + c) := by ring
    rw [this, hd]; ring

/-- **Type II witnesses.** If e | a + b and n ≡ −e (mod 4ab) on the class r mod M (with
4ab | M), then the class is solvable by polynomials: with c = (a + b)/e and d = (n + e)/(4ab),
the identity 4/n = 1/(abd) + 1/(acdn) + 1/(bcdn) of `ES_typeII` is one of polynomials in n. -/
theorem solvable_typeII {M r a b e : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hM : 4 * a * b ∣ M) (hab : (a + b) % e = 0) (hr : (r + e) % (4 * a * b) = 0) :
    SolvableByPolynomials M r := by
  obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hab
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; omega
    · exact h
  set q : ℚ := 4 * a * b with hq
  have hq0 : q ≠ 0 := by rw [hq]; positivity
  let D : ℚ[X] := C (1 / q) * (C (1 : ℚ) * X + C (e : ℚ))
  refine solvable_of_values (C ((a : ℚ) * b) * D) (C ((a : ℚ) * c) * D * X)
    (C ((b : ℚ) * c) * D * X) 1 le_rfl (fun n hn hnr => ?_)
  have hmod : n ≡ r [MOD 4 * a * b] := (natModEq_of_zmod hnr).of_dvd hM
  have hm : (n + e) % (4 * a * b) = 0 := by
    have := hmod.add_right e
    unfold Nat.ModEq at this; rw [this, hr]
  obtain ⟨d, hd⟩ := Nat.dvd_of_mod_eq_zero hm
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hd; omega
    · exact h
  have hD : D.eval (n : ℚ) = (d : ℚ) :=
    eval_lin (A := (1 : ℚ)) (B := (e : ℚ)) hq0 (by
      rw [hq]; exact_mod_cast (show 1 * n + e = 4 * a * b * d by rw [← hd]; ring))
  have key : n * c + a + b = 4 * a * b * c * d := by
    rw [add_assoc, hc, show n * c + e * c = c * (n + e) by ring, hd]; ring
  refine ⟨a * b * d, a * c * d * n, b * c * d * n, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.mul_pos (Nat.mul_pos ha hb) hd0
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hc0) hd0) (by omega)
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hb hc0) hd0) (by omega)
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, hD]; push_cast; ring
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hD]; push_cast; ring
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hD]; push_cast; ring
  · have : n * ((a * c * d * n) * (b * c * d * n) + (a * b * d) * (b * c * d * n) +
        (a * b * d) * (a * c * d * n)) = (a * b * c * d * d * n * n) * (n * c + a + b) := by ring
    rw [this, key]; ring

/-- **Item 1.** A witness w that passes the main package's check `witOK r M w` (Type I or
Type II) makes the class r mod M solvable by polynomials. (No hypothesis M > 0 is needed.) -/
theorem solvable_of_witOK {r M : ℕ} {w : Wit} (h : witOK r M w = true) :
    SolvableByPolynomials M r := by
  obtain ⟨k, a, b, c⟩ := w
  simp only [witOK, Wit.modulus, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hc⟩, hM⟩, h⟩ := h
  split at h <;> split at hM
  · obtain ⟨hdiv, hm⟩ := by simpa using h
    exact solvable_typeII ha hb (Nat.dvd_of_mod_eq_zero hM) hdiv hm
  · contradiction
  · contradiction
  · obtain ⟨-, hm⟩ := by simpa using h
    exact solvable_typeI ha hb hc (Nat.dvd_of_mod_eq_zero hM) hm

/-! ### 2. Elsholtz–Tao families -/

/-- A polynomial in k (the main package's `Poly`, coefficients constant first) as a rational
polynomial in n, by the substitution k = (n − r)/M. -/
noncomputable def polyInN (M r : ℕ) : Poly → ℚ[X]
  | [] => 0
  | c :: p => C (c : ℚ) + C (1 / (M : ℚ)) * (X - C (r : ℚ)) * polyInN M r p

/-- At n = M·k + r, `polyInN` takes the value of the original polynomial at k. -/
theorem eval_polyInN {M r : ℕ} (hM : M ≠ 0) (k : ℕ) :
    ∀ p : Poly, (polyInN M r p).eval ((M * k + r : ℕ) : ℚ) = (Poly.eval p k : ℚ)
  | [] => by simp [polyInN, Poly.eval]
  | c :: p => by
    have hK : (1 / (M : ℚ)) * (((M * k + r : ℕ) : ℚ) - r) = k := by
      push_cast; field_simp; ring
    simp only [polyInN, Poly.eval, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    rw [hK, eval_polyInN hM k p]; push_cast; ring

/-- **Item 2.** A family that passes the main package's check `famOK M r x y z` makes the class
r mod M solvable by polynomials (M > 0): substitute k = (n − r)/M into x, y, z. -/
theorem solvable_of_famOK {M r : ℕ} {x y z : Poly} (hM : 0 < M) (h : famOK M r x y z = true) :
    SolvableByPolynomials M r := by
  simp only [famOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hx, hy⟩, hz⟩, he⟩ := h
  have pos : ∀ (p : Poly) (k : ℕ), 0 < p.headD 0 → 0 < Poly.eval p k := by
    intro p k hp; cases p with
    | nil => simp at hp
    | cons c p => exact Poly.eval_pos k (by simpa using hp)
  refine solvable_of_values (polyInN M r x) (polyInN M r y) (polyInN M r z) (r + 1)
    (by omega) (fun n hn hnr => ?_)
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' (by omega : r ≤ n)).mp (natModEq_of_zmod hnr).symm
  have hn : n = M * k + r := by omega
  subst hn
  refine ⟨Poly.eval x k, Poly.eval y k, Poly.eval z k, pos x k hx, pos y k hy, pos z k hz,
    eval_polyInN hM.ne' k x, eval_polyInN hM.ne' k y, eval_polyInN hM.ne' k z, ?_⟩
  have := congrArg (Poly.eval · k) he
  simp only [Poly.eval_smul, Poly.eval_mul, Poly.eval_add, Poly.eval] at this
  rw [show M * k + r = r + k * (M + k * 0) by ring]
  linarith

/-! ### 2b. Elsholtz–Tao families, as checked by the tree (`famLinOK`) -/

/-- A Type I solution whose four parameters are values of rational polynomials on the class
r mod M (at n = M·k + r) makes the class solvable by polynomials. -/
theorem solvable_typeI_of {M r : ℕ} (PA PB PC PD : ℚ[X])
    (h : ∀ k : ℕ, 0 < M * k + r → ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      PA.eval ((M * k + r : ℕ) : ℚ) = a ∧ PB.eval ((M * k + r : ℕ) : ℚ) = b ∧
      PC.eval ((M * k + r : ℕ) : ℚ) = c ∧ PD.eval ((M * k + r : ℕ) : ℚ) = d ∧
      (M * k + r) * (a + b) + c = 4 * a * b * c * d) :
    SolvableByPolynomials M r := by
  refine solvable_of_values (PA * PB * PD * X) (PA * PC * PD) (PB * PC * PD) (r + 1)
    (by omega) (fun n hn hnr => ?_)
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' (by omega : r ≤ n)).mp (natModEq_of_zmod hnr).symm
  have hn' : n = M * k + r := by omega
  subst hn'
  obtain ⟨a, b, c, d, ha, hb, hc, hd, ea, eb, ec, ed, e⟩ := h k (by omega)
  refine ⟨a * b * d * (M * k + r), a * c * d, b * c * d, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hb) hd) (by omega)
  · exact Nat.mul_pos (Nat.mul_pos ha hc) hd
  · exact Nat.mul_pos (Nat.mul_pos hb hc) hd
  · simp only [Polynomial.eval_mul, Polynomial.eval_X, ea, eb, ed]; push_cast; ring
  · simp only [Polynomial.eval_mul, ea, ec, ed]; push_cast; ring
  · simp only [Polynomial.eval_mul, eb, ec, ed]; push_cast; ring
  · set n := M * k + r
    have : n * ((a * c * d) * (b * c * d) + (a * b * d * n) * (b * c * d) +
        (a * b * d * n) * (a * c * d)) = (a * b * c * d * d * n) * (n * (a + b) + c) := by ring
    rw [this, e]; ring

/-- A Type II solution whose four parameters are values of rational polynomials on the class
r mod M (at n = M·k + r) makes the class solvable by polynomials. -/
theorem solvable_typeII_of {M r : ℕ} (PA PB PC PD : ℚ[X])
    (h : ∀ k : ℕ, 0 < M * k + r → ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      PA.eval ((M * k + r : ℕ) : ℚ) = a ∧ PB.eval ((M * k + r : ℕ) : ℚ) = b ∧
      PC.eval ((M * k + r : ℕ) : ℚ) = c ∧ PD.eval ((M * k + r : ℕ) : ℚ) = d ∧
      (M * k + r) * c + a + b = 4 * a * b * c * d) :
    SolvableByPolynomials M r := by
  refine solvable_of_values (PA * PB * PD) (PA * PC * PD * X) (PB * PC * PD * X) (r + 1)
    (by omega) (fun n hn hnr => ?_)
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' (by omega : r ≤ n)).mp (natModEq_of_zmod hnr).symm
  have hn' : n = M * k + r := by omega
  subst hn'
  obtain ⟨a, b, c, d, ha, hb, hc, hd, ea, eb, ec, ed, e⟩ := h k (by omega)
  refine ⟨a * b * d, a * c * d * (M * k + r), b * c * d * (M * k + r), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.mul_pos (Nat.mul_pos ha hb) hd
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hc) hd) (by omega)
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hb hc) hd) (by omega)
  · simp only [Polynomial.eval_mul, ea, eb, ed]; push_cast; ring
  · simp only [Polynomial.eval_mul, Polynomial.eval_X, ea, ec, ed]; push_cast; ring
  · simp only [Polynomial.eval_mul, Polynomial.eval_X, eb, ec, ed]; push_cast; ring
  · set n := M * k + r
    have : n * ((a * c * d * n) * (b * c * d * n) + (a * b * d) * (b * c * d * n) +
        (a * b * d) * (a * c * d * n)) = (a * b * c * d * d * n * n) * (n * c + a + b) := by ring
    rw [this, e]; ring

/-- The linear polynomial (A·n + B)/q, from a natural equation A·n + B = q·d. -/
theorem eval_lin' {A B q n d : ℕ} (hq : q ≠ 0) (h : A * n + B = q * d) :
    (C (1 / (q : ℚ)) * (C (A : ℚ) * X + C (B : ℚ))).eval (n : ℚ) = (d : ℚ) :=
  eval_lin (by exact_mod_cast hq) (by exact_mod_cast h)

/-- **Item 2b.** A family that passes the tree checker's `famLinOK M r w` (kinds 5–10: I1, I2,
I3, I4, II2, II3) makes the class r mod M solvable by polynomials: each Type I / Type II
parameter of the family is a polynomial in n (`ErdosStraus/Families.lean`). -/
theorem solvable_of_famLinOK {M r : ℕ} {w : Wit} (h : famLinOK M r w = true) :
    SolvableByPolynomials M r := by
  obtain ⟨kd, p, q, s⟩ := w
  simp only [famLinOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp, hq⟩, hs⟩, h⟩ := h
  have h4 : 4 * p * q ≠ 0 := by positivity
  have h4s : 4 * p * q * s ≠ 0 := by positivity
  split at h
  · -- I1 (a, d, f) = (p, q, s)
    refine solvable_typeI_of (C (p : ℚ))
      (C (1 / ((4 * p * q * s : ℕ) : ℚ)) * (C ((4 * p * p * q + 1 : ℕ) : ℚ) * X + C (s : ℚ)))
      (C (1 / ((4 * p * q : ℕ) : ℚ)) * (C ((1 : ℕ) : ℚ) * X + C (s : ℚ))) (C (q : ℚ))
      (fun k h0 => ?_)
    obtain ⟨t, ht⟩ := linOK_dvd' h k
    obtain ⟨c, ht0, hc, hc4, he⟩ := I1_eq h0 ht
    exact ⟨p, t, c, q, hp, ht0, hc, hq, by simp, eval_lin' h4s ht,
      eval_lin' h4 (by rw [hc4]; ring), by simp, he⟩
  split at h
  · -- I2 (a, c, f) = (p, q, s)
    simp only [Bool.and_eq_true] at h
    refine solvable_typeI_of (C (p : ℚ))
      (C (1 / ((s : ℕ) : ℚ)) * (C ((p : ℕ) : ℚ) * X + C (q : ℚ))) (C (q : ℚ))
      (C (1 / ((4 * p * q : ℕ) : ℚ)) * (C ((1 : ℕ) : ℚ) * X + C (s : ℚ))) (fun k h0 => ?_)
    obtain ⟨D, hD⟩ := linOK_dvd' h.1 k
    obtain ⟨B, hB⟩ := linOK_dvd' h.2 k
    obtain ⟨hB0, hD0, he⟩ := I2_eq h0 hq (by simpa using hD) hB
    exact ⟨p, B, q, D, hp, hB0, hq, hD0, by simp, eval_lin' (by omega) hB, by simp,
      eval_lin' h4 hD, he⟩
  split at h
  · -- I3 (c, d, f) = (p, q, s)
    simp only [Bool.and_eq_true] at h
    refine solvable_typeI_of (C (1 / ((4 * p * q : ℕ) : ℚ)) * (C ((1 : ℕ) : ℚ) * X + C (s : ℚ)))
      (C (1 / ((4 * p * q * s : ℕ) : ℚ)) * (X * X + C (s : ℚ) * X + C ((4 * p * p * q : ℕ) : ℚ)))
      (C (p : ℚ)) (C (q : ℚ)) (fun k h0 => ?_)
    obtain ⟨A, hA⟩ := linOK_dvd' h.1 k
    obtain ⟨B, hB⟩ := quadOK_dvd' h.2 k
    obtain ⟨hA0, hB0, he⟩ := I3_eq h0 hp hq (by simpa using hA) hB
    refine ⟨A, B, p, q, hA0, hB0, hp, hq, eval_lin' h4 hA, ?_, by simp, by simp, he⟩
    have hBq : ((M * k + r : ℕ) : ℚ) * (M * k + r : ℕ) + s * (M * k + r : ℕ) + (4 * p * p * q : ℕ)
        = ((4 * p * q * s : ℕ) : ℚ) * B := by exact_mod_cast hB
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    rw [hBq]; field_simp
  split at h
  · -- I4 (a, b, e) = (p, q, s)
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨Cv, hC⟩ := Nat.dvd_of_mod_eq_zero h.1
    refine solvable_typeI_of (C (p : ℚ)) (C (q : ℚ)) (C (Cv : ℚ))
      (C (1 / ((4 * p * q : ℕ) : ℚ)) * (C ((s : ℕ) : ℚ) * X + C ((1 : ℕ) : ℚ))) (fun k h0 => ?_)
    obtain ⟨D, hD⟩ := linOK_dvd' h.2 k
    obtain ⟨hC0, hD0, he⟩ := I4_eq hp hC hD
    exact ⟨p, q, Cv, D, hp, hq, hC0, hD0, by simp, by simp, by simp, eval_lin' h4 hD, he⟩
  split at h
  · -- II2 (a, d, f) = (p, q, s)
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    set Cv := (s + 1) / (4 * p * q)
    refine solvable_typeII_of (C (p : ℚ))
      (C (1 / ((s : ℕ) : ℚ)) * (C ((Cv : ℕ) : ℚ) * X + C ((p : ℕ) : ℚ))) (C (Cv : ℚ)) (C (q : ℚ))
      (fun k h0 => ?_)
    obtain ⟨B, hB⟩ := linOK_dvd' h.2 k
    obtain ⟨hB0, hC0, he⟩ := II2_eq hp (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.1)).symm hB
    exact ⟨p, B, Cv, q, hp, hB0, hC0, hq, by simp, eval_lin' (by omega) hB, by simp, by simp, he⟩
  split at h
  · -- II3 (a, d, e) = (p, q, s)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hd, hlt⟩ := h
    let Pm : ℚ[X] := C (1 / ((4 * p * q * s : ℕ) : ℚ)) *
      (C ((1 : ℕ) : ℚ) * X + C ((4 * p * p * q + s : ℕ) : ℚ))
    refine solvable_typeII_of (C (p : ℚ)) (C (s : ℚ) * Pm - C (p : ℚ)) Pm (C (q : ℚ))
      (fun k h0 => ?_)
    have hdvd := linOK_dvd' hd k
    obtain ⟨m, hm⟩ := hdvd
    have hmq : (M * k + r) + (4 * p * p * q + s) = 4 * p * q * s * m := by simpa using hm
    have hm' : m = (M * k + r + (4 * p * p * q + s)) / (4 * p * q * s) := by
      rw [hmq, Nat.mul_div_cancel_left _ (by positivity)]
    obtain ⟨B, hB0, hm0, hBm, he⟩ := II3_eq h0 hmq (Nat.lt_of_lt_of_le hlt (by
      rw [hm']; exact Nat.mul_le_mul_left _ (Nat.div_le_div_right (by omega))))
    have hPm : Pm.eval ((M * k + r : ℕ) : ℚ) = m := eval_lin' h4s hm
    refine ⟨p, B, m, q, hp, hB0, hm0, hq, by simp, ?_, hPm, by simp, he⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hPm]
    have : ((B + p : ℕ) : ℚ) = ((s * m : ℕ) : ℚ) := by rw [hBm]
    push_cast at this; linarith
  · contradiction

/-! ### 3. Divisor scaling -/

/-- **Item 3.** If q ≥ 2, q mod 840 is outside Mordell's six classes `EXC`, q | M and q | r,
then the class r mod M is solvable by polynomials: every n in it is a multiple of q, and a
solution (x₀, y₀, z₀) for q (from the main package's `mordell`) scales to
(x₀n/q, y₀n/q, z₀n/q), which are linear polynomials in n. -/
theorem solvable_of_divisor {M r q : ℕ} (h2 : 2 ≤ q) (hq : q % 840 ∉ EXC) (hqM : q ∣ M)
    (hqr : q ∣ r) : SolvableByPolynomials M r := by
  obtain ⟨x₀, y₀, z₀, hx, hy, hz, e⟩ := mordell q h2 hq
  have hq0 : (q : ℚ) ≠ 0 := by norm_cast; omega
  refine solvable_of_values (C ((x₀ : ℚ) / q) * X) (C ((y₀ : ℚ) / q) * X)
    (C ((z₀ : ℚ) / q) * X) 1 le_rfl (fun n hn hnr => ?_)
  have hmod : n ≡ r [MOD q] := (natModEq_of_zmod hnr).of_dvd hqM
  have hqn : q ∣ n := (Nat.modEq_zero_iff_dvd.mp (hmod.trans
    (Nat.modEq_zero_iff_dvd.mpr hqr)))
  obtain ⟨t, rfl⟩ := hqn
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simp at hn
    · exact h
  refine ⟨x₀ * t, y₀ * t, z₀ * t, Nat.mul_pos hx ht, Nat.mul_pos hy ht, Nat.mul_pos hz ht,
    ?_, ?_, ?_, ?_⟩
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; push_cast; field_simp
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; push_cast; field_simp
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; push_cast; field_simp
  · have : 4 * (x₀ * t) * (y₀ * t) * (z₀ * t) = (4 * x₀ * y₀ * z₀) * (t * t * t) := by ring
    rw [this, e]; ring

/-! ### The certificates' own check -/

/-- Every reason accepted by the tree checker's `entryOK` (any kind other than 0, the
exclusions) makes its class solvable by polynomials (M > 0). This covers kinds 1–2
(`witOK`), 3 (a divisor) and 5–10 (an Elsholtz–Tao family checked by `famLinOK`). -/
theorem solvable_of_entryOK {M c : ℕ} {exc : NatTree} {w : Wit} (_hM : 0 < M) (hk : w.1 ≠ 0)
    (h : entryOK M exc c w = true) : SolvableByPolynomials M c := by
  obtain ⟨k, a, b, x⟩ := w
  unfold entryOK at h
  split at h
  · exact absurd ‹_› hk
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at h
    obtain ⟨⟨⟨h2, hq⟩, hqM⟩, hqc⟩ := h
    exact solvable_of_divisor h2 (by simpa using hq) (Nat.dvd_of_mod_eq_zero hqM)
      (Nat.dvd_of_mod_eq_zero hqc)
  split at h
  · exact solvable_of_famLinOK h
  · exact solvable_of_witOK h

/-- The easy classes are reasons of the same kind: n even is the divisor q = 2, and
n ≡ 3 (mod 4) is the Type II witness (2, 1, 1, 1). -/
example : SolvableByPolynomials 2 0 := solvable_of_divisor (q := 2) le_rfl (by decide)
  dvd_rfl (dvd_zero 2)

example : SolvableByPolynomials 4 3 := solvable_of_witOK (w := (2, 1, 1, 1)) (by decide)

/-! ### The corollary -/

/-- A reason of one of the three kinds the main package uses, for the class `r mod M`. -/
inductive Reason
  /-- A Type I / Type II congruence witness `w`. -/
  | wit (M r : ℕ) (w : Wit)
  /-- An Elsholtz–Tao family: polynomials x, y, z in k, for n = M·k + r. -/
  | fam (M r : ℕ) (x y z : Poly)
  /-- A divisor q of the modulus and of the class. -/
  | div (M r q : ℕ)

/-- The modulus of a reason's class. -/
def Reason.modulus : Reason → ℕ
  | .wit M _ _ | .fam M _ _ _ _ | .div M _ _ => M

/-- The residue of a reason's class. -/
def Reason.residue : Reason → ℕ
  | .wit _ r _ | .fam _ r _ _ _ | .div _ r _ => r

/-- A reason is valid when the main package's own check accepts it, at a positive modulus. -/
def Reason.OK : Reason → Prop
  | .wit M r w => 0 < M ∧ witOK r M w = true
  | .fam M r x y z => 0 < M ∧ famOK M r x y z = true
  | .div M r q => 0 < M ∧ 2 ≤ q ∧ q % 840 ∉ EXC ∧ q ∣ M ∧ q ∣ r

/-- A valid reason makes its class solvable by polynomials (items 1–3). -/
theorem Reason.solvable {R : Reason} (h : R.OK) :
    SolvableByPolynomials R.modulus R.residue := by
  cases R with
  | wit M r w => exact solvable_of_witOK h.2
  | fam M r x y z => exact solvable_of_famOK h.1 h.2
  | div M r q => exact solvable_of_divisor h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- A valid reason has a positive modulus. -/
theorem Reason.modulus_pos {R : Reason} (h : R.OK) : 0 < R.modulus := by
  cases R <;> exact h.1

/-- Turn a list of valid reasons into the list of classes of `Optimality/Limit.lean`. -/
theorem Reason.classes {L : List Reason} (hL : ∀ R ∈ L, R.OK) :
    let K := L.map fun R => (R.modulus, (R.residue : ℤ))
    (∀ c ∈ K, 0 < c.1) ∧ (∀ c ∈ K, SolvableByPolynomials c.1 c.2) := by
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩ <;>
  · obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hc
    first | exact Reason.modulus_pos (hL R hR) | exact Reason.solvable (hL R hR)

/-- **Corollary (the limit of the method, for its own certificates).** For any finite list of
valid reasons (witnesses, families and divisors, at any moduli), above every bound there is a
prime in none of their classes. -/
theorem Reason.exists_prime_not_covered (L : List Reason) (hL : ∀ R ∈ L, R.OK) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ ∀ R ∈ L, ¬ p ≡ R.residue [MOD R.modulus] := by
  obtain ⟨hpos, hsol⟩ := Reason.classes hL
  obtain ⟨p, hp, hNp, hc⟩ := ErdosStrausOptimality.exists_prime_not_covered _ hpos hsol N
  refine ⟨p, hp, hNp, fun R hR hpR => hc _ (List.mem_map.mpr ⟨R, hR, rfl⟩) ?_⟩
  exact Int.natCast_modEq_iff.mpr hpR

/-- **Corollary**, as an infinite set: the primes in no class of a finite list of valid reasons
form an infinite set. -/
theorem Reason.infinite_primes_not_covered (L : List Reason) (hL : ∀ R ∈ L, R.OK) :
    {p : ℕ | p.Prime ∧ ∀ R ∈ L, ¬ p ≡ R.residue [MOD R.modulus]}.Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨N, hN⟩
  obtain ⟨p, hp, hNp, hc⟩ := Reason.exists_prime_not_covered L hL N
  exact absurd (hN ⟨hp, hc⟩) (not_le.mpr hNp)

/-- **Corollary**, in words: no finite set of valid reasons, at any moduli, covers all primes. -/
theorem Reason.not_covers_all_primes (L : List Reason) (hL : ∀ R ∈ L, R.OK) :
    ¬ ∀ p : ℕ, p.Prime → ∃ R ∈ L, p ≡ R.residue [MOD R.modulus] := by
  intro hcov
  obtain ⟨p, hp, -, hc⟩ := Reason.exists_prime_not_covered L hL 0
  obtain ⟨R, hR, hpR⟩ := hcov p hp
  exact hc R hR hpR

/-- **Corollary, for the tree checker's entries.** For any finite list of entries (M, c, w)
accepted by `entryOK` with a nonzero kind (that is, not an exclusion), at any positive moduli
and against any exclusion lists, infinitely many primes lie in none of the classes c mod M. -/
theorem entryOK_infinite_primes_not_covered (L : List (ℕ × ℕ × Wit))
    (hL : ∀ e ∈ L, 0 < e.1 ∧ e.2.2.1 ≠ 0 ∧ ∃ exc, entryOK e.1 exc e.2.1 e.2.2 = true) :
    {p : ℕ | p.Prime ∧ ∀ e ∈ L, ¬ p ≡ e.2.1 [MOD e.1]}.Infinite := by
  have hpos : ∀ c ∈ L.map fun e => (e.1, (e.2.1 : ℤ)), 0 < c.1 := by
    intro c hc; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc; exact (hL e he).1
  have hsol : ∀ c ∈ L.map fun e => (e.1, (e.2.1 : ℤ)), SolvableByPolynomials c.1 c.2 := by
    intro c hc; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hM, hk, exc, h⟩ := hL e he
    exact solvable_of_entryOK hM hk h
  refine Set.Infinite.mono ?_ (infinite_primes_not_covered _ hpos hsol)
  rintro p ⟨hp, hc⟩
  exact ⟨hp, fun e he hpe => hc _ (List.mem_map.mpr ⟨e, he, rfl⟩) (Int.natCast_modEq_iff.mpr hpe)⟩

end ErdosStrausOptimality
