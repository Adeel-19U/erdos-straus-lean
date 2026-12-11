import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# The quadratic-reciprocity core

The sign computation behind the constraint on solutions for primes (see
`Optimality/PrimeConstraint.lean`).
-/

open scoped NumberTheorySymbols

namespace ErdosStrausOptimality

theorem chi8_sq {e : ℕ} (he : Odd e) : (ZMod.χ₈ e : ℤ) ^ 2 = 1 := by
  have h2 : e % 2 = 1 := Nat.odd_iff.mp he
  rw [ZMod.χ₈_nat_eq_if_mod_eight]
  split_ifs <;> simp_all

theorem chi4_val {e : ℕ} (he : e % 4 = 1 ∨ e % 4 = 3) :
    (ZMod.χ₄ e : ℤ) = if e % 4 = 1 then 1 else -1 := by
  rcases he with h | h
  · simp [ZMod.χ₄_nat_one_mod_four h, h]
  · simp [ZMod.χ₄_nat_three_mod_four h, h]

/-- With `J(p | Q) = χ₄(Q) J(e | Q)`, `J(Q | e) χ₈(e)^k = χ₄(e)`, `p e ≡ 3 (mod 4)` and
`χ₈(p) = χ₈(e)` when `k > 0`: then `χ₄(p) χ₈(p)^k J(Q | p) = -1`. -/
theorem jacobi_core {p e Q k : ℕ} (hp : Odd p) (he : Odd e) (hQ : Odd Q)
    (hpe : (p % 4 = 1 ∧ e % 4 = 3) ∨ (p % 4 = 3 ∧ e % 4 = 1))
    (h8 : 0 < k → ZMod.χ₈ p = ZMod.χ₈ e)
    (hpQ : J(p | Q) = ZMod.χ₄ Q * J(e | Q))
    (hQe : J(Q | e) * ZMod.χ₈ e ^ k = ZMod.χ₄ e) :
    ZMod.χ₄ p * ZMod.χ₈ p ^ k * J(Q | p) = -1 := by
  -- Step 1: J(Q | p) = J(Q | e).
  have hQpe : J(Q | p) = J(Q | e) := by
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hQ) with hQ1 | hQ3
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four hQ1 hp, hpQ, ZMod.χ₄_nat_one_mod_four hQ1,
        one_mul, jacobiSym.quadratic_reciprocity_one_mod_four' he hQ1]
    · rcases hpe with ⟨hp1, he3⟩ | ⟨hp3, he1⟩
      · rw [jacobiSym.quadratic_reciprocity_one_mod_four' hQ hp1, hpQ,
          ZMod.χ₄_nat_three_mod_four hQ3, jacobiSym.quadratic_reciprocity_three_mod_four he3 hQ3]
        ring
      · rw [jacobiSym.quadratic_reciprocity_three_mod_four hQ3 hp3, hpQ,
          ZMod.χ₄_nat_three_mod_four hQ3, jacobiSym.quadratic_reciprocity_one_mod_four he1 hQ]
        ring
  -- Step 2: J(Q | e) = χ₄(e) χ₈(e)^k.
  have hsq : (ZMod.χ₈ e : ℤ) ^ k * ZMod.χ₈ e ^ k = 1 := by
    rw [← mul_pow, ← sq, chi8_sq he, one_pow]
  have hJ : J(Q | e) = ZMod.χ₄ e * ZMod.χ₈ e ^ k := by
    calc J(Q | e) = J(Q | e) * (ZMod.χ₈ e ^ k * ZMod.χ₈ e ^ k) := by rw [hsq, mul_one]
      _ = ZMod.χ₄ e * ZMod.χ₈ e ^ k := by rw [← mul_assoc, hQe]
  -- Step 3: the signs.
  have h48 : (ZMod.χ₈ p : ℤ) ^ k * ZMod.χ₈ e ^ k = 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [h8 hk, hsq]
  have h44 : (ZMod.χ₄ p : ℤ) * ZMod.χ₄ e = -1 := by
    rcases hpe with ⟨hp1, he3⟩ | ⟨hp3, he1⟩
    · rw [ZMod.χ₄_nat_one_mod_four hp1, ZMod.χ₄_nat_three_mod_four he3]; norm_num
    · rw [ZMod.χ₄_nat_three_mod_four hp3, ZMod.χ₄_nat_one_mod_four he1]; norm_num
  rw [hQpe, hJ]
  calc (ZMod.χ₄ p : ℤ) * ZMod.χ₈ p ^ k * (ZMod.χ₄ e * ZMod.χ₈ e ^ k)
      = (ZMod.χ₄ p * ZMod.χ₄ e) * (ZMod.χ₈ p ^ k * ZMod.χ₈ e ^ k) := by ring
    _ = -1 := by rw [h44, h48]; norm_num

end ErdosStrausOptimality

namespace ErdosStrausOptimality

/-- The constraint in terms of Elsholtz–Tao parameters: `J(-(a b m²) | p) = -1`. -/
theorem jacobi_params {p a b e m : ℕ} (hp : Odd p) (ha : 0 < a) (hb : 0 < b) (he : Odd e)
    (hpe : (p % 4 = 1 ∧ e % 4 = 3) ∨ (p % 4 = 3 ∧ e % 4 = 1))
    (h8 : 2 ∣ a * b → ZMod.χ₈ p = ZMod.χ₈ e)
    (hpQ : ∀ Q, Odd Q → Q ∣ a * b → J(p | Q) = ZMod.χ₄ Q * J(e | Q))
    (hab : ((a * b : ℕ) : ℤ) % e = (-(a : ℤ) ^ 2) % e) (hae : Nat.Coprime a e)
    (hm : Nat.Coprime m p) :
    J(-((a * b * m ^ 2 : ℕ) : ℤ) | p) = -1 := by
  obtain ⟨k, Q, hQ2, hQ⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.mul_pos ha hb).ne' 2 (by decide)
  have hQodd : Odd Q := Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp hQ2)
  have hQdvd : Q ∣ a * b := ⟨2 ^ k, by rw [hQ, mul_comm]⟩
  -- J(-(ab m²) | p) = χ₄(p) χ₈(p)^k J(Q | p)
  have hmz : Int.gcd (m : ℤ) p = 1 := by simpa [Int.gcd_natCast_natCast] using hm
  have hsplit : J(-((a * b * m ^ 2 : ℕ) : ℤ) | p) = ZMod.χ₄ p * ZMod.χ₈ p ^ k * J(Q | p) := by
    have : (-((a * b * m ^ 2 : ℕ) : ℤ)) = (-1) * ((2 : ℤ) ^ k * Q) * (m : ℤ) ^ 2 := by
      rw [show a * b = 2 ^ k * Q from hQ]; push_cast; ring
    rw [this, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left,
      jacobiSym.at_neg_one hp, jacobiSym.at_two hp, jacobiSym.sq_one' hmz, mul_one]
    ring
  rw [hsplit]
  refine jacobi_core hp he hQodd hpe (fun hk => h8 ?_) (hpQ Q hQodd hQdvd) ?_
  · rw [hQ]; exact Dvd.dvd.mul_right (dvd_pow_self 2 hk.ne') Q
  · -- J(Q | e) χ₈(e)^k = J(ab | e) = J(-a² | e) = χ₄(e)
    have hae' : Int.gcd (a : ℤ) e = 1 := by simpa [Int.gcd_natCast_natCast] using hae
    have h1 : J(((a * b : ℕ) : ℤ) | e) = ZMod.χ₄ e := by
      rw [jacobiSym.mod_left' hab, neg_eq_neg_one_mul, jacobiSym.mul_left, jacobiSym.at_neg_one he,
        jacobiSym.sq_one' hae', mul_one]
    have h2 : J(((a * b : ℕ) : ℤ) | e) = ZMod.χ₈ e ^ k * J(Q | e) := by
      rw [show a * b = 2 ^ k * Q from hQ]; push_cast
      rw [jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.at_two he]
    rw [← h1, h2]; ring

end ErdosStrausOptimality
