import Xi5.ThreeFiveHard
import Xi5.NonRes

/-!
# Squares are hard at every odd prime (brief 55, corollaries)

`Xi5/NonRes.lean` proves that (★) has no solution with Z a power of ℓ when τ is a square mod the
odd prime ℓ (`star_false_of_sq`). Fed into `abL_shape` (TwoHard) and `abL_mem_false_of`
(ThreeFiveHard), this gives, for **every** τ and every odd prime ℓ ∤ τ with τ a square mod ℓ,
without any bound on the solutions of (★):

* `sq_not_in_abL`, `sq_inv_not_in_abL`: ξ_ℓ(τ), ξ_ℓ(τ⁻¹) lie in no type-ab family class at ℓ
  (II1; I4; I2 with ℓ ∤ f), at any modulus;
* `sq_not_in_witness`, `sq_inv_not_in_witness`: no witness passes `witOK` on the class of a number
  agreeing with ξ_ℓ(τ) (resp. ξ_ℓ(τ⁻¹)) modulo M.

In particular a square τ is hard at every odd prime ℓ ∤ τ (Brief 46's "hard at every ℓ ∤ 2τ"
for the squares, now for every square, not only τ = 1, 4, 9). For τ a residue mod ℓ the point
ξ_ℓ(τ) is a square of a unit, so this agrees with the classical square obstruction
(`Optimality/Squares.lean`); here it comes out of the (★) route of Briefs 32/36/39, which is what
Brief 45 extends. About the covering method, not the conjecture.
-/

open scoped NumberTheorySymbols

namespace Xi5

theorem not_dvd_four_of_ne_two {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) : ¬ ℓ ∣ 4 := by
  intro h
  have : ℓ ∣ 2 := hℓ.dvd_of_dvd_pow (show ℓ ∣ 2 ^ 2 by simpa using h)
  exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp this)

/-- The ab shape is impossible at an odd prime ℓ ∤ τ when τ is a square mod ℓ (any τ). -/
theorem sq_shape {τ ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hτ : ¬ ℓ ∣ τ)
    (hsq : IsSquare ((τ : ℤ) : ZMod ℓ)) {j Q a b e : ℕ} :
    0 < a → 0 < b → 0 < e → 4 * a * b = ℓ ^ j * Q → ¬ ℓ ∣ Q →
      Q ∣ e + 1 → (ℓ ^ j ∣ e + τ ∨ ℓ ^ j ∣ τ * e + 1) → e ∣ a + b → False :=
  fun ha hb he h1 hQ h2 hT h4 =>
    abL_shape Fact.out (not_dvd_four_of_ne_two Fact.out hℓ2) hτ (star_false_of_sq hℓ2 hsq)
      ha hb he h1 hQ h2 hT h4

theorem sq_not_mem {inv : Bool} {τ ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hτ : ¬ ℓ ∣ τ)
    (hsq : IsSquare ((τ : ℤ) : ZMod ℓ)) {F : Fam} (hF : F.Pos) (hab : F.IsABL ℓ) {n : ℕ}
    (hnP : Tgt inv τ (ℓ ^ F.modulus.factorization ℓ) n)
    (hnQ : n ≡ 1 [MOD F.modulus / ℓ ^ F.modulus.factorization ℓ]) : ¬ F.Mem n := by
  have hℓ : ℓ.Prime := Fact.out
  have hm := Fam.modulus_pos hF
  exact abL_mem_false_of hℓ (sq_shape hℓ2 hτ hsq) (Nat.not_dvd_ordCompl hℓ hm.ne') hnP hnQ hF
    hab (Nat.ordProj_mul_ordCompl_eq_self _ ℓ)

/-- For τ a square mod the odd prime ℓ ∤ τ, ξ_ℓ(τ) lies in no type-ab family class at ℓ. -/
theorem sq_not_in_abL {τ ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hτ : ¬ ℓ ∣ τ)
    (hsq : IsSquare ((τ : ℤ) : ZMod ℓ)) (F : Fam) (hF : F.Pos) (hab : F.IsABL ℓ) (n : ℕ)
    (hn : AgreesL ℓ τ F.modulus n) : ¬ F.Mem n :=
  sq_not_mem (inv := false) hℓ2 hτ hsq hF hab hn.1 hn.2

/-- For τ a square mod the odd prime ℓ ∤ τ, ξ_ℓ(τ⁻¹) lies in no type-ab family class at ℓ. -/
theorem sq_inv_not_in_abL {τ ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hτ : ¬ ℓ ∣ τ)
    (hsq : IsSquare ((τ : ℤ) : ZMod ℓ)) (F : Fam) (hF : F.Pos) (hab : F.IsABL ℓ) (n : ℕ)
    (hn : AgreesInvL ℓ τ F.modulus n) : ¬ F.Mem n :=
  sq_not_mem (inv := true) hℓ2 hτ hsq hF hab hn.1 hn.2

/-- For τ a square mod the odd prime ℓ ∤ τ: no witness passes `witOK` on the class of a number
agreeing with ξ_ℓ(τ) modulo M. -/
theorem sq_not_in_witness {τ ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hτ : ¬ ℓ ∣ τ)
    (hsq : IsSquare ((τ : ℤ) : ZMod ℓ)) {M n : ℕ} (hM : 0 < M) (hn : AgreesL ℓ τ M n)
    (w : Wit) : witOK (n % M) M w = false :=
  no_witness_of_II1_I4 (hn.coprime Fact.out hτ)
    (fun a b e ha hb he hD => sq_not_in_abL hℓ2 hτ hsq (Fam.II1 a b e) ⟨ha, hb, he⟩ trivial n
      (hn.of_dvd hM.ne' hD))
    (fun a b e ha hb he hD => sq_not_in_abL hℓ2 hτ hsq (Fam.I4 a b e) ⟨ha, hb, he⟩ trivial n
      (hn.of_dvd hM.ne' hD)) w

/-- The same for ξ_ℓ(τ⁻¹). -/
theorem sq_inv_not_in_witness {τ ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hτ : ¬ ℓ ∣ τ)
    (hsq : IsSquare ((τ : ℤ) : ZMod ℓ)) {M n : ℕ} (hM : 0 < M) (hn : AgreesInvL ℓ τ M n)
    (w : Wit) : witOK (n % M) M w = false :=
  no_witness_of_II1_I4 hn.coprime
    (fun a b e ha hb he hD => sq_inv_not_in_abL hℓ2 hτ hsq (Fam.II1 a b e) ⟨ha, hb, he⟩ trivial n
      (hn.of_dvd hM.ne' hD))
    (fun a b e ha hb he hD => sq_inv_not_in_abL hℓ2 hτ hsq (Fam.I4 a b e) ⟨ha, hb, he⟩ trivial n
      (hn.of_dvd hM.ne' hD)) w

/-- Every perfect square τ = s² is hard at every odd prime ℓ ∤ τ. -/
theorem square_not_in_witness {s ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hτ : ¬ ℓ ∣ s ^ 2)
    {M n : ℕ} (hM : 0 < M) (hn : AgreesL ℓ (s ^ 2) M n) (w : Wit) :
    witOK (n % M) M w = false :=
  sq_not_in_witness hℓ2 hτ ⟨(s : ZMod ℓ), by push_cast; ring⟩ hM hn w

end Xi5
