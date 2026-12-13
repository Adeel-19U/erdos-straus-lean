import Xi5.PtsToPrimes
import Optimality.Bridge
import Optimality.Squares
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The points ξ_ℓ(τ) at ℓ = 2 and ℓ = 3 (Brief 62, item 1)

Briefs 32–45 work at primes ℓ ≥ 5 (`TauOK` needs ℓ ∤ 4τ). Brief 47 (`notes/consistency.md` §3) found
[computed] that at ℓ = 3 the classes τ ≡ 2 (mod 3) are covered by the witness II(1, 6, 7) and the classes
τ ≡ 1 (mod 3) are squares at 3; at ℓ = 2, ξ₂(1), ξ₂(9) are uncovered squares and the other odd τ have
witnesses. This file proves all of it, for **every** τ (not only τ ≤ 13):

**Square side** (`noWitnessAt_of_sqrt`, generic in ℓ): if τ is a square modulo every power of ℓ (and
ℓ ∤ τ), then every n agreeing with ξ_ℓ(τ) or ξ_ℓ(τ⁻¹) modulo M is the square of a unit mod M, so its class
is not solvable by polynomials (`Squares.lean`), while a witness would make it solvable (`Bridge.lean`).
The squares modulo every power come from Mathlib's Hensel lemma:
* `sqrt_pow_odd`: ℓ an odd prime, τ a non-zero square mod ℓ;
* `sqrt_pow_two`: ℓ = 2, τ ≡ 1 (mod 8).

So (Lean):
* `square_hard_odd`: for every odd prime ℓ and every τ that is a non-zero square mod ℓ,
  `NoWitnessAt ℓ τ ∧ NoWitnessAtInv ℓ τ` (this also reproves the square cases τ = 1, 4, 9 of Brief 39
  at every odd ℓ ∤ τ, without (★));
* `three_hard`: τ ≡ 1 (mod 3) ⇒ hard at 3;
* `two_hard`: τ ≡ 1 (mod 8) ⇒ hard at 2 (τ = 1, 9 among τ ≤ 13).

**Witness side** (`decide` on one residue):
* `three_covered`: τ ≡ 2 (mod 3) ⇒ ¬`NoWitnessAt 3 τ` and ¬`NoWitnessAtInv 3 τ`, by II(1, 6, 7) =
  `(2, 1, 6, 7)` at modulus 24 (the residue is 17);
* `two_covered_3mod4`: τ ≡ 3 (mod 4) ⇒ covered at 2, by `(2, 1, 1, 1)` at modulus 4 (residue 3);
* `two_covered_5mod8`: τ ≡ 5 (mod 8) ⇒ covered at 2, by `(2, 1, 2, 3)` at modulus 8 (residue 5).

So at ℓ = 2 (τ odd) and ℓ = 3 (3 ∤ τ) the picture is exact for every τ (`two_iff`, `three_iff`): hard iff
τ is a square at ℓ (τ ≡ 1 mod 8, resp. mod 3). With Brief 43 this completes τ ≤ 13 at every prime ℓ ∤ τ.

As for the rest of `Xi5`, this is about the covering method, not about the conjecture.
-/

namespace Xi5

open ErdosStrausOptimality

/-! ## The square side -/

/-- (ℓ^j·R).factorization ℓ = j for ℓ ∤ R. -/
theorem factorization_pow_mul_small {ℓ j R : ℕ} (hℓ : ℓ.Prime) (hR : ¬ ℓ ∣ R) :
    (ℓ ^ j * R).factorization ℓ = j := by
  have hR0 : R ≠ 0 := by rintro rfl; exact hR (dvd_zero ℓ)
  rw [Nat.factorization_mul (pow_ne_zero _ hℓ.ne_zero) hR0, Finsupp.add_apply,
    hℓ.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hR]
  simp

/-- If n ≡ x² modulo the ℓ-part of M (ℓ ∤ x) and n ≡ 1 modulo the rest, then no witness passes on the
class of n mod M: the class is a square of a unit mod M. -/
theorem noWitness_of_local_square {ℓ M n x : ℕ} (hℓ : ℓ.Prime) (hM : 0 < M)
    (hx : x * x ≡ n [MOD ℓ ^ M.factorization ℓ]) (hxℓ : ¬ ℓ ∣ x)
    (h1 : n ≡ 1 [MOD M / ℓ ^ M.factorization ℓ]) (w : Wit) : witOK (n % M) M w = false := by
  set q := ℓ ^ M.factorization ℓ
  set R := M / q
  have hco : Nat.Coprime q R := Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hℓ hM.ne')
  have hqR : q * R = M := Nat.ordProj_mul_ordCompl_eq_self M ℓ
  obtain ⟨a, ha1, ha2⟩ := Nat.chineseRemainder hco x 1
  -- a² ≡ n modulo q and modulo R, hence modulo M
  have hsq : a * a ≡ n [MOD M] := by
    rw [← hqR, ← Nat.modEq_and_modEq_iff_modEq_mul hco]
    exact ⟨(ha1.mul ha1).trans hx, by simpa using (ha2.mul ha2).trans h1.symm⟩
  have hcq : Nat.Coprime a q := by
    by_cases hv : M.factorization ℓ = 0
    · simp [q, hv]
    · apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hℓ]
      intro hda
      have hax : a ≡ x [MOD ℓ] := ha1.of_dvd (dvd_pow_self ℓ hv)
      exact hxℓ (Nat.modEq_zero_iff_dvd.mp (hax.symm.trans (Nat.modEq_zero_iff_dvd.mpr hda)))
  have hcR : Nat.Coprime a R := by
    unfold Nat.Coprime; rw [ha2.gcd_eq]; simp
  have hu : Nat.gcd a M = 1 := by
    rw [← hqR]; exact Nat.Coprime.mul_right hcq hcR
  cases hw : witOK (n % M) M w
  · rfl
  · exact absurd (solvable_of_witOK hw) (no_poly_of_unit_square hM a hu hsq)

/-- **Square side, generic.** If ℓ ∤ τ and τ is a square modulo every power of ℓ, then ξ_ℓ(τ) and
ξ_ℓ(τ⁻¹) lie in no witness class. -/
theorem noWitnessAt_of_sqrt {ℓ τ : ℕ} (hℓ : ℓ.Prime) (hτ : ¬ ℓ ∣ τ)
    (hsq : ∀ j, ∃ x, x * x ≡ τ [MOD ℓ ^ j]) : NoWitnessAt ℓ τ ∧ NoWitnessAtInv ℓ τ := by
  -- a square root of τ mod ℓ^j is prime to ℓ when j ≥ 1; for j = 0 use 1
  have root : ∀ j, ∃ x, x * x ≡ τ [MOD ℓ ^ j] ∧ ¬ ℓ ∣ x := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨1, by simp [Nat.modEq_one], hℓ.not_dvd_one⟩
    · obtain ⟨x, hx⟩ := hsq j
      refine ⟨x, hx, fun hd => hτ ?_⟩
      have h1 : x * x ≡ τ [MOD ℓ] := hx.of_dvd (dvd_pow_self ℓ hj.ne')
      exact (Nat.modEq_zero_iff_dvd.mp (h1.symm.trans
        (Nat.modEq_zero_iff_dvd.mpr (Dvd.dvd.mul_right hd x))))
  constructor
  · intro M n hM hag w
    obtain ⟨x, hx, hxℓ⟩ := root (M.factorization ℓ)
    exact noWitness_of_local_square hℓ hM (hx.trans hag.1.symm) hxℓ hag.2 w
  · intro M n hM hag w
    rcases Nat.eq_zero_or_pos (M.factorization ℓ) with hv | hv
    · -- trivial ℓ-part: 1 is a root
      exact noWitness_of_local_square (x := 1) hℓ hM (by rw [hv]; simp [Nat.modEq_one])
        hℓ.not_dvd_one hag.2 w
    obtain ⟨x, hx, hxℓ⟩ := root (M.factorization ℓ)
    -- (x·n)² = x²·n² ≡ τ·n·n ≡ n
    have key : (x * n) * (x * n) ≡ n [MOD ℓ ^ M.factorization ℓ] := by
      have : (x * n) * (x * n) = (x * x) * n * n := by ring
      rw [this]
      calc (x * x) * n * n ≡ τ * n * n [MOD ℓ ^ M.factorization ℓ] := (hx.mul_right n).mul_right n
        _ ≡ 1 * n [MOD ℓ ^ M.factorization ℓ] := hag.1.mul_right n
        _ = n := one_mul n
    have hnℓ : ¬ ℓ ∣ x * n := by
      intro hd
      have h1 : τ * n ≡ 1 [MOD ℓ] := hag.1.of_dvd (dvd_pow_self ℓ hv.ne')
      have hn : ℓ ∣ n := by
        rcases (Nat.Prime.dvd_mul hℓ).mp hd with h | h
        · exact absurd h hxℓ
        · exact h
      exact hℓ.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (h1.symm.trans
        (Nat.modEq_zero_iff_dvd.mpr (Dvd.dvd.mul_left hn τ))))
    exact noWitness_of_local_square hℓ hM key hnℓ hag.2 w

/-! ## Square roots modulo every power (Hensel) -/

/-- A p-adic square root of τ gives a square root of τ modulo every power of p. -/
theorem sqrt_pow_of_padic {p : ℕ} [hp : Fact p.Prime] {τ : ℕ} (z : ℤ_[p]) (hz : z * z = τ) (j : ℕ) :
    ∃ x : ℕ, x * x ≡ τ [MOD p ^ j] := by
  have : NeZero (p ^ j) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  refine ⟨(PadicInt.toZModPow j z).val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, ← map_mul, hz, map_natCast]

/-- p-adic square root by Hensel's lemma, for F = X² − τ at a with ‖F(a)‖ < ‖F′(a)‖². -/
theorem padic_sqrt_of_hensel {p : ℕ} [Fact p.Prime] {τ : ℕ} (a : ℤ_[p])
    (h : ‖a ^ 2 - (τ : ℤ_[p])‖ < ‖2 * a‖ ^ 2) : ∃ z : ℤ_[p], z * z = τ := by
  set F : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C (τ : ℤ)
  have hF : ∀ y : ℤ_[p], F.aeval y = y ^ 2 - τ := by intro y; simp [F]
  have hF' : ∀ y : ℤ_[p], F.derivative.aeval y = 2 * y := by
    intro y; simp [F, map_ofNat]
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := F) (a := a) (by rw [hF, hF']; exact h)
  refine ⟨z, ?_⟩
  rw [hF] at hz
  linear_combination hz

/-- **Hensel, odd p.** If p is an odd prime and τ ≡ s² (mod p) with p ∤ τ, then τ is a square modulo
every power of p. -/
theorem sqrt_pow_odd {p τ s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hτ : ¬ p ∣ τ)
    (hs : s * s ≡ τ [MOD p]) (j : ℕ) : ∃ x : ℕ, x * x ≡ τ [MOD p ^ j] := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨z, hz⟩ := padic_sqrt_of_hensel (p := p) (τ := τ) (s : ℤ_[p]) (by
    have hsp : ¬ p ∣ s := fun hd => hτ (Nat.modEq_zero_iff_dvd.mp
      (hs.symm.trans (Nat.modEq_zero_iff_dvd.mpr (Dvd.dvd.mul_right hd s))))
    have h1 : ‖(((s : ℤ) ^ 2 - τ : ℤ) : ℤ_[p])‖ < 1 := by
      rw [PadicInt.norm_int_lt_one_iff_dvd]
      have := hs.symm.dvd
      push_cast at this
      simpa [sq] using this
    have h2 : ‖((2 * s : ℤ) : ℤ_[p])‖ = 1 := by
      apply le_antisymm (PadicInt.norm_le_one _)
      apply not_lt.mp
      rw [PadicInt.norm_int_lt_one_iff_dvd]
      intro hd
      have : p ∣ 2 * s := by exact_mod_cast hd
      rcases (Nat.Prime.dvd_mul hp).mp this with h | h
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      · exact hsp h
    push_cast at h1 h2
    rw [h2]; simpa using h1)
  exact sqrt_pow_of_padic z hz j

/-- **Hensel, p = 2.** If τ ≡ 1 (mod 8), then τ is a square modulo every power of 2. -/
theorem sqrt_pow_two {τ : ℕ} (hτ : τ % 8 = 1) (j : ℕ) : ∃ x : ℕ, x * x ≡ τ [MOD 2 ^ j] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨z, hz⟩ := padic_sqrt_of_hensel (p := 2) (τ := τ) 1 (by
    have h1 : ‖(((1 : ℤ) - τ : ℤ) : ℤ_[2])‖ ≤ ((2 : ℕ) : ℝ) ^ (-(3 : ℕ) : ℤ) := by
      rw [PadicInt.norm_int_le_pow_iff_dvd]
      have : (8 : ℤ) ∣ (τ : ℤ) - 1 := by omega
      simpa using (dvd_sub_comm.mp this)
    have h2 : ‖((2 : ℕ) : ℤ_[2])‖ = (2 : ℝ)⁻¹ := PadicInt.norm_p
    push_cast at h1 h2
    rw [mul_one, h2, ← norm_neg, neg_sub]
    rw [← norm_neg, neg_sub] at h1
    simp only [one_pow]
    calc _ ≤ (2 : ℝ) ^ (-(3 : ℤ)) := h1
      _ < ((2 : ℝ)⁻¹) ^ 2 := by norm_num)
  exact sqrt_pow_of_padic z hz j

/-! ## Square side at ℓ = 2, ℓ = 3 and every odd ℓ -/

/-- **Every square is hard at every odd prime** [Lean]: if ℓ is an odd prime and τ ≡ s² (mod ℓ) with
ℓ ∤ τ, then ξ_ℓ(τ) and ξ_ℓ(τ⁻¹) lie in no witness class. -/
theorem square_hard_odd {ℓ τ s : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (hτ : ¬ ℓ ∣ τ)
    (hs : s * s ≡ τ [MOD ℓ]) : NoWitnessAt ℓ τ ∧ NoWitnessAtInv ℓ τ :=
  noWitnessAt_of_sqrt hℓ hτ (sqrt_pow_odd hℓ h2 hτ hs)

/-- **ℓ = 3, square side** [Lean]: τ ≡ 1 (mod 3) ⇒ ξ₃(τ), ξ₃(τ⁻¹) lie in no witness class. -/
theorem three_hard {τ : ℕ} (h : τ % 3 = 1) : NoWitnessAt 3 τ ∧ NoWitnessAtInv 3 τ :=
  square_hard_odd (s := 1) Nat.prime_three (by decide) (by omega) (by
    show 1 % 3 = τ % 3; omega)

/-- **ℓ = 2, square side** [Lean]: τ ≡ 1 (mod 8) ⇒ ξ₂(τ), ξ₂(τ⁻¹) lie in no witness class. -/
theorem two_hard {τ : ℕ} (h : τ % 8 = 1) : NoWitnessAt 2 τ ∧ NoWitnessAtInv 2 τ :=
  noWitnessAt_of_sqrt Nat.prime_two (by omega) (sqrt_pow_two h)

/-! ## Witness side -/

theorem factorization_24_3 : (24 : ℕ).factorization 3 = 1 := by
  have h := factorization_pow_mul_small (j := 1) (R := 8) Nat.prime_three (by decide)
  rwa [show 3 ^ 1 * 8 = 24 by norm_num] at h

theorem factorization_4_2 : (4 : ℕ).factorization 2 = 2 := by
  have h := factorization_pow_mul_small (j := 2) (R := 1) Nat.prime_two (by decide)
  rwa [show 2 ^ 2 * 1 = 4 by norm_num] at h

theorem factorization_8_2 : (8 : ℕ).factorization 2 = 3 := by
  have h := factorization_pow_mul_small (j := 3) (R := 1) Nat.prime_two (by decide)
  rwa [show 2 ^ 3 * 1 = 8 by norm_num] at h

/-- **ℓ = 3, witness side** [Lean]: τ ≡ 2 (mod 3) ⇒ ξ₃(τ) and ξ₃(τ⁻¹) are in the class 17 mod 24 of the
witness II(1, 6, 7) = `(2, 1, 6, 7)`. -/
theorem three_covered {τ : ℕ} (h : τ % 3 = 2) : ¬ NoWitnessAt 3 τ ∧ ¬ NoWitnessAtInv 3 τ := by
  have hw : witOK (17 % 24) 24 (2, 1, 6, 7) = true := by decide
  constructor
  · intro H
    have := H 24 17 (by norm_num) (by
      unfold AgreesL; rw [factorization_24_3]; simp [Nat.ModEq]; omega) (2, 1, 6, 7)
    rw [hw] at this; exact Bool.noConfusion this
  · intro H
    have := H 24 17 (by norm_num) (by
      unfold AgreesInvL; rw [factorization_24_3]; simp [Nat.ModEq]; omega) (2, 1, 6, 7)
    rw [hw] at this; exact Bool.noConfusion this

/-- **ℓ = 2, witness side, τ ≡ 3 (mod 4)** [Lean]: ξ₂(τ) and ξ₂(τ⁻¹) are in the class 3 mod 4 of the
witness `(2, 1, 1, 1)`. -/
theorem two_covered_3mod4 {τ : ℕ} (h : τ % 4 = 3) : ¬ NoWitnessAt 2 τ ∧ ¬ NoWitnessAtInv 2 τ := by
  have hw : witOK (3 % 4) 4 (2, 1, 1, 1) = true := by decide
  constructor
  · intro H
    have := H 4 3 (by norm_num) (by
      unfold AgreesL; rw [factorization_4_2]; simp [Nat.ModEq]; omega) (2, 1, 1, 1)
    rw [hw] at this; exact Bool.noConfusion this
  · intro H
    have := H 4 3 (by norm_num) (by
      unfold AgreesInvL; rw [factorization_4_2]; simp [Nat.ModEq]; omega) (2, 1, 1, 1)
    rw [hw] at this; exact Bool.noConfusion this

/-- **ℓ = 2, witness side, τ ≡ 5 (mod 8)** [Lean]: ξ₂(τ) and ξ₂(τ⁻¹) are in the class 5 mod 8 of the
witness `(2, 1, 2, 3)`. -/
theorem two_covered_5mod8 {τ : ℕ} (h : τ % 8 = 5) : ¬ NoWitnessAt 2 τ ∧ ¬ NoWitnessAtInv 2 τ := by
  have hw : witOK (5 % 8) 8 (2, 1, 2, 3) = true := by decide
  constructor
  · intro H
    have := H 8 5 (by norm_num) (by
      unfold AgreesL; rw [factorization_8_2]; simp [Nat.ModEq]; omega) (2, 1, 2, 3)
    rw [hw] at this; exact Bool.noConfusion this
  · intro H
    have := H 8 5 (by norm_num) (by
      unfold AgreesInvL; rw [factorization_8_2]; simp [Nat.ModEq]; omega) (2, 1, 2, 3)
    rw [hw] at this; exact Bool.noConfusion this

/-! ## The exact picture at ℓ = 2 and ℓ = 3 -/

/-- **ℓ = 3** [Lean]: for 3 ∤ τ, ξ₃(τ) lies in no witness class iff τ ≡ 1 (mod 3). -/
theorem three_iff {τ : ℕ} (hτ : τ % 3 ≠ 0) : NoWitnessAt 3 τ ↔ τ % 3 = 1 := by
  constructor
  · intro H; by_contra h; exact (three_covered (by omega)).1 H
  · intro h; exact (three_hard h).1

/-- **ℓ = 3, inverse point** [Lean]. -/
theorem three_inv_iff {τ : ℕ} (hτ : τ % 3 ≠ 0) : NoWitnessAtInv 3 τ ↔ τ % 3 = 1 := by
  constructor
  · intro H; by_contra h; exact (three_covered (by omega)).2 H
  · intro h; exact (three_hard h).2

/-- **ℓ = 2** [Lean]: for odd τ, ξ₂(τ) lies in no witness class iff τ ≡ 1 (mod 8). -/
theorem two_iff {τ : ℕ} (hτ : τ % 2 = 1) : NoWitnessAt 2 τ ↔ τ % 8 = 1 := by
  constructor
  · intro H; by_contra h
    rcases (by omega : τ % 4 = 3 ∨ τ % 8 = 5) with h' | h'
    · exact (two_covered_3mod4 h').1 H
    · exact (two_covered_5mod8 h').1 H
  · intro h; exact (two_hard h).1

/-- **ℓ = 2, inverse point** [Lean]. -/
theorem two_inv_iff {τ : ℕ} (hτ : τ % 2 = 1) : NoWitnessAtInv 2 τ ↔ τ % 8 = 1 := by
  constructor
  · intro H; by_contra h
    rcases (by omega : τ % 4 = 3 ∨ τ % 8 = 5) with h' | h'
    · exact (two_covered_3mod4 h').2 H
    · exact (two_covered_5mod8 h').2 H
  · intro h; exact (two_hard h).2

/-- **τ ≤ 13 at ℓ = 2, 3** [Lean] (Brief 47 §3): the hard τ are exactly 1, 9 at ℓ = 2 (τ odd) and
1, 4, 7, 10, 13 at ℓ = 3 (3 ∤ τ); every other such τ ≤ 13 is covered by a witness. -/
theorem small_tau_two_three :
    (∀ τ ∈ Finset.range 14, τ % 2 = 1 →
      ((NoWitnessAt 2 τ ↔ τ ∈ ({1, 9} : Finset ℕ)) ∧ (NoWitnessAtInv 2 τ ↔ τ ∈ ({1, 9} : Finset ℕ)))) ∧
    (∀ τ ∈ Finset.range 14, τ % 3 ≠ 0 →
      ((NoWitnessAt 3 τ ↔ τ ∈ ({1, 4, 7, 10, 13} : Finset ℕ)) ∧
        (NoWitnessAtInv 3 τ ↔ τ ∈ ({1, 4, 7, 10, 13} : Finset ℕ)))) := by
  refine ⟨fun τ hτ h => ?_, fun τ hτ h => ?_⟩
  · rw [two_iff h, two_inv_iff h]
    have : τ % 8 = 1 ↔ τ ∈ ({1, 9} : Finset ℕ) := by
      simp only [Finset.mem_range] at hτ; interval_cases τ <;> simp_all
    exact ⟨this, this⟩
  · rw [three_iff h, three_inv_iff h]
    have : τ % 3 = 1 ↔ τ ∈ ({1, 4, 7, 10, 13} : Finset ℕ) := by
      simp only [Finset.mem_range] at hτ; interval_cases τ <;> simp_all
    exact ⟨this, this⟩

end Xi5
