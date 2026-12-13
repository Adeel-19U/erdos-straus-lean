import Xi5.TwoHard
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# From uncovered points to primes with large witnesses (brief 37)

Brief 22's compactness + Dirichlet argument, in Lean, in a weaker form: it bounds the witness
modulus (`w.modulus > X`) and does not fix the least non-residue n₂(p) = ℓ or bound ab, as
Brief 22's paper version does. Suppose the profinite point ξ_ℓ(τ) (τ at the
prime ℓ, 1 at every other prime) lies in no witness class: for every modulus M > 0, no witness
passes `witOK` on the class mod M of any n that agrees with ξ_ℓ(τ) modulo M (`NoWitnessAt ℓ τ`;
this is exactly what `two_not_in_witness` concludes for τ = 2). Then for every bound X and every
fixed modulus Q prime to ℓ, infinitely many primes p have

* p ≡ τ (mod ℓ) and p ≡ 1 (mod Q), and
* no witness of modulus ≤ X: `witOK (p % M) M w = false` for every 0 < M ≤ X and every w
  (equivalently, `X < w.modulus` for every witness that passes at any modulus).

**Proof.** Put L = ℓ·Q·X!. By the Chinese remainder theorem pick a with a ≡ τ modulo the ℓ-part of
L and a ≡ 1 modulo the rest; a is prime to L. By Dirichlet's theorem
(`Nat.forall_exists_prime_gt_and_modEq`) there are primes p ≡ a (mod L) above every bound. Each
such p agrees with ξ_ℓ(τ) modulo L, hence modulo every M ∣ L, in particular every M ≤ X; so no
witness passes at M.

**Results.**
* `infinite_primes_no_small_witness` (generic in the point),
  `infinite_primes_no_small_witness_modulus` (the same, stated with `w.modulus`);
* with brief 32: `two_infinite_primes_no_small_witness` (and the `w.modulus` form): for every
  prime ℓ ≥ 7, every X and every Q prime to ℓ, infinitely many primes p ≡ 2 (mod ℓ), p ≡ 1 (mod Q)
  have no witness of modulus ≤ X; `two_infinite_primes_no_small_witness'` is the case Q = 1;
* the same for the inverse points ξ_ℓ(τ⁻¹) (`infinite_primes_no_small_witness_inv`, primes with
  τp ≡ 1 mod ℓ) and, with `two_inv_not_in_witness`, `two_inv_infinite_primes_no_small_witness`.

This is about the covering method (how large a witness must be), not a counterexample: by
`ES_prime_iff_witness` each of these primes may still have a witness of larger modulus.
-/

namespace Xi5

/-- ξ_ℓ(τ) lies in no witness class: no witness passes `witOK` on the class mod M of a number
that agrees with ξ_ℓ(τ) modulo M, for any M > 0. (The conclusion of `two_not_in_witness`.) -/
def NoWitnessAt (ℓ τ : ℕ) : Prop :=
  ∀ M n, 0 < M → AgreesL ℓ τ M n → ∀ w, witOK (n % M) M w = false

/-- Agreement with ξ_ℓ(τ) modulo M depends only on n mod M. -/
theorem AgreesL.of_modEq {ℓ τ M n m : ℕ} (h : AgreesL ℓ τ M n) (hnm : m ≡ n [MOD M]) :
    AgreesL ℓ τ M m :=
  ⟨(hnm.of_dvd (Nat.ordProj_dvd M ℓ)).trans h.1, (hnm.of_dvd (Nat.ordCompl_dvd M ℓ)).trans h.2⟩

/-- Every modulus L ≠ 0 has a number agreeing with ξ_ℓ(τ) modulo L (Chinese remainder theorem). -/
theorem exists_agreesL {ℓ τ L : ℕ} (hℓ : ℓ.Prime) (hL : L ≠ 0) : ∃ a, AgreesL ℓ τ L a := by
  have hco : Nat.Coprime (ℓ ^ L.factorization ℓ) (L / ℓ ^ L.factorization ℓ) :=
    Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hℓ hL)
  exact ⟨Nat.chineseRemainder hco τ 1, (Nat.chineseRemainder hco τ 1).2.1,
    (Nat.chineseRemainder hco τ 1).2.2⟩

/-- **Uncovered points give primes with large witnesses** (generic in the point). If ξ_ℓ(τ), with
ℓ ∤ τ, lies in no witness class, then for every X and every Q > 0 prime to ℓ, infinitely many
primes p ≡ τ (mod ℓ), p ≡ 1 (mod Q) have no witness at any modulus M ≤ X. -/
theorem infinite_primes_no_small_witness {ℓ τ Q : ℕ} (hℓ : ℓ.Prime) (hτ : ¬ ℓ ∣ τ) (hQ : 0 < Q)
    (hQℓ : ¬ ℓ ∣ Q) (H : NoWitnessAt ℓ τ) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ τ [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite := by
  set L := ℓ * Q * X.factorial with hL
  have hL0 : L ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero hℓ.ne_zero hQ.ne') (Nat.factorial_ne_zero X)
  obtain ⟨a, ha⟩ := exists_agreesL (τ := τ) hℓ hL0
  have hcop : a.Coprime L := ha.coprime hℓ hτ
  -- ℓ divides the ℓ-part of L, and Q divides the rest.
  have hℓv : ℓ ∣ ℓ ^ L.factorization ℓ :=
    dvd_pow_self ℓ (hℓ.factorization_pos_of_dvd hL0 ⟨Q * X.factorial, by rw [hL]; ring⟩).ne'
  have hQR : Q ∣ L / ℓ ^ L.factorization ℓ := by
    have hco : Nat.Coprime Q (ℓ ^ L.factorization ℓ) :=
      Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hQℓ).symm
    refine hco.dvd_of_dvd_mul_left ?_
    rw [Nat.ordProj_mul_ordCompl_eq_self]
    exact ⟨ℓ * X.factorial, by rw [hL]; ring⟩
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨N, hN⟩
  obtain ⟨p, hNp, hp, hpa⟩ := Nat.forall_exists_prime_gt_and_modEq N hL0 hcop
  have hpL : AgreesL ℓ τ L p := ha.of_modEq hpa
  refine absurd (hN ⟨hp, hpL.1.of_dvd hℓv, hpL.2.of_dvd hQR, ?_⟩) (not_le.mpr hNp)
  intro M w hM hMX
  exact H M p hM (hpL.of_dvd hL0 (Dvd.dvd.mul_left (Nat.dvd_factorial hM hMX) (ℓ * Q))) w

/-! ## The same, stated with the witness's own modulus -/

/-- A witness that passes at M also passes at its own modulus. -/
theorem witOK_at_modulus {n M : ℕ} {w : Wit} (h : witOK (n % M) M w = true) :
    0 < w.modulus ∧ witOK (n % w.modulus) w.modulus w = true := by
  obtain ⟨k, a, b, c⟩ := w
  simp only [witOK, Wit.modulus, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
  obtain ⟨⟨⟨⟨ha, hb⟩, hc⟩, hM⟩, h⟩ := h
  by_cases hk : k = 2
  · subst hk
    simp only [ite_true] at h hM ⊢
    have hdvd : 4 * a * b ∣ M := Nat.dvd_of_mod_eq_zero hM
    obtain ⟨hdiv, hm⟩ := by simpa using h
    rw [Nat.add_mod, Nat.mod_mod_of_dvd n hdvd, ← Nat.add_mod] at hm
    refine ⟨by positivity, ?_⟩
    simp [ha, hb, hc, hdiv, hm]
  · simp only [hk, ite_false] at h hM ⊢
    have hdvd : 4 * a * b * c ∣ M := Nat.dvd_of_mod_eq_zero hM
    obtain ⟨hk1, hm⟩ := by simpa using h
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod_of_dvd n hdvd, ← Nat.mul_mod,
      ← Nat.add_mod] at hm
    have hm' : (n % (4 * a * b * c) * (a + b) + c) % (4 * a * b * c) = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]; exact hm
    refine ⟨by positivity, ?_⟩
    simp [ha, hb, hc, hk1, hm']

/-- **The same, with the witness's modulus**: for those primes, every witness that passes
`witOK` at any modulus M has `w.modulus > X`. -/
theorem infinite_primes_no_small_witness_modulus {ℓ τ Q : ℕ} (hℓ : ℓ.Prime) (hτ : ¬ ℓ ∣ τ)
    (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (H : NoWitnessAt ℓ τ) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ τ [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, witOK (p % M) M w = true → X < w.modulus}.Infinite := by
  refine (infinite_primes_no_small_witness hℓ hτ hQ hQℓ H X).mono ?_
  rintro p ⟨hp, h1, h2, h3⟩
  refine ⟨hp, h1, h2, fun M w hw => ?_⟩
  obtain ⟨hpos, hw'⟩ := witOK_at_modulus hw
  by_contra hX
  rw [h3 _ w hpos (not_lt.mp hX)] at hw'
  exact Bool.false_ne_true hw'

/-! ## With brief 32: 2 at every prime ℓ ≥ 7 -/

/-- ξ_ℓ(2) lies in no witness class, for every prime ℓ ≥ 7 (brief 32, restated). -/
theorem noWitnessAt_two {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ) : NoWitnessAt ℓ 2 :=
  fun _ _ hM hn w => two_not_in_witness hℓ h7 hM hn w

/-- **For every prime ℓ ≥ 7, every X and every Q > 0 prime to ℓ, infinitely many primes
p ≡ 2 (mod ℓ), p ≡ 1 (mod Q) have no witness of modulus ≤ X.** -/
theorem two_infinite_primes_no_small_witness {ℓ Q : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ) (hQ : 0 < Q)
    (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ 2 [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  infinite_primes_no_small_witness hℓ
    (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega) hQ hQℓ (noWitnessAt_two hℓ h7) X

/-- The same with the witness's modulus: every witness that passes for p has modulus > X. -/
theorem two_infinite_primes_no_small_witness_modulus {ℓ Q : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ 2 [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, witOK (p % M) M w = true → X < w.modulus}.Infinite :=
  infinite_primes_no_small_witness_modulus hℓ
    (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega) hQ hQℓ (noWitnessAt_two hℓ h7) X

/-- **The case Q = 1: for every prime ℓ ≥ 7 and every X, infinitely many primes p ≡ 2 (mod ℓ)
have no witness of modulus ≤ X.** -/
theorem two_infinite_primes_no_small_witness' {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ 2 [MOD ℓ] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  (two_infinite_primes_no_small_witness hℓ h7 one_pos hℓ.not_dvd_one X).mono <| by
    rintro p ⟨hp, h1, -, h3⟩; exact ⟨hp, h1, h3⟩

/-! ## The inverse points ξ_ℓ(τ⁻¹) -/

/-- ξ_ℓ(τ⁻¹) lies in no witness class (the conclusion of `two_inv_not_in_witness`). -/
def NoWitnessAtInv (ℓ τ : ℕ) : Prop :=
  ∀ M n, 0 < M → AgreesInvL ℓ τ M n → ∀ w, witOK (n % M) M w = false

theorem AgreesInvL.of_modEq {ℓ τ M n m : ℕ} (h : AgreesInvL ℓ τ M n) (hnm : m ≡ n [MOD M]) :
    AgreesInvL ℓ τ M m :=
  ⟨((hnm.of_dvd (Nat.ordProj_dvd M ℓ)).mul_left τ).trans h.1,
    (hnm.of_dvd (Nat.ordCompl_dvd M ℓ)).trans h.2⟩

/-- **Uncovered inverse points give primes with large witnesses.** If ξ_ℓ(τ⁻¹), with ℓ ∤ τ, lies
in no witness class, then for every X and every Q > 0 prime to ℓ, infinitely many primes p with
τp ≡ 1 (mod ℓ), p ≡ 1 (mod Q) have no witness at any modulus M ≤ X. -/
theorem infinite_primes_no_small_witness_inv {ℓ τ Q : ℕ} (hℓ : ℓ.Prime) (hτ : ¬ ℓ ∣ τ)
    (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (H : NoWitnessAtInv ℓ τ) (X : ℕ) :
    {p : ℕ | p.Prime ∧ τ * p ≡ 1 [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite := by
  set L := ℓ * Q * X.factorial with hL
  have hL0 : L ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero hℓ.ne_zero hQ.ne') (Nat.factorial_ne_zero X)
  set v := L.factorization ℓ with hv
  have hv0 : 0 < v := hℓ.factorization_pos_of_dvd hL0 ⟨Q * X.factorial, by rw [hL]; ring⟩
  have hℓv : ℓ ∣ ℓ ^ v := dvd_pow_self ℓ hv0.ne'
  have hτv : Nat.Coprime τ (ℓ ^ v) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hτ).symm
  obtain ⟨s, -, hs⟩ := Nat.exists_mul_mod_eq_one_of_coprime hτv
    (Nat.one_lt_pow hv0.ne' hℓ.one_lt)
  have hco : Nat.Coprime (ℓ ^ v) (L / ℓ ^ v) :=
    Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hℓ hL0)
  set a := (Nat.chineseRemainder hco s 1 : ℕ) with ha_def
  have ha : AgreesInvL ℓ τ L a := by
    refine ⟨?_, (Nat.chineseRemainder hco s 1).2.2⟩
    refine (((Nat.chineseRemainder hco s 1).2.1).mul_left τ).trans ?_
    show τ * s % ℓ ^ v = 1 % ℓ ^ v
    rw [hs, Nat.one_mod_eq_one.mpr (Nat.one_lt_pow hv0.ne' hℓ.one_lt).ne']
  have hcop : a.Coprime L := ha.coprime
  have hQR : Q ∣ L / ℓ ^ v := by
    have hco' : Nat.Coprime Q (ℓ ^ v) :=
      Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hQℓ).symm
    refine hco'.dvd_of_dvd_mul_left ?_
    rw [hv, Nat.ordProj_mul_ordCompl_eq_self]
    exact ⟨ℓ * X.factorial, by rw [hL]; ring⟩
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨N, hN⟩
  obtain ⟨p, hNp, hp, hpa⟩ := Nat.forall_exists_prime_gt_and_modEq N hL0 hcop
  have hpL : AgreesInvL ℓ τ L p := ha.of_modEq hpa
  refine absurd (hN ⟨hp, hpL.1.of_dvd hℓv, hpL.2.of_dvd hQR, ?_⟩) (not_le.mpr hNp)
  intro M w hM hMX
  exact H M p hM (hpL.of_dvd hL0 (Dvd.dvd.mul_left (Nat.dvd_factorial hM hMX) (ℓ * Q))) w

/-- ξ_ℓ(2⁻¹) lies in no witness class, for every prime ℓ ≥ 7 (brief 32, restated). -/
theorem noWitnessAtInv_two {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ) : NoWitnessAtInv ℓ 2 :=
  fun _ _ hM hn w => two_inv_not_in_witness hℓ h7 hM hn w

/-- **For every prime ℓ ≥ 7, every X and every Q > 0 prime to ℓ, infinitely many primes p with
2p ≡ 1 (mod ℓ), p ≡ 1 (mod Q) have no witness of modulus ≤ X.** -/
theorem two_inv_infinite_primes_no_small_witness {ℓ Q : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ 2 * p ≡ 1 [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  infinite_primes_no_small_witness_inv hℓ
    (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega) hQ hQℓ (noWitnessAtInv_two hℓ h7) X

end Xi5

#print axioms Xi5.infinite_primes_no_small_witness
#print axioms Xi5.infinite_primes_no_small_witness_modulus
#print axioms Xi5.two_infinite_primes_no_small_witness
#print axioms Xi5.two_infinite_primes_no_small_witness_modulus
#print axioms Xi5.two_infinite_primes_no_small_witness'
#print axioms Xi5.infinite_primes_no_small_witness_inv
#print axioms Xi5.two_inv_infinite_primes_no_small_witness
