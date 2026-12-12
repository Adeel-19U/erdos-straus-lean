import Optimality.Parity
import Optimality.Bridge
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# Near-square classes: Lemma A and the parity rules for residue classes

`Optimality/Parity.lean` proves the parity rules of `notes/frontier-theory.md` §3 for an integer
`n` that is a near-square at `p`. This file states them for residue classes, which is what the
tree uses, and proves Lemma A (§2).

A *near-square class* `R mod M` at `p` (`NearSquareClass p M R`) is a non-residue at `p` and the
square of a unit modulo the prime-to-`p` part `ordCompl[p] M` of `M` (the same form as the
hypothesis `hsq` of the main theorems). By the Chinese remainder theorem this is the same as
being a unit square modulo `q^{v_q(M)}` for every prime `q ≠ p`.

* `NearSquareClass.nearSquare`: such a class is a near-square at `p` for every odd prime of `M`.
* **Lemma A** (`dvd_of_solvable`): if a class `r mod m` with `m | M` contains `R mod M` and is
  solvable by polynomials (erdos-tracka's `SolvableByPolynomials`), then `p | m`. This uses the
  square obstruction `no_poly_of_square`. `dvd_witness_modulus` is the case of a Type I/II
  witness of the main package (`witOK`): `p` divides the witness's own modulus.
* `II1_class`, `I4_class`, `II2_class`, `I1_class`, `I2_class`, `II3_class`, `I3_class`: the
  seven parity rules for a near-square class `R mod M` that lies in a family class whose
  modulus divides `M`.
* `witII_parity`: a Type II witness `(2, a, b, e)` passing `witOK R M` (the II1 family, as the
  tree uses it) has `v_p(ab)` odd. Here `(e, 4ab) = 1` is not assumed: it follows from the
  near-square hypothesis.
-/

open scoped NumberTheorySymbols
open ErdosTrackA

namespace ErdosStrausOptimality.Parity

/-- `R mod M` is a near-square class at `p`: a non-residue at `p`, and the square of a unit
modulo the prime-to-`p` part of `M`. -/
structure NearSquareClass (p M R : ℕ) : Prop where
  nonres : J(R | p) = -1
  sq : ∃ x, Nat.Coprime x (ordCompl[p] M) ∧ x * x % ordCompl[p] M = R % ordCompl[p] M

/-- A divisor of `M` prime to `p` divides the prime-to-`p` part of `M`. -/
theorem dvd_ordCompl {p m M : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hmM : m ∣ M) :
    m ∣ ordCompl[p] M := by
  have hc : Nat.Coprime m (ordProj[p] M) :=
    Nat.Coprime.pow_right _ ((hp.coprime_iff_not_dvd).mpr hpm).symm
  exact hc.dvd_of_dvd_mul_left (by rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hmM)

/-- A near-square class is a near-square at `p`, as seen by the primes of `M`. -/
theorem NearSquareClass.nearSquare {p M R : ℕ} (hp : p.Prime) (h : NearSquareClass p M R) :
    NearSquare p M (R : ℤ) := by
  refine ⟨h.nonres, fun q hq hqM _ hqp => ?_⟩
  obtain ⟨x, hx, hxR⟩ := h.sq
  have hqo : q ∣ ordCompl[p] M :=
    dvd_ordCompl hp (fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm) hqM
  have hmod : (R : ℤ) % q = ((x : ℤ) ^ 2) % q := by
    have h1 : R % q = x * x % q := (Nat.ModEq.of_dvd hqo hxR).symm
    have : ((R % q : ℕ) : ℤ) = ((x * x % q : ℕ) : ℤ) := by rw [h1]
    push_cast at this; rw [this, pow_two]
  rw [jacobiSym.mod_left' hmod,
    jacobiSym.sq_one' (int_gcd_of_coprime (Nat.Coprime.coprime_dvd_right hqo hx))]

/-- **Lemma A.** Let `R mod M` be the square of a unit modulo the prime-to-`p` part of `M`
(for instance a near-square class at `p`). If a class `r mod m` with `m | M` contains it and is
solvable by polynomials, then `p | m`. -/
theorem dvd_of_solvable {p m M r R : ℕ} (hp : p.Prime) (hm : 0 < m) (hmM : m ∣ M)
    (hR : ∃ x, Nat.Coprime x (ordCompl[p] M) ∧ x * x % ordCompl[p] M = R % ordCompl[p] M)
    (hRr : R % m = r % m) (hsol : SolvableByPolynomials m r) : p ∣ m := by
  by_contra hpm
  obtain ⟨x, hx, hxR⟩ := hR
  have hmo := dvd_ordCompl hp hpm hmM
  have hxm : Nat.Coprime x m := hx.coprime_dvd_right hmo
  have hxr : x * x % m = r % m := by rw [← hRr]; exact Nat.ModEq.of_dvd hmo hxR
  have hrm : Nat.Coprime r m := by
    have h1 : Nat.Coprime (x * x) m := Nat.coprime_mul_iff_left.mpr ⟨hxm, hxm⟩
    unfold Nat.Coprime; rw [← (show x * x ≡ r [MOD m] from hxr).gcd_eq]; exact h1
  exact no_poly_of_square hm hrm x hxr hsol

/-- A witness that passes `witOK R M` also passes at its own modulus. -/
theorem witOK_own {R M : ℕ} {w : Wit} (h : witOK R M w = true) :
    witOK (R % w.modulus) w.modulus w = true ∧ w.modulus ∣ M ∧ 0 < w.modulus := by
  obtain ⟨k, a, b, c⟩ := w
  simp only [witOK, Wit.modulus, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
  obtain ⟨⟨⟨⟨ha, hb⟩, hc⟩, hM⟩, h⟩ := h
  split at h <;> split at hM <;> rename_i hk _
  · simp only [hk, ite_true, Nat.mod_self, Bool.and_eq_true, beq_iff_eq] at h ⊢
    refine ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, trivial⟩, h.1, ?_⟩, Nat.dvd_of_mod_eq_zero hM, by positivity⟩
    rw [Nat.mod_add_mod]; exact h.2
  · contradiction
  · contradiction
  · simp only [hk, ite_false, Nat.mod_self, Bool.and_eq_true, beq_iff_eq] at h ⊢
    refine ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, trivial⟩, h.1, ?_⟩, Nat.dvd_of_mod_eq_zero hM, by positivity⟩
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]; exact h.2

/-- **Lemma A for the main package's witnesses.** If a Type I/II witness passes `witOK R M w`
and `R mod M` is a near-square class at `p`, then `p` divides the witness's own modulus
(`4ab` for Type II, `4abc` for Type I). -/
theorem dvd_witness_modulus {p M R : ℕ} {w : Wit} (hp : p.Prime) (h : witOK R M w = true)
    (hR : NearSquareClass p M R) : p ∣ w.modulus := by
  obtain ⟨hown, hdvd, hpos⟩ := witOK_own h
  exact dvd_of_solvable hp hpos hdvd hR.sq (Nat.mod_mod _ _).symm (solvable_of_witOK hown)

/-! ### The seven parity rules for classes -/

section classes

variable {p M R : ℕ}

/-- **II1** for classes. -/
theorem II1_class {a b e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hR : NearSquareClass p M R)
    (hR8 : R % 8 = 1) (hM : 4 * a * b ∣ M) (ha : 0 < a) (hb : 0 < b) (he : e ∣ a + b)
    (hcop : Nat.Coprime e (4 * a * b)) (hfam : (R : ℤ) ≡ -(e : ℤ) [ZMOD (4 * a * b : ℕ)]) :
    Odd ((a * b).factorization p) :=
  II1_parity hp2 ha hb he hcop hfam (by exact_mod_cast hR8)
    ((hR.nearSquare hp).mono ((Dvd.intro_left 4 (by ring)).trans hM))

/-- **I4** for classes. -/
theorem I4_class {a b e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hR : NearSquareClass p M R)
    (hR8 : R % 8 = 1) (hM : 4 * a * b ∣ M) (ha : 0 < a) (hb : 0 < b) (he : e ∣ a + b)
    (hcop : Nat.Coprime e (4 * a * b)) (hfam : (R : ℤ) * e ≡ -1 [ZMOD (4 * a * b : ℕ)]) :
    Odd ((a * b).factorization p) :=
  I4_parity hp2 ha hb he hcop hfam (by exact_mod_cast hR8)
    ((hR.nearSquare hp).mono ((Dvd.intro_left 4 (by ring)).trans hM))

/-- **II2** for classes (the family modulus is `f`). -/
theorem II2_class {a d f : ℕ} (hp : p.Prime) (hR : NearSquareClass p M R) (hM : f ∣ M)
    (hd : 0 < d) (hf : 4 * a * d ∣ f + 1) (hfam : (R : ℤ) ≡ -(4 * (a : ℤ) ^ 2 * d) [ZMOD f]) :
    Odd (f.factorization p) :=
  II2_parity hd hf hfam ((hR.nearSquare hp).mono hM)

/-- **I1** for classes (the family modulus is `4ad`). -/
theorem I1_class {a d f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hR : NearSquareClass p M R)
    (hR8 : R % 8 = 1) (hM : 4 * a * d ∣ M) (hd : 0 < d) (hf : f ∣ 4 * a ^ 2 * d + 1)
    (hfam : (R : ℤ) ≡ -(f : ℤ) [ZMOD (4 * a * d : ℕ)]) : Odd (d.factorization p) :=
  I1_parity hp2 hd hf hfam (by exact_mod_cast hR8)
    ((hR.nearSquare hp).mono ((Dvd.intro_left (4 * a) rfl).trans hM))

/-- **I2** for classes (the family modulus is `4acf`). -/
theorem I2_class {a c f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hR : NearSquareClass p M R)
    (hR8 : R % 8 = 1) (hM : 4 * a * c * f ∣ M) (ha : 0 < a) (hc : 0 < c)
    (hcop : Nat.Coprime f (4 * a * c)) (hfam : (R : ℤ) ≡ -(f : ℤ) [ZMOD (4 * a * c : ℕ)])
    (hfam' : a * (R : ℤ) ≡ -(c : ℤ) [ZMOD f]) : Odd ((a * c * f).factorization p) :=
  I2_parity hp2 ha hc hcop hfam hfam' (by exact_mod_cast hR8)
    ((hR.nearSquare hp).mono ((Dvd.intro_left 4 (by ring)).trans hM))

/-- **II3** for classes (the family modulus is `4ade`). -/
theorem II3_class {a d e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hR : NearSquareClass p M R)
    (hR8 : R % 8 = 1) (hM : 4 * a * d * e ∣ M) (hd : 0 < d) (hcop : Nat.Coprime (4 * a * d) e)
    (hfam : (R : ℤ) ≡ -(4 * (a : ℤ) ^ 2 * d) - e [ZMOD (4 * a * d * e : ℕ)]) :
    Odd ((d * e).factorization p) :=
  II3_parity hp2 hd hcop hfam (by exact_mod_cast hR8)
    ((hR.nearSquare hp).mono ((Dvd.intro_left (4 * a) (by ring)).trans hM))

/-- **I3** for classes (the family modulus is `4cdf`). -/
theorem I3_class {c d f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hR : NearSquareClass p M R)
    (hR8 : R % 8 = 1) (hM : 4 * c * d * f ∣ M) (hd : 0 < d) (hcop : Nat.Coprime f (4 * c * d))
    (hfam : (R : ℤ) ≡ -(f : ℤ) [ZMOD (4 * c * d : ℕ)])
    (hfam' : (R : ℤ) ^ 2 ≡ -(4 * (c : ℤ) ^ 2 * d) [ZMOD f]) :
    Odd (d.factorization p) ∧ ¬ p ∣ f :=
  I3_parity hp2 hd hcop hfam hfam' (by exact_mod_cast hR8)
    ((hR.nearSquare hp).mono ((Dvd.intro_left (4 * c) rfl).trans ((Dvd.intro f rfl).trans hM)))

end classes

/-! ### The tree's Type II witnesses -/

/-- A prime dividing `n` has `J(n | q) = 0`. -/
theorem jacobi_eq_zero_of_dvd {q : ℕ} {n : ℤ} (hq : q.Prime) (h : (q : ℤ) ∣ n) : J(n | q) = 0 := by
  refine jacobiSym.eq_zero_iff.mpr ⟨hq.ne_zero, fun h1 => hq.one_lt.ne' ?_⟩
  have : (q : ℤ) ∣ (Int.gcd n q : ℤ) := Int.dvd_coe_gcd h dvd_rfl
  rw [h1] at this
  exact Nat.dvd_one.mp (by exact_mod_cast this)

/-- **II1 for the tree's Type II witnesses.** If the witness `(2, a, b, e)` passes
`witOK R M` and `R mod M` is a near-square class at `p` with `R ≡ 1 (mod 8)`, then `v_p(ab)` is
odd. (`witOK` does not check `(e, 4ab) = 1`; it follows from the near-square hypothesis.) -/
theorem witII_parity {p M R a b e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : witOK R M (2, a, b, e) = true) (hR8 : R % 8 = 1) (hR : NearSquareClass p M R) :
    Odd ((a * b).factorization p) := by
  simp only [witOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Wit.modulus] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, he0⟩, hM⟩, h⟩ := h
  simp only [ite_true] at h hM
  obtain ⟨hab, hRe⟩ := by simpa using h
  have hMd : 4 * a * b ∣ M := Nat.dvd_of_mod_eq_zero hM
  have hRe' : 4 * a * b ∣ R + e := Nat.dvd_of_mod_eq_zero hRe
  have hS : NearSquare p (a * b) (R : ℤ) :=
    (hR.nearSquare hp).mono ((Dvd.intro_left 4 (by ring)).trans hMd)
  have he4 : e % 4 = 3 := by
    have : 4 ∣ R + e := (Dvd.intro (a * b) (by ring)).trans hRe'
    omega
  have hfam : (R : ℤ) ≡ -(e : ℤ) [ZMOD (4 * a * b : ℕ)] := by
    rw [Int.modEq_iff_dvd]
    have := natCast_dvd_of_dvd hRe'; push_cast at this ⊢
    simpa [neg_add, sub_eq_add_neg, add_comm] using dvd_neg.mpr this
  have hcop : Nat.Coprime e (4 * a * b) := by
    apply Nat.coprime_of_dvd
    intro k hk hke hk4
    have hkR : (k : ℤ) ∣ (R : ℤ) := by
      have h1 : (k : ℤ) ∣ ((R + e : ℕ) : ℤ) := natCast_dvd_of_dvd (hk4.trans hRe')
      have h2 : (k : ℤ) ∣ (e : ℤ) := natCast_dvd_of_dvd hke
      push_cast at h1
      simpa using dvd_sub h1 h2
    have hk2 : k ≠ 2 := by rintro rfl; omega
    have hkab : k ∣ a * b := by
      have hc4 : Nat.Coprime k 4 :=
        Nat.Coprime.pow_right 2 ((Nat.coprime_primes hk Nat.prime_two).mpr hk2)
      exact hc4.dvd_of_dvd_mul_left (by rw [← mul_assoc]; exact hk4)
    have h0 := jacobi_eq_zero_of_dvd hk hkR
    by_cases hkp : k = p
    · subst hkp; rw [hS.nonres] at h0; norm_num at h0
    · rw [hS.res k hk hkab hk2 hkp] at h0; norm_num at h0
  exact II1_parity hp2 ha hb (Nat.dvd_of_mod_eq_zero hab) hcop hfam (by exact_mod_cast hR8) hS


/-! ### The hypotheses are not vacuous

The I2 family class `(a, c, f) = (154, 1, 2015)`, residue 833281 mod 1,241,240, from
`notes/frontier-theory.md` §0, is a near-square class at 13 (with the unit `x = 1301`), and
`I2_class` applies to it: `v_13(154 · 1 · 2015) = 1`. -/

theorem ordCompl_13_1241240 : ordCompl[13] 1241240 = 95480 := by
  have h : (1241240 : ℕ).factorization 13 = 1 := by
    rw [show (1241240 : ℕ) = 13 * 95480 by norm_num, Nat.factorization_mul (by norm_num)
      (by norm_num), Finsupp.add_apply, (by norm_num : Nat.Prime 13).factorization,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  rw [h]; norm_num

example : NearSquareClass 13 1241240 833281 :=
  ⟨by norm_num, ⟨1301, by rw [ordCompl_13_1241240]; decide, by rw [ordCompl_13_1241240]⟩⟩

example : Odd ((154 * 1 * 2015).factorization 13) :=
  I2_class (M := 1241240) (R := 833281) (by norm_num) (by norm_num)
    ⟨by norm_num, ⟨1301, by rw [ordCompl_13_1241240]; decide, by rw [ordCompl_13_1241240]⟩⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)

end ErdosStrausOptimality.Parity

#print axioms ErdosStrausOptimality.Parity.II1_parity
#print axioms ErdosStrausOptimality.Parity.I4_parity
#print axioms ErdosStrausOptimality.Parity.II2_parity
#print axioms ErdosStrausOptimality.Parity.I1_parity
#print axioms ErdosStrausOptimality.Parity.I2_parity
#print axioms ErdosStrausOptimality.Parity.II3_parity
#print axioms ErdosStrausOptimality.Parity.I3_parity
#print axioms ErdosStrausOptimality.Parity.dvd_of_solvable
#print axioms ErdosStrausOptimality.Parity.dvd_witness_modulus
#print axioms ErdosStrausOptimality.Parity.witII_parity
#print axioms ErdosStrausOptimality.Parity.II1_class
#print axioms ErdosStrausOptimality.Parity.I4_class
#print axioms ErdosStrausOptimality.Parity.II2_class
#print axioms ErdosStrausOptimality.Parity.I1_class
#print axioms ErdosStrausOptimality.Parity.I2_class
#print axioms ErdosStrausOptimality.Parity.II3_class
#print axioms ErdosStrausOptimality.Parity.I3_class
