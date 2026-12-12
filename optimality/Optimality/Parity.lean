import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Parity rules for near-squares (`notes/frontier-theory.md` §3)

Let `p ≠ 2` and let `n` be an integer that is a *near-square at `p`*: `J(n | p) = -1`, and
`J(n | q) = 1` for every other odd prime `q` of the family's modulus (`NearSquare`). For each of
the seven Elsholtz–Tao families (Prop. 1.9, as tabled in §1 of the notes), if `n` lies in a
family class, a Jacobi-symbol computation fixes the parity of `v_p` of a product of the
parameters:

| family | class | conclusion | theorem |
|---|---|---|---|
| II1 | `n ≡ -e (mod 4ab)`, `e \| a + b`, `(e, 4ab) = 1` | `v_p(ab)` odd | `II1_parity` |
| I4 | `n e ≡ -1 (mod 4ab)`, `e \| a + b`, `(e, 4ab) = 1` | `v_p(ab)` odd | `I4_parity` |
| II2 | `n ≡ -4a²d (mod f)`, `4ad \| f + 1` | `v_p(f)` odd | `II2_parity` |
| I1 | `n ≡ -f (mod 4ad)`, `f \| 4a²d + 1` | `v_p(d)` odd | `I1_parity` |
| I2 | `n ≡ -f (mod 4ac)`, `a n ≡ -c (mod f)`, `(f, 4ac) = 1` | `v_p(acf)` odd | `I2_parity` |
| II3 | `n ≡ -4a²d - e (mod 4ade)`, `(4ad, e) = 1` | `v_p(de)` odd | `II3_parity` |
| I3 | `n ≡ -f (mod 4cd)`, `n² ≡ -4c²d (mod f)`, `(f, 4cd) = 1` | `v_p(d)` odd, `p ∤ f` | `I3_parity` |

All except II2 also assume `n ≡ 1 (mod 8)`. In each case the proof shows `J(n | Q) = -1` for an
odd part `Q` of the product, by quadratic reciprocity (Mathlib's `jacobiSym`), while
`J(n | Q) = (-1)^{v_p(Q)}` for a near-square (`jacobi_eq_neg_one_pow`).

Since the conclusion forces `p` to divide the product, each rule also contains Lemma A (§2) for
its family, without the polynomial obstruction. `Optimality/NearSquare.lean` restates the rules
for residue classes.
-/

open scoped NumberTheorySymbols

namespace ErdosStrausOptimality.Parity

/-- If `n` is a non-residue at the prime `p` and a residue at every other prime of `Q`, then
`J(n | Q) = (-1) ^ v_p(Q)`. -/
theorem jacobi_eq_neg_one_pow {p : ℕ} {n : ℤ} (hn : J(n | p) = -1) :
    ∀ Q : ℕ, Q ≠ 0 → (∀ q, q.Prime → q ∣ Q → q ≠ p → J(n | q) = 1) →
      J(n | Q) = (-1) ^ Q.factorization p := by
  intro Q
  induction Q using Nat.recOnMul with
  | zero => intro h; exact absurd rfl h
  | one => intro _ _; simp
  | prime q hq =>
    intro _ hsq
    by_cases hqp : q = p
    · subst hqp; simp [hq.factorization_self, hn]
    · rw [hsq q hq dvd_rfl hqp, hq.factorization, Finsupp.single_eq_of_ne (Ne.symm hqp)]
      simp
  | mul a b iha ihb =>
    intro hab hsq
    have ha : a ≠ 0 := left_ne_zero_of_mul hab
    have hb : b ≠ 0 := right_ne_zero_of_mul hab
    rw [jacobiSym.mul_right' n ha hb, Nat.factorization_mul ha hb, Finsupp.add_apply, pow_add,
      iha ha (fun q hq h => hsq q hq (h.mul_right b)), ihb hb (fun q hq h => hsq q hq (h.mul_left a))]


/-- `n` is a near-square at `p`, as seen by the primes of `S`: a non-residue at `p` and a
residue at every other odd prime dividing `S`. -/
structure NearSquare (p S : ℕ) (n : ℤ) : Prop where
  nonres : J(n | p) = -1
  res : ∀ q, q.Prime → q ∣ S → q ≠ 2 → q ≠ p → J(n | q) = 1

theorem NearSquare.mono {p S T : ℕ} {n : ℤ} (h : NearSquare p S n) (hTS : T ∣ S) :
    NearSquare p T n :=
  ⟨h.nonres, fun q hq hqT => h.res q hq (hqT.trans hTS)⟩

/-- The parity step: if `J(n | Q) = -1` for an odd divisor `Q` of `S`, then `v_p(Q)` is odd. -/
theorem NearSquare.odd {p S Q : ℕ} {n : ℤ} (h : NearSquare p S n) (hQ : Odd Q) (hQS : Q ∣ S)
    (hJ : J(n | Q) = -1) : Odd (Q.factorization p) := by
  have hQ0 : Q ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hQ)
  have := jacobi_eq_neg_one_pow h.nonres Q hQ0 (fun q hq hqQ hqp => h.res q hq (hqQ.trans hQS)
    (by rintro rfl; exact (Nat.not_even_iff_odd.mpr hQ) (even_iff_two_dvd.mpr hqQ)) hqp)
  rw [hJ] at this
  exact (neg_one_pow_eq_neg_one_iff_odd (by decide)).mp this.symm

/-- Odd part. -/
theorem odd_part {X : ℕ} (hX : X ≠ 0) : ∃ k Q, Odd Q ∧ X = 2 ^ k * Q := by
  obtain ⟨k, Q, hQ2, hQ⟩ := Nat.exists_eq_pow_mul_and_not_dvd hX 2 (by decide)
  exact ⟨k, Q, Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp hQ2), hQ⟩

theorem factorization_two_pow_mul {p k Q : ℕ} (hp2 : p ≠ 2) (hQ : Q ≠ 0) :
    (2 ^ k * Q).factorization p = Q.factorization p := by
  rw [Nat.factorization_mul (by positivity) hQ, Finsupp.add_apply, Nat.Prime.factorization_pow
    Nat.prime_two, Finsupp.single_eq_of_ne hp2, zero_add]

/-- `J(2^k Q | e) = J(Q | e)` when `e ≡ 7 (mod 8)` or `k = 0`. -/
theorem jacobi_two_pow_mul {e k Q : ℕ} (he : Odd e) (h8 : 0 < k → e % 8 = 7) :
    J(((2 ^ k * Q : ℕ) : ℤ) | e) = J(Q | e) := by
  push_cast
  rw [jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.at_two he]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have : ZMod.χ₈ e = 1 := by rw [ZMod.χ₈_nat_eq_if_mod_eight]; simp [h8 hk, Nat.odd_iff.mp he]
    rw [this]; simp

/-- Reciprocity in the form used throughout: `J(-e | Q) = J(Q | e)` for `e ≡ 3 (mod 4)`. -/
theorem jacobi_neg_recip {e Q : ℕ} (he : e % 4 = 3) (hQ : Odd Q) :
    J(-(e : ℤ) | Q) = J(Q | e) := by
  have heo : Odd e := Nat.odd_iff.mpr (by omega)
  rw [neg_eq_neg_one_mul, jacobiSym.mul_left, jacobiSym.at_neg_one hQ]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hQ) with hQ1 | hQ3
  · rw [ZMod.χ₄_nat_one_mod_four hQ1, one_mul, jacobiSym.quadratic_reciprocity_one_mod_four' heo hQ1]
  · rw [ZMod.χ₄_nat_three_mod_four hQ3, jacobiSym.quadratic_reciprocity_three_mod_four he hQ3]
    ring

/-- `J(x² y | f) = J(y | f)` when `x` is prime to `f`. -/
theorem jacobi_sq_mul {x y : ℤ} {f : ℕ} (hx : x.gcd f = 1) : J(x ^ 2 * y | f) = J(y | f) := by
  rw [jacobiSym.mul_left, jacobiSym.sq_one' hx, one_mul]

theorem int_gcd_of_coprime {x f : ℕ} (h : Nat.Coprime x f) : Int.gcd (x : ℤ) f = 1 := by
  simpa [Int.gcd_natCast_natCast] using h

/-- The common core of II1 and I4: with `e ≡ 3 (mod 4)`, `e ≡ 7 (mod 8)` if `ab` is even,
`e | a + b` and `(a, e) = 1`, the odd part `Q` of `ab` has `J(-e | Q) = -1`. -/
theorem ab_core {a b e k Q : ℕ} (he4 : e % 4 = 3) (he8 : 0 < k → e % 8 = 7) (hab : e ∣ a + b)
    (hae : Nat.Coprime a e) (hQ : Odd Q) (hkQ : a * b = 2 ^ k * Q) : J(-(e : ℤ) | Q) = -1 := by
  have heo : Odd e := Nat.odd_iff.mpr (by omega)
  rw [jacobi_neg_recip he4 hQ, ← jacobi_two_pow_mul heo he8, ← hkQ]
  -- a b ≡ -a² (mod e)
  have hmod : ((a * b : ℕ) : ℤ) % e = ((a : ℤ) ^ 2 * (-1)) % e := by
    have h1 : ((e : ℕ) : ℤ) ∣ ((a + b : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hab
    show Int.ModEq e _ _
    rw [Int.modEq_iff_dvd]
    have : (a : ℤ) ^ 2 * (-1) - ((a * b : ℕ) : ℤ) = -(a : ℤ) * ((a + b : ℕ) : ℤ) := by push_cast; ring
    rw [this]; exact h1.mul_left _
  rw [jacobiSym.mod_left' hmod, jacobi_sq_mul (int_gcd_of_coprime hae), jacobiSym.at_neg_one heo,
    ZMod.χ₄_nat_three_mod_four he4]


theorem natCast_dvd_of_dvd {Q M : ℕ} (h : Q ∣ M) : ((Q : ℕ) : ℤ) ∣ ((M : ℕ) : ℤ) :=
  Int.natCast_dvd_natCast.mpr h

/-- Reduce a congruence mod `M` to a divisor `Q` of `M`, in the form `jacobiSym.mod_left'` wants. -/
theorem emod_of_modEq {Q M : ℕ} {x y : ℤ} (h : Q ∣ M) (hxy : x ≡ y [ZMOD (M : ℤ)]) :
    x % (Q : ℤ) = y % (Q : ℤ) :=
  Int.ModEq.of_dvd (natCast_dvd_of_dvd h) hxy

/-- From `x ≡ y (mod M)` and `d ∣ M` (numerals), `d ∣ y - x`, for `omega`. -/
theorem dvd_sub_of_modEq {d M : ℕ} {x y : ℤ} (h : d ∣ M) (hxy : x ≡ y [ZMOD (M : ℤ)]) :
    (d : ℤ) ∣ y - x :=
  (natCast_dvd_of_dvd h).trans hxy.dvd

theorem two_dvd_of_pos {a b k Q : ℕ} (hkQ : a * b = 2 ^ k * Q) (hk : 0 < k) : 2 ∣ a * b :=
  hkQ ▸ (dvd_pow_self 2 hk.ne').mul_right Q

/-- **II1.** If `n ≡ -e (mod 4ab)` with `e | a + b` and `(e, 4ab) = 1`, and `n ≡ 1 (mod 8)` is a
near-square at `p` (seen by the primes of `ab`), then `v_p(ab)` is odd. -/
theorem II1_parity {p a b e : ℕ} {n : ℤ} (hp2 : p ≠ 2) (ha : 0 < a) (hb : 0 < b)
    (he : e ∣ a + b) (hcop : Nat.Coprime e (4 * a * b))
    (hn : n ≡ -(e : ℤ) [ZMOD (4 * a * b : ℕ)]) (hn8 : n % 8 = 1) (hS : NearSquare p (a * b) n) :
    Odd ((a * b).factorization p) := by
  obtain ⟨k, Q, hQ, hkQ⟩ := odd_part (Nat.mul_pos ha hb).ne'
  have hQ0 : Q ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hQ
  have h4 := dvd_sub_of_modEq (d := 4) ⟨a * b, by ring⟩ hn
  have he4 : e % 4 = 3 := by push_cast at h4; omega
  have he8 : 0 < k → e % 8 = 7 := by
    intro hk
    obtain ⟨c, hc⟩ := two_dvd_of_pos hkQ hk
    have h8 := dvd_sub_of_modEq (d := 8) ⟨c, by rw [mul_assoc, hc]; ring⟩ hn
    push_cast at h8; omega
  have hae : Nat.Coprime a e :=
    (Nat.Coprime.coprime_dvd_right ⟨4 * b, by ring⟩ hcop).symm
  have hQab : Q ∣ a * b := ⟨2 ^ k, by rw [hkQ, mul_comm]⟩
  have hJ : J(n | Q) = -1 := by
    rw [jacobiSym.mod_left' (emod_of_modEq (hQab.trans ⟨4, by ring⟩) hn)]
    exact ab_core he4 he8 he hae hQ hkQ
  rw [hkQ, factorization_two_pow_mul hp2 hQ0]
  exact hS.odd hQ hQab hJ

/-- **I4.** If `n e ≡ -1 (mod 4ab)` with `e | a + b` and `(e, 4ab) = 1`, and `n ≡ 1 (mod 8)` is a
near-square at `p` (seen by the primes of `ab`), then `v_p(ab)` is odd. -/
theorem I4_parity {p a b e : ℕ} {n : ℤ} (hp2 : p ≠ 2) (ha : 0 < a) (hb : 0 < b)
    (he : e ∣ a + b) (hcop : Nat.Coprime e (4 * a * b))
    (hn : n * e ≡ -1 [ZMOD (4 * a * b : ℕ)]) (hn8 : n % 8 = 1) (hS : NearSquare p (a * b) n) :
    Odd ((a * b).factorization p) := by
  obtain ⟨k, Q, hQ, hkQ⟩ := odd_part (Nat.mul_pos ha hb).ne'
  have hQ0 : Q ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hQ
  -- `e + 1 = (n e + 1) - 8 (n / 8) e`
  have key : (e : ℤ) + 1 = (n * e + 1) - 8 * (n / 8) * e := by
    have := Int.emod_add_mul_ediv n 8
    rw [hn8] at this
    linear_combination (e : ℤ) * this
  have h4 := dvd_sub_of_modEq (d := 4) ⟨a * b, by ring⟩ hn
  have he4 : e % 4 = 3 := by
    have : (4 : ℤ) ∣ (e : ℤ) + 1 := by
      rw [key]; exact dvd_sub (by simpa [sub_eq_add_neg] using (dvd_neg.mpr h4))
        ((dvd_mul_of_dvd_left (by norm_num : (4 : ℤ) ∣ 8) _).mul_right _)
    omega
  have he8 : 0 < k → e % 8 = 7 := by
    intro hk
    obtain ⟨c, hc⟩ := two_dvd_of_pos hkQ hk
    have h8 := dvd_sub_of_modEq (d := 8) ⟨c, by rw [mul_assoc, hc]; ring⟩ hn
    have : (8 : ℤ) ∣ (e : ℤ) + 1 := by
      rw [key]; exact dvd_sub (by simpa [sub_eq_add_neg] using (dvd_neg.mpr h8))
        ((dvd_mul_right 8 _).mul_right _)
    omega
  have hae : Nat.Coprime a e :=
    (Nat.Coprime.coprime_dvd_right ⟨4 * b, by ring⟩ hcop).symm
  have hQab : Q ∣ a * b := ⟨2 ^ k, by rw [hkQ, mul_comm]⟩
  have hQ4 : Q ∣ 4 * a * b := hQab.trans ⟨4, by ring⟩
  have heQ : J(e | Q) * J(e | Q) = 1 := by
    rw [← jacobiSym.mul_left, ← sq]
    exact jacobiSym.sq_one' (int_gcd_of_coprime (Nat.Coprime.coprime_dvd_right hQ4 hcop))
  have hJ : J(n | Q) = -1 := by
    calc J(n | Q) = J(n | Q) * (J(e | Q) * J(e | Q)) := by rw [heQ, mul_one]
      _ = J(n * e | Q) * J(e | Q) := by rw [jacobiSym.mul_left]; ring
      _ = J(-1 | Q) * J(e | Q) := by rw [jacobiSym.mod_left' (emod_of_modEq hQ4 hn)]
      _ = J(-(e : ℤ) | Q) := by rw [← jacobiSym.mul_left, neg_one_mul]
      _ = -1 := ab_core he4 he8 he hae hQ hkQ
  rw [hkQ, factorization_two_pow_mul hp2 hQ0]
  exact hS.odd hQ hQab hJ


/-- `n ≡ -f (mod M)` with `4 | M` and `n ≡ 1 (mod 8)` gives `f ≡ 3 (mod 4)`. -/
theorem mod_four_of {n : ℤ} {f M : ℕ} (hn8 : n % 8 = 1) (hn : n ≡ -(f : ℤ) [ZMOD (M : ℕ)])
    (h4 : 4 ∣ M) : f % 4 = 3 := by
  have := dvd_sub_of_modEq h4 hn; push_cast at this; omega

/-- `n ≡ -f (mod M)` with `8 | M` and `n ≡ 1 (mod 8)` gives `f ≡ 7 (mod 8)`. -/
theorem mod_eight_of {n : ℤ} {f M : ℕ} (hn8 : n % 8 = 1) (hn : n ≡ -(f : ℤ) [ZMOD (M : ℕ)])
    (h8 : 8 ∣ M) : f % 8 = 7 := by
  have := dvd_sub_of_modEq h8 hn; push_cast at this; omega

/-- The step shared by I1, I2, I3 and II3: if `X = 2^k Q` with `Q` odd, `f ≡ 3 (mod 4)`,
`f ≡ 7 (mod 8)` when `X` is even, and `n ≡ -f (mod Q)`, then `J(n | Q) = J(X | f)`. -/
theorem jacobi_oddpart {n : ℤ} {X f k Q : ℕ} (hX : X = 2 ^ k * Q) (hQ : Odd Q) (hf4 : f % 4 = 3)
    (hf8 : 0 < k → f % 8 = 7) (hn : n % (Q : ℤ) = -(f : ℤ) % (Q : ℤ)) : J(n | Q) = J(X | f) := by
  rw [jacobiSym.mod_left' hn, jacobi_neg_recip hf4 hQ, hX,
    jacobi_two_pow_mul (Nat.odd_iff.mpr (by omega)) hf8]

theorem eight_dvd {X k Q c : ℕ} (hX : X = 2 ^ k * Q) (hk : 0 < k) (hc : c = 4 * X) : 8 ∣ c := by
  obtain ⟨t, ht⟩ := two_dvd_of_pos (a := X) (b := 1) (by rw [mul_one]; exact hX) hk
  exact ⟨t, by rw [hc, mul_one] at *; rw [ht]; ring⟩

theorem sq_jacobi_one {x : ℤ} {f : ℕ} (h : x.gcd f = 1) : J(x | f) * J(x | f) = 1 := by
  rw [← jacobiSym.mul_left, ← sq]; exact jacobiSym.sq_one' h

/-- **II2.** If `n ≡ -4a²d (mod f)` with `4ad | f + 1`, and `n` is a near-square at `p` (seen by
the primes of `f`), then `v_p(f)` is odd. (No condition mod 8 is needed.) -/
theorem II2_parity {p a d f : ℕ} {n : ℤ} (hd : 0 < d) (hf : 4 * a * d ∣ f + 1)
    (hn : n ≡ -(4 * (a : ℤ) ^ 2 * d) [ZMOD f]) (hS : NearSquare p f n) :
    Odd (f.factorization p) := by
  obtain ⟨s, D, hD, hsD⟩ := odd_part hd.ne'
  have hf4 : f % 4 = 3 := by
    have : 4 ∣ f + 1 := (Dvd.intro (a * d) (by ring)).trans hf
    omega
  have hf8 : 0 < s → f % 8 = 7 := by
    intro hs
    have : 8 ∣ f + 1 := (eight_dvd (X := a * d) (k := s) (Q := a * D)
      (by rw [hsD]; ring) hs (by ring)).trans hf
    omega
  have hfo : Odd f := Nat.odd_iff.mpr (by omega)
  have hcop : Nat.Coprime (4 * a * d) f :=
    Nat.Coprime.coprime_dvd_left hf (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left f))
  have h2a : Int.gcd (2 * (a : ℤ)) f = 1 := by
    have : Nat.Coprime (2 * a) f := Nat.Coprime.coprime_dvd_left ⟨2 * d, by ring⟩ hcop
    have := int_gcd_of_coprime this; push_cast at this; exact this
  -- J(D | f) = J(-f | D) = J(1 | D) = 1
  have hDf : J(D | f) = 1 := by
    rw [← jacobi_neg_recip hf4 hD]
    have hDdvd : (D : ℤ) ∣ ((f + 1 : ℕ) : ℤ) :=
      natCast_dvd_of_dvd ((Dvd.intro_left (2 ^ s) hsD.symm).trans ((Dvd.intro_left (4 * a) rfl).trans hf))
    rw [jacobiSym.mod_left' (b := D) (a₂ := 1) ?_, jacobiSym.one_left]
    show Int.ModEq D _ _
    rw [Int.modEq_iff_dvd]; push_cast at hDdvd; simpa [add_comm] using hDdvd
  have hJ : J(n | f) = -1 := by
    rw [jacobiSym.mod_left' hn,
      show -(4 * (a : ℤ) ^ 2 * d) = (2 * (a : ℤ)) ^ 2 * (-1 * ((d : ℕ) : ℤ)) by ring,
      jacobi_sq_mul h2a, jacobiSym.mul_left, jacobiSym.at_neg_one hfo,
      ZMod.χ₄_nat_three_mod_four hf4, hsD, jacobi_two_pow_mul hfo hf8, hDf]
    norm_num
  exact hS.odd hfo dvd_rfl hJ

/-- **I1.** If `n ≡ -f (mod 4ad)` with `f | 4a²d + 1`, and `n ≡ 1 (mod 8)` is a near-square at
`p` (seen by the primes of `d`), then `v_p(d)` is odd. -/
theorem I1_parity {p a d f : ℕ} {n : ℤ} (hp2 : p ≠ 2) (hd : 0 < d) (hf : f ∣ 4 * a ^ 2 * d + 1)
    (hn : n ≡ -(f : ℤ) [ZMOD (4 * a * d : ℕ)]) (hn8 : n % 8 = 1) (hS : NearSquare p d n) :
    Odd (d.factorization p) := by
  obtain ⟨s, D, hD, hsD⟩ := odd_part hd.ne'
  have hD0 : D ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hD
  have hf4 : f % 4 = 3 := mod_four_of hn8 hn ⟨a * d, by ring⟩
  have hf8 : 0 < s → f % 8 = 7 := fun hs =>
    mod_eight_of hn8 hn (eight_dvd (X := a * d) (k := s) (Q := a * D) (by rw [hsD]; ring) hs (by ring))
  have hfo : Odd f := Nat.odd_iff.mpr (by omega)
  have hcop : Nat.Coprime f (4 * a ^ 2 * d) :=
    Nat.Coprime.coprime_dvd_left hf (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _))
  have h2a : Int.gcd (2 * (a : ℤ)) f = 1 := by
    have : Nat.Coprime (2 * a) f :=
      (Nat.Coprime.coprime_dvd_right ⟨2 * a * d, by ring⟩ hcop).symm
    have := int_gcd_of_coprime this; push_cast at this; exact this
  -- J(d | f) = J(4a²d | f) = J(-1 | f) = -1
  have hdf : J(d | f) = -1 := by
    have hm : ((4 * a ^ 2 * d : ℕ) : ℤ) % f = (-1 : ℤ) % f := by
      show Int.ModEq f _ _
      rw [Int.modEq_iff_dvd]
      have := natCast_dvd_of_dvd hf; push_cast at this ⊢
      simpa [sub_eq_add_neg, add_comm] using (dvd_neg.mpr this)
    have := jacobiSym.mod_left' hm
    rw [show ((4 * a ^ 2 * d : ℕ) : ℤ) = (2 * (a : ℤ)) ^ 2 * ((d : ℕ) : ℤ) by push_cast; ring,
      jacobi_sq_mul h2a, jacobiSym.at_neg_one hfo, ZMod.χ₄_nat_three_mod_four hf4] at this
    exact this
  have hJ : J(n | D) = -1 := by
    rw [jacobi_oddpart hsD hD hf4 hf8
      (emod_of_modEq ((Dvd.intro_left (2 ^ s) hsD.symm).trans ⟨4 * a, by ring⟩) hn), hdf]
  rw [hsD, factorization_two_pow_mul hp2 hD0]
  exact hS.odd hD (Dvd.intro_left (2 ^ s) hsD.symm) hJ


/-- **I2.** If `n ≡ -f (mod 4ac)` and `a n ≡ -c (mod f)` with `(f, 4ac) = 1`, and `n ≡ 1 (mod 8)`
is a near-square at `p` (seen by the primes of `acf`), then `v_p(a) + v_p(c) + v_p(f)`, that is
`v_p(acf)`, is odd. -/
theorem I2_parity {p a c f : ℕ} {n : ℤ} (hp2 : p ≠ 2) (ha : 0 < a) (hc : 0 < c)
    (hcop : Nat.Coprime f (4 * a * c)) (hn : n ≡ -(f : ℤ) [ZMOD (4 * a * c : ℕ)])
    (hn' : a * n ≡ -(c : ℤ) [ZMOD f]) (hn8 : n % 8 = 1) (hS : NearSquare p (a * c * f) n) :
    Odd ((a * c * f).factorization p) := by
  obtain ⟨k, Q, hQ, hkQ⟩ := odd_part (Nat.mul_pos ha hc).ne'
  have hf4 : f % 4 = 3 := mod_four_of hn8 hn ⟨a * c, by ring⟩
  have hf8 : 0 < k → f % 8 = 7 := fun hk =>
    mod_eight_of hn8 hn (eight_dvd hkQ hk (by ring))
  have hfo : Odd f := Nat.odd_iff.mpr (by omega)
  have hQo : Odd (Q * f) := hQ.mul hfo
  have hQf0 : Q * f ≠ 0 := by rintro h; rw [h] at hQo; exact Nat.not_odd_zero hQo
  have hQ0 : Q ≠ 0 := left_ne_zero_of_mul hQf0
  have hf0 : f ≠ 0 := right_ne_zero_of_mul hQf0
  have hQac : Q ∣ a * c := ⟨2 ^ k, by rw [hkQ, mul_comm]⟩
  have hacf : Int.gcd ((a * c : ℕ) : ℤ) f = 1 :=
    int_gcd_of_coprime (Nat.Coprime.coprime_dvd_right ⟨4, by ring⟩ hcop).symm
  have haf : Int.gcd (a : ℤ) f = 1 :=
    int_gcd_of_coprime (Nat.Coprime.coprime_dvd_right ⟨4 * c, by ring⟩ hcop).symm
  have h1 : J(n | Q) = J(((a * c : ℕ) : ℤ) | f) :=
    jacobi_oddpart hkQ hQ hf4 hf8 (emod_of_modEq (hQac.trans ⟨4, by ring⟩) hn)
  have h2 : J(n | f) = -J(((a * c : ℕ) : ℤ) | f) := by
    calc J(n | f) = J(n | f) * (J(a | f) * J(a | f)) := by rw [sq_jacobi_one haf, mul_one]
      _ = J(a * n | f) * J(a | f) := by rw [jacobiSym.mul_left]; ring
      _ = J(-(c : ℤ) | f) * J(a | f) := by rw [jacobiSym.mod_left' hn']
      _ = J(-1 | f) * J(((a * c : ℕ) : ℤ) | f) := by
        rw [← jacobiSym.mul_left, ← jacobiSym.mul_left]; push_cast; ring_nf
      _ = -J(((a * c : ℕ) : ℤ) | f) := by
        rw [jacobiSym.at_neg_one hfo, ZMod.χ₄_nat_three_mod_four hf4]; ring
  have hJ : J(n | Q * f) = -1 := by
    rw [jacobiSym.mul_right' n hQ0 hf0, h1, h2, mul_neg, sq_jacobi_one hacf]
  have hX : a * c * f = 2 ^ k * (Q * f) := by rw [hkQ]; ring
  rw [hX, factorization_two_pow_mul hp2 hQf0]
  exact hS.odd hQo ⟨2 ^ k, by rw [hX]; ring⟩ hJ

/-- **II3.** If `n ≡ -4a²d - e (mod 4ade)` with `(4ad, e) = 1`, and `n ≡ 1 (mod 8)` is a
near-square at `p` (seen by the primes of `de`), then `v_p(d) + v_p(e)`, that is `v_p(de)`,
is odd. -/
theorem II3_parity {p a d e : ℕ} {n : ℤ} (hp2 : p ≠ 2) (hd : 0 < d)
    (hcop : Nat.Coprime (4 * a * d) e)
    (hn : n ≡ -(4 * (a : ℤ) ^ 2 * d) - e [ZMOD (4 * a * d * e : ℕ)]) (hn8 : n % 8 = 1)
    (hS : NearSquare p (d * e) n) : Odd ((d * e).factorization p) := by
  obtain ⟨s, D, hD, hsD⟩ := odd_part hd.ne'
  have hM := dvd_sub_of_modEq (d := 4 * a * d * e) dvd_rfl hn
  -- the two halves of the congruence
  have hn1 : n ≡ -(e : ℤ) [ZMOD (4 * a * d : ℕ)] := by
    rw [Int.modEq_iff_dvd]
    have h1 : ((4 * a * d : ℕ) : ℤ) ∣ -(4 * (a : ℤ) ^ 2 * d) - e - n :=
      (natCast_dvd_of_dvd ⟨e, rfl⟩).trans hM
    have h2 : ((4 * a * d : ℕ) : ℤ) ∣ 4 * (a : ℤ) ^ 2 * d := ⟨a, by push_cast; ring⟩
    have := dvd_add h1 h2
    convert this using 1; ring
  have hn2 : n ≡ -(4 * (a : ℤ) ^ 2 * d) [ZMOD e] := by
    rw [Int.modEq_iff_dvd]
    have h1 : ((e : ℕ) : ℤ) ∣ -(4 * (a : ℤ) ^ 2 * d) - e - n :=
      (natCast_dvd_of_dvd ⟨4 * a * d, by ring⟩).trans hM
    have := dvd_add h1 (dvd_refl ((e : ℕ) : ℤ))
    convert this using 1; ring
  have he4 : e % 4 = 3 := mod_four_of hn8 hn1 ⟨a * d, by ring⟩
  have he8 : 0 < s → e % 8 = 7 := fun hs =>
    mod_eight_of hn8 hn1 (eight_dvd (X := a * d) (k := s) (Q := a * D) (by rw [hsD]; ring) hs (by ring))
  have heo : Odd e := Nat.odd_iff.mpr (by omega)
  have hDo : Odd (D * e) := hD.mul heo
  have hDe0 : D * e ≠ 0 := by rintro h; rw [h] at hDo; exact Nat.not_odd_zero hDo
  have hD0 : D ≠ 0 := left_ne_zero_of_mul hDe0
  have he0 : e ≠ 0 := right_ne_zero_of_mul hDe0
  have hde : Int.gcd (d : ℤ) e = 1 :=
    int_gcd_of_coprime (Nat.Coprime.coprime_dvd_left ⟨4 * a, by ring⟩ hcop)
  have h2a : Int.gcd (2 * (a : ℤ)) e = 1 := by
    have h : Nat.Coprime (2 * a) e := Nat.Coprime.coprime_dvd_left ⟨2 * d, by ring⟩ hcop
    have := int_gcd_of_coprime h; push_cast at this; exact this
  have h1 : J(n | D) = J(d | e) :=
    jacobi_oddpart hsD hD he4 he8
      (emod_of_modEq ((Dvd.intro_left (2 ^ s) hsD.symm).trans ⟨4 * a, by ring⟩) hn1)
  have h2 : J(n | e) = -J(d | e) := by
    rw [jacobiSym.mod_left' hn2,
      show -(4 * (a : ℤ) ^ 2 * d) = (2 * (a : ℤ)) ^ 2 * (-1 * (d : ℤ)) by ring,
      jacobi_sq_mul h2a, jacobiSym.mul_left, jacobiSym.at_neg_one heo,
      ZMod.χ₄_nat_three_mod_four he4]
    ring
  have hJ : J(n | D * e) = -1 := by
    rw [jacobiSym.mul_right' n hD0 he0, h1, h2, mul_neg, sq_jacobi_one hde]
  have hX : d * e = 2 ^ s * (D * e) := by rw [hsD]; ring
  rw [hX, factorization_two_pow_mul hp2 hDe0]
  exact hS.odd hDo ⟨2 ^ s, by rw [hX]; ring⟩ hJ

/-- **I3.** If `n ≡ -f (mod 4cd)` and `n² ≡ -4c²d (mod f)` with `(f, 4cd) = 1`, and `n ≡ 1 (mod 8)`
is a near-square at `p` (seen by the primes of `d`), then `v_p(d)` is odd and `p ∤ f`. -/
theorem I3_parity {p c d f : ℕ} {n : ℤ} (hp2 : p ≠ 2) (hd : 0 < d)
    (hcop : Nat.Coprime f (4 * c * d)) (hn : n ≡ -(f : ℤ) [ZMOD (4 * c * d : ℕ)])
    (hn' : n ^ 2 ≡ -(4 * (c : ℤ) ^ 2 * d) [ZMOD f]) (hn8 : n % 8 = 1)
    (hS : NearSquare p d n) : Odd (d.factorization p) ∧ ¬ p ∣ f := by
  obtain ⟨s, D, hD, hsD⟩ := odd_part hd.ne'
  have hD0 : D ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hD
  have hf4 : f % 4 = 3 := mod_four_of hn8 hn ⟨c * d, by ring⟩
  have hf8 : 0 < s → f % 8 = 7 := fun hs =>
    mod_eight_of hn8 hn (eight_dvd (X := c * d) (k := s) (Q := c * D) (by rw [hsD]; ring) hs (by ring))
  have hfo : Odd f := Nat.odd_iff.mpr (by omega)
  have hdf : Int.gcd (d : ℤ) f = 1 :=
    int_gcd_of_coprime (Nat.Coprime.coprime_dvd_right ⟨4 * c, by ring⟩ hcop).symm
  have h2c : Int.gcd (2 * (c : ℤ)) f = 1 := by
    have h : Nat.Coprime f (2 * c) := Nat.Coprime.coprime_dvd_right ⟨2 * d, by ring⟩ hcop
    have := int_gcd_of_coprime h.symm; push_cast at this; exact this
  -- J(n | f)² = J(n² | f) = -J(d | f), and J(d | f) = ±1, so J(d | f) = -1
  have hsq : J(n | f) ^ 2 = -J(d | f) := by
    rw [← jacobiSym.pow_left, jacobiSym.mod_left' hn',
      show -(4 * (c : ℤ) ^ 2 * d) = (2 * (c : ℤ)) ^ 2 * (-1 * (d : ℤ)) by ring,
      jacobi_sq_mul h2c, jacobiSym.mul_left, jacobiSym.at_neg_one hfo,
      ZMod.χ₄_nat_three_mod_four hf4]
    ring
  have hd0 : J(d | f) ≠ 0 := jacobiSym.ne_zero hdf
  have hdf1 : J(d | f) = -1 := by
    rcases jacobiSym.trichotomy n f with h | h | h <;> rw [h] at hsq
    · exact absurd (neg_eq_zero.mp (by simpa using hsq.symm)) hd0
    · linarith
    · linarith
  have hJ : J(n | D) = -1 := by
    rw [jacobi_oddpart hsD hD hf4 hf8
      (emod_of_modEq ((Dvd.intro_left (2 ^ s) hsD.symm).trans ⟨4 * c, by ring⟩) hn), hdf1]
  have hodd : Odd (d.factorization p) := by
    rw [hsD, factorization_two_pow_mul hp2 hD0]
    exact hS.odd hD (Dvd.intro_left (2 ^ s) hsD.symm) hJ
  refine ⟨hodd, fun hpf => ?_⟩
  have hpd : p ∣ d := Nat.dvd_of_factorization_pos (by rcases hodd with ⟨t, ht⟩; omega)
  have hp1 : p = 1 := Nat.eq_one_of_dvd_coprimes
    (Nat.Coprime.coprime_dvd_right ⟨4 * c, by ring⟩ hcop) hpf hpd
  have := hS.nonres
  rw [hp1, jacobiSym.one_right] at this
  norm_num at this

end ErdosStrausOptimality.Parity
