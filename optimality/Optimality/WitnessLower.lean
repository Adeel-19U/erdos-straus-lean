import Optimality.Witness
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.PrimesCongruentOne

/-!
# Every witness is at least the least quadratic non-residue (Brief 19)

For an odd prime `p` and a witness `(k, a, b, c)` passing `witOK (p % M) M`:

* `witness_neg_ab_nonres`: `-(a b)` is a quadratic non-residue mod `p` (kind 1 or 2, any `M`,
  including `M = 0`). This is the Bright–Loughran / Yamamoto constraint of
  `PrimeConstraint.lean`, read off the witness itself instead of a solution.
* `witness_ab_nonres`: for `p ≡ 1 (mod 4)`, `a b` itself is a non-residue, so some prime
  `q ∣ a b` is a non-residue mod `p` (`witness_prime_nonres`), and therefore
  `leastNonRes p ≤ q ≤ a b ≤ M` (`leastNonRes_le_witness`).

Corollary (`infinite_primes_witness_factor_ge`, `no_uniform_witness_bound`): for every `N` there
are infinitely many primes `p ≡ 1 (mod 840)` (in Mordell's six classes) all of whose witnesses
have a non-residue prime factor of `a b` that is `≥ N`; so no bound `M ≤ C` on the witness
modulus holds for all primes. The primes are those `p ≡ 1 (mod 840 · N!)`: every prime `q < N`
is a square mod such `p` (quadratic reciprocity and `p ≡ 1 mod 8`). The infinitude of primes
`≡ 1 (mod k)` is `Nat.exists_prime_gt_modEq_one` (elementary, via cyclotomic polynomials; no
Dirichlet needed).

How `witOK` gives the parameters. Kind 2, `(2, a, b, e)`: `e ∣ a + b` and `4ab ∣ p + e`; `p ∤ a`
because `p ∣ a` would force `p ∣ e`, `e ≥ p` and then `4ab ≤ p + e ≤ 2(a + b)`. Kind 1,
`(1, a, b, c)`: `4abc ∣ p(a + b) + c`; `p ∤ c` because `c = p c'` would give
`4abc' ∣ a + b + c'`, impossible as `c'(4ab - 1) > a + b`; hence `c ∣ a + b`, and with
`e = (a + b)/c`, `4abd = pe + 1`. Both cases then go through `jacobi_params`
(`Reciprocity.lean`) exactly as `typeI_constraint` / `typeII_constraint` do.
-/

open ErdosTrackA
open scoped NumberTheorySymbols

namespace ErdosStrausOptimality

/-! ### The constraint from the parameters -/

/-- Type II parameters `4abd = p + e`, `ce = a + b`, `p ∤ a`: `J(-(ab) | p) = -1`. -/
theorem jacobi_typeII_params {p a b c d e : ℕ} (hpodd : Odd p) (ha : 0 < a) (hb : 0 < b)
    (h4 : 4 * a * b * d = p + e) (hce : c * e = a + b) (hpa : Nat.Coprime p a) :
    J(-((a * b : ℕ) : ℤ) | p) = -1 := by
  set A := a * b * d with hA
  have h4' : 4 * A = p + e := by rw [hA, ← h4]; ring
  have hp1 : p % 2 = 1 := Nat.odd_iff.mp hpodd
  have heodd : Odd e := Nat.odd_iff.mpr (by omega)
  have key := jacobi_params (m := 1) hpodd ha hb heodd (by omega) ?_ ?_ (ab_mod_e hce) ?_
    (Nat.coprime_one_left p)
  · simpa using key
  · rintro ⟨t, ht⟩
    apply chi8_eq_of_add
    have : A = 2 * (t * d) := by rw [hA, ht]; ring
    omega
  · intro Q hQ hQab
    have hQP : (Q : ℤ) ∣ (p : ℤ) + e := by
      have : (Q : ℕ) ∣ p + e := by
        rw [← h4', hA]; exact Dvd.dvd.mul_left (Dvd.dvd.mul_right hQab d) 4
      exact_mod_cast this
    rw [jacobiSym.mod_left' (a₂ := -1 * (e : ℤ)), jacobiSym.mul_left, jacobiSym.at_neg_one hQ]
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    obtain ⟨t, ht⟩ := hQP
    rw [show (p : ℤ) - -1 * e = Q * t by rw [← ht]; ring]
    exact Int.mul_emod_right _ _
  · rw [Nat.Coprime]
    apply Nat.dvd_one.mp
    have h1 : Nat.gcd a e ∣ p + e := by
      rw [← h4', hA]
      exact Nat.dvd_trans (Nat.gcd_dvd_left a e) ⟨4 * b * d, by ring⟩
    have h2 : Nat.gcd a e ∣ p := (Nat.dvd_add_left (Nat.gcd_dvd_right a e)).mp h1
    exact hpa ▸ Nat.dvd_gcd h2 (Nat.gcd_dvd_left a e)

/-- Type I parameters `4abd = pe + 1`, `ce = a + b`: `J(-(ab) | p) = -1`. -/
theorem jacobi_typeI_params {p a b c d e : ℕ} (hpodd : Odd p) (ha : 0 < a) (hb : 0 < b)
    (h4 : 4 * a * b * d = p * e + 1) (hce : c * e = a + b) :
    J(-((a * b : ℕ) : ℤ) | p) = -1 := by
  set P := p * e with hP
  set A := a * b * d with hA
  have h4' : 4 * A = P + 1 := by rw [hA, hP, ← h4]; ring
  have hPodd : P % 2 = 1 := by omega
  have heodd : Odd e := (Nat.odd_mul.mp (Nat.odd_iff.mpr hPodd)).2
  have key := jacobi_params (m := 1) hpodd ha hb heodd (mod4_of_mul (by omega)) ?_ ?_
    (ab_mod_e hce) ?_ (Nat.coprime_one_left p)
  · simpa using key
  · rintro ⟨t, ht⟩
    apply chi8_eq_of_mul
    have : A = 2 * (t * d) := by rw [hA, ht]; ring
    omega
  · intro Q hQ hQab
    have hQP : (Q : ℤ) ∣ (p : ℤ) * e + 1 := by
      have : (Q : ℕ) ∣ P + 1 := by
        rw [← h4', hA]; exact Dvd.dvd.mul_left (Dvd.dvd.mul_right hQab d) 4
      exact_mod_cast this
    have hcopQ : Nat.Coprime e Q := by
      apply Nat.Coprime.coprime_mul_left (k := p)
      rw [Nat.coprime_comm, Nat.Coprime]
      apply Nat.dvd_one.mp
      have h1 : Nat.gcd Q (p * e) ∣ p * e + 1 :=
        Nat.dvd_trans (Nat.gcd_dvd_left _ _) (by exact_mod_cast hQP)
      exact (Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp h1
    have hgz : Int.gcd (e : ℤ) Q = 1 := by simpa [Int.gcd_natCast_natCast] using hcopQ
    have hY : J(e | Q) ^ 2 = 1 := jacobiSym.sq_one hgz
    have hXY : J(p | Q) * J(e | Q) = ZMod.χ₄ Q := by
      rw [← jacobiSym.mul_left, ← jacobiSym.at_neg_one hQ]
      apply jacobiSym.mod_left'
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
      obtain ⟨t, ht⟩ := hQP
      rw [show (p : ℤ) * e - -1 = Q * t by rw [← ht]; ring]
      exact Int.mul_emod_right _ _
    linear_combination (-J(p | Q)) * hY + J(e | Q) * hXY
  · rw [Nat.Coprime]
    apply Nat.dvd_one.mp
    have h1 : Nat.gcd a e ∣ P + 1 := by
      rw [← h4', hA]
      exact Nat.dvd_trans (Nat.gcd_dvd_left a e) ⟨4 * b * d, by ring⟩
    have h2 : Nat.gcd a e ∣ P := Nat.dvd_trans (Nat.gcd_dvd_right a e) (Dvd.intro_left p rfl)
    exact (Nat.dvd_add_right h2).mp h1

/-! ### From a witness to the parameters -/

/-- What `witOK` says, as divisibilities (any `M`, also `M = 0`). -/
theorem witOK_cases {p M k a b c : ℕ} (h : witOK (p % M) M (k, a, b, c) = true) :
    0 < a ∧ 0 < b ∧ 0 < c ∧ a * b ∣ M ∧
      ((k = 2 ∧ c ∣ a + b ∧ 4 * a * b ∣ p + c) ∨ (k = 1 ∧ 4 * a * b * c ∣ p * (a + b) + c)) := by
  simp only [witOK, Wit.modulus, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hc⟩, hMm⟩, h⟩ := h
  split at h <;> split at hMm
  · rename_i hk _
    obtain ⟨hdiv, hm⟩ := by simpa using h
    have hd : 4 * a * b ∣ M := Nat.dvd_of_mod_eq_zero hMm
    refine ⟨ha, hb, hc, Nat.dvd_trans ⟨4, by ring⟩ hd, Or.inl ⟨hk, Nat.dvd_of_mod_eq_zero hdiv, ?_⟩⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, ← Nat.mod_mod_of_dvd p hd, ← Nat.add_mod]; exact hm
  · contradiction
  · contradiction
  · rename_i hk _
    obtain ⟨hk1, hm⟩ := by simpa using h
    have hd : 4 * a * b * c ∣ M := Nat.dvd_of_mod_eq_zero hMm
    refine ⟨ha, hb, hc, Nat.dvd_trans ⟨4 * c, by ring⟩ hd, Or.inr ⟨hk1, ?_⟩⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.mul_mod, ← Nat.mod_mod_of_dvd p hd, ← Nat.mul_mod, ← Nat.add_mod]
    exact hm

/-- **The witness constraint.** For an odd prime `p`, every witness `(k, a, b, c)` with
`witOK (p % M) M (k, a, b, c)` has `-(a b)` a quadratic non-residue mod `p`. -/
theorem witness_neg_ab_nonres {p M k a b c : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (h : witOK (p % M) M (k, a, b, c) = true) :
    legendreSym p (-((a * b : ℕ) : ℤ)) = -1 := by
  have hp : p.Prime := Fact.out
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hp2' : 2 ≤ p := hp.two_le
  rw [jacobiSym.legendreSym.to_jacobiSym]
  obtain ⟨ha, hb, hc, -, ⟨-, ⟨f, hf⟩, ⟨d, hd⟩⟩ | ⟨-, ⟨d, hd⟩⟩⟩ := witOK_cases h
  · -- kind 2: `(2, a, b, c)`, `a + b = c f`, `p + c = 4ab d`
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with rfl | h0
      · simp at hd; omega
      · exact h0
    have hf0 : 0 < f := by
      rcases Nat.eq_zero_or_pos f with rfl | h0
      · simp at hf; omega
      · exact h0
    have hpa : Nat.Coprime p a := by
      rw [hp.coprime_iff_not_dvd]
      rintro ⟨a', rfl⟩
      have hpc : p ∣ c := by
        have h1 : p ∣ p + c := ⟨4 * a' * b * d, by rw [hd]; ring⟩
        exact (Nat.dvd_add_right (dvd_refl p)).mp h1
      have hcp : p ≤ c := Nat.le_of_dvd hc hpc
      have ha' : 0 < a' := Nat.pos_of_mul_pos_left ha
      -- 4 p a' b ≤ p + c ≤ 2c ≤ 2 (p a' + b)
      have hcab : c ≤ p * a' + b := by rw [hf]; exact Nat.le_mul_of_pos_right _ hf0
      have h1 : 4 * (p * a') * b ≤ p + c := by rw [hd]; exact Nat.le_mul_of_pos_right _ hd0
      have hpa' : p ≤ p * a' := Nat.le_mul_of_pos_right _ ha'
      nlinarith
    exact jacobi_typeII_params (c := f) hpodd ha hb hd.symm (by rw [hf]; ring) hpa
  · -- kind 1: `(1, a, b, c)`, `p (a + b) + c = 4abc d`
    have hpc : ¬ p ∣ c := by
      rintro ⟨c', rfl⟩
      have hc' : 0 < c' := Nat.pos_of_mul_pos_left hc
      have hd' : a + b + c' = 4 * a * b * c' * d := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        linear_combination hd
      have hd0 : 0 < d := by
        rcases Nat.eq_zero_or_pos d with rfl | h0
        · simp at hd'; omega
        · exact h0
      have h1 : 4 * a * b * c' ≤ a + b + c' := by rw [hd']; exact Nat.le_mul_of_pos_right _ hd0
      have hab1 : a + b ≤ a * b + 1 := by nlinarith
      have hX : 1 ≤ a * b := Nat.mul_pos ha hb
      have h2 : 4 * a * b * c' = 4 * ((a * b) * c') := by ring
      nlinarith [Nat.mul_le_mul hX hc']
    have hcop : Nat.Coprime c p := (hp.coprime_iff_not_dvd.mpr hpc).symm
    have hcab : c ∣ a + b := by
      have : c ∣ p * (a + b) := by
        have h1 : c ∣ p * (a + b) + c := ⟨4 * a * b * d, by rw [hd]; ring⟩
        exact (Nat.dvd_add_left (dvd_refl c)).mp h1
      exact hcop.dvd_of_dvd_mul_left this
    obtain ⟨e, he⟩ := hcab
    have h4 : 4 * a * b * d = p * e + 1 := by
      apply Nat.eq_of_mul_eq_mul_left hc
      have : c * (4 * a * b * d) = c * (p * e) + c := by
        rw [show c * (p * e) = p * (c * e) by ring, ← he]; linear_combination -hd
      rw [this]; ring
    exact jacobi_typeI_params (c := c) hpodd ha hb h4 he.symm

/-- For `p ≡ 1 (mod 4)` the witness's `a b` itself is a non-residue. -/
theorem witness_ab_nonres {p M k a b c : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (h : witOK (p % M) M (k, a, b, c) = true) :
    legendreSym p ((a * b : ℕ) : ℤ) = -1 := by
  have hp2 : p ≠ 2 := by omega
  have h1 := witness_neg_ab_nonres hp2 h
  rw [neg_eq_neg_one_mul, legendreSym.mul, legendreSym.at_neg_one hp2,
    ZMod.χ₄_nat_one_mod_four hp4, one_mul] at h1
  exact h1

/-! ### Non-residue prime factors and the least non-residue -/

/-- A natural number that is a non-residue mod `p` has a prime factor that is one. -/
theorem exists_prime_nonres {p : ℕ} [Fact p.Prime] :
    ∀ n : ℕ, legendreSym p n = -1 → ∃ q, q.Prime ∧ q ∣ n ∧ legendreSym p q = -1 := by
  have hval : ∀ x : ℤ, legendreSym p x = 0 ∨ legendreSym p x = 1 ∨ legendreSym p x = -1 := by
    intro x
    by_cases hx : (x : ZMod p) = 0
    · exact Or.inl ((legendreSym.eq_zero_iff p x).mpr hx)
    · exact Or.inr (legendreSym.eq_one_or_neg_one p hx)
  intro n
  induction n using Nat.recOnMul with
  | zero => intro h; rw [Nat.cast_zero, legendreSym.at_zero] at h; norm_num at h
  | one => intro h; rw [Nat.cast_one, legendreSym.at_one] at h; norm_num at h
  | prime q hq => intro h; exact ⟨q, hq, dvd_refl q, h⟩
  | mul x y ihx ihy =>
    intro h
    rw [Nat.cast_mul, legendreSym.mul] at h
    rcases hval x with hx | hx | hx
    · rw [hx, zero_mul] at h; norm_num at h
    · rw [hx, one_mul] at h
      obtain ⟨q, hq, hqy, hq1⟩ := ihy h
      exact ⟨q, hq, Nat.dvd_trans hqy (Nat.dvd_mul_left y x), hq1⟩
    · obtain ⟨q, hq, hqx, hq1⟩ := ihx hx
      exact ⟨q, hq, Nat.dvd_trans hqx (Nat.dvd_mul_right x y), hq1⟩

/-- **Brief 19, item 1.** For a prime `p ≡ 1 (mod 4)`, every witness `(k, a, b, c)` passing
`witOK (p % M) M` (necessarily of kind 1 or 2) has a prime factor `q` of `a b` that is a quadratic
non-residue mod `p`. -/
theorem witness_prime_nonres {p M k a b c : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (h : witOK (p % M) M (k, a, b, c) = true) :
    ∃ q, q.Prime ∧ q ∣ a * b ∧ legendreSym p q = -1 :=
  exists_prime_nonres _ (witness_ab_nonres hp4 h)

/-- The least quadratic non-residue `n₂(p)` (`0` if there is none, which happens only for
`p = 2`). -/
noncomputable def leastNonRes (p : ℕ) [Fact p.Prime] : ℕ := by
  classical
  exact if h : ∃ n : ℕ, legendreSym p n = -1 then Nat.find h else 0

theorem leastNonRes_le {p q : ℕ} [Fact p.Prime] (hq : legendreSym p q = -1) :
    leastNonRes p ≤ q := by
  classical
  unfold leastNonRes
  split
  · exact Nat.find_min' _ hq
  · rename_i hn; exact absurd ⟨q, hq⟩ hn

/-- For odd `p`, `leastNonRes p` is a non-residue (and so `n₂(p)` in the usual sense). -/
theorem leastNonRes_spec {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p (leastNonRes p) = -1 := by
  classical
  have hex : ∃ n : ℕ, legendreSym p n = -1 := by
    obtain ⟨x, hx⟩ := quadraticChar_exists_neg_one (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hp2)
    refine ⟨x.val, ?_⟩
    rw [legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact hx
  unfold leastNonRes
  split
  · exact Nat.find_spec ‹_›
  · exact absurd hex ‹_›

/-- `leastNonRes p` is prime (for odd `p`). -/
theorem leastNonRes_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (leastNonRes p).Prime := by
  obtain ⟨q, hq, hqd, hq1⟩ := exists_prime_nonres _ (leastNonRes_spec hp2)
  have hpos : 0 < leastNonRes p := by
    rcases Nat.eq_zero_or_pos (leastNonRes p) with h0 | h0
    · have := leastNonRes_spec (p := p) hp2
      rw [h0, Nat.cast_zero, legendreSym.at_zero] at this; norm_num at this
    · exact h0
  have h1 : q ≤ leastNonRes p := Nat.le_of_dvd hpos hqd
  have h2 : leastNonRes p ≤ q := leastNonRes_le hq1
  rw [le_antisymm h2 h1]; exact hq

/-- **Witnesses are at least the least non-residue.** For a prime `p ≡ 1 (mod 4)` and a witness
`(k, a, b, c)` passing `witOK (p % M) M` with `0 < M`, some prime `q ∣ a b` is a non-residue and
`n₂(p) ≤ q ≤ a b ≤ M`. -/
theorem leastNonRes_le_witness {p M k a b c : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) (hM : 0 < M)
    (h : witOK (p % M) M (k, a, b, c) = true) :
    ∃ q, q.Prime ∧ q ∣ a * b ∧ legendreSym p q = -1 ∧
      leastNonRes p ≤ q ∧ q ≤ a * b ∧ a * b ≤ M := by
  obtain ⟨q, hq, hqd, hq1⟩ := witness_prime_nonres hp4 h
  obtain ⟨ha, hb, -, hab, -⟩ := witOK_cases h
  exact ⟨q, hq, hqd, hq1, leastNonRes_le hq1, Nat.le_of_dvd (Nat.mul_pos ha hb) hqd,
    Nat.le_of_dvd hM hab⟩

/-! ### Primes all of whose witnesses are large -/

/-- If `p ≡ 1 (mod 840 · N!)`, every prime `q < N` is a square mod `p`. -/
theorem small_primes_residue {p N q : ℕ} [Fact p.Prime] (hmod : p % (840 * N.factorial) = 1)
    (hq : q.Prime) (hqN : q < N) : legendreSym p q = 1 := by
  have hp : p.Prime := Fact.out
  have hmod' : ∀ m, m ∣ 840 * N.factorial → 1 < m → p % m = 1 := by
    intro m hm hm1
    rw [← Nat.mod_mod_of_dvd p hm, hmod, Nat.mod_eq_of_lt hm1]
  have hp8 : p % 8 = 1 := hmod' 8 (Nat.dvd_trans ⟨105, by norm_num⟩ (Nat.dvd_mul_right _ _))
    (by norm_num)
  have hp4 : p % 4 = 1 := by omega
  have hp2 : p ≠ 2 := by omega
  have hpq : p % q = 1 :=
    hmod' q (Nat.dvd_trans (Nat.dvd_factorial hq.pos hqN.le) (Nat.dvd_mul_left _ _)) hq.one_lt
  by_cases hq2 : q = 2
  · subst hq2
    rw [Nat.cast_ofNat, legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hp8]
    omega
  · have : Fact q.Prime := ⟨hq⟩
    rw [← legendreSym.quadratic_reciprocity_one_mod_four hp4 hq2, legendreSym.mod,
      ← Int.natCast_mod, hpq, Nat.cast_one, legendreSym.at_one]

/-- **Brief 19, item 2.** For every `N` there are infinitely many primes `p ≡ 1 (mod 840)` (so in
Mordell's six classes) such that every witness `(k, a, b, c)` passing `witOK (p % M) M` has a prime
factor `q ∣ a b` that is a quadratic non-residue mod `p` and is at least `N`. -/
theorem infinite_primes_witness_factor_ge (N : ℕ) :
    Set.Infinite {p : ℕ | p.Prime ∧ p % 840 = 1 ∧ ∀ (M : ℕ) (w : Wit),
      witOK (p % M) M w = true →
        ∃ q, q.Prime ∧ q ∣ w.2.1 * w.2.2.1 ∧ ¬ IsSquare (q : ZMod p) ∧ N ≤ q} := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨p, hp, hnp, hmodeq⟩ :=
    Nat.exists_prime_gt_modEq_one n (k := 840 * N.factorial) (by positivity)
  have : Fact p.Prime := ⟨hp⟩
  have hf := Nat.factorial_pos N
  have hmod : p % (840 * N.factorial) = 1 := by
    rw [hmodeq, Nat.mod_eq_of_lt (by omega)]
  have h840 : p % 840 = 1 := by
    rw [← Nat.mod_mod_of_dvd p (Nat.dvd_mul_right 840 N.factorial), hmod]
  refine ⟨p, ⟨hp, h840, ?_⟩, hnp⟩
  rintro M ⟨k, a, b, c⟩ h
  obtain ⟨q, hq, hqd, hq1⟩ := witness_prime_nonres (by omega) h
  refine ⟨q, hq, hqd, (legendreSym.eq_neg_one_iff' p).mp hq1, ?_⟩
  by_contra hlt
  push Not at hlt
  rw [small_primes_residue hmod hq hlt] at hq1
  norm_num at hq1

/-- **No uniform bound on the witness modulus.** For every `C` there are infinitely many primes in
Mordell's six classes mod 840 (all `≡ 1 mod 840`) every witness of which has modulus `M > C`. -/
theorem no_uniform_witness_bound (C : ℕ) :
    Set.Infinite {p : ℕ | p.Prime ∧ p % 840 ∈ EXC ∧ ∀ (M : ℕ) (w : Wit),
      0 < M → witOK (p % M) M w = true → C < M} := by
  apply Set.Infinite.mono _ (infinite_primes_witness_factor_ge (C + 1))
  rintro p ⟨hp, h840, hw⟩
  refine ⟨hp, by rw [h840]; decide, ?_⟩
  rintro M ⟨k, a, b, c⟩ hM h
  obtain ⟨q, hq, hqd, -, hCq⟩ := hw M (k, a, b, c) h
  obtain ⟨ha, hb, -, hab, -⟩ := witOK_cases h
  have h1 : q ≤ a * b := Nat.le_of_dvd (Nat.mul_pos ha hb) hqd
  have h2 : a * b ≤ M := Nat.le_of_dvd hM hab
  simp only at hqd
  omega

end ErdosStrausOptimality
