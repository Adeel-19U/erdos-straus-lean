import Erdos7.SZClosed

/-!
# Brief 118: the divisor side of the Simpson–Zeilberger closed form

* `Z_DF`: for `n > 0` and any finite set `F` of naturals, writing `D_F(n) = {d ∣ n : d > 1, no prime factor of d
  lies in F}`, `Z_{D_F(n)}(t) = GP(primes(n) ∖ F, s_n, t)` (Touchard form), where
  `s_n(q) = ∑_{1 ≤ e ≤ v_q(n)} q^{-e}`. (`F` plays the role of the brief's `r`: `D_r(n) = D_{primes(r)}(n)`.)
* `Z_divisorsGtOne`: **Simpson–Zeilberger's closed form**
  `Z_{D(n)}(t) = ∑_{Q ⊆ primes(n)} T_{|Q|}(-t) ∏_{q ∈ Q} s_n(q)`.
* `sum_divisors_stirling`: `∑_i C(k, i) S(i, j) = S(k + 1, j + 1)`; `cT_eq_touchard`: `cT t k = ∑_j S(k, j) (-t)^j`
  (the Touchard polynomial `T_k(-t)`), for all `k`; `cTZ_eq_compBell_all`: `cT(1, k) = ∑_j (-1)^j S(k, j)` for all `k`
  (Brief 108 had `k ≤ 12` only).

Proof of `Z_DF` (strong induction on `n`, plan of the Brief 108 report): `n = p^e m` with `p ∤ m`. If `p ∈ F`,
`D_F(n) = D_F(m)`. Otherwise the multiples of `p` in `D_F(n)` form a clique `U`; `Z_clique_expand` gives
`Z_{D_F(n)} = Z_{D_F(m)} - ∑_{u ∈ U} (t/u) Z_{D_{F ∪ primes(u)}(m)}`; the induction hypothesis, an exchange of
summation and the divisor sum `∑_{d ∣ n, primes(d) ∩ F = ∅} 1/d = ∏_{q ∈ primes(n) ∖ F} (1 + s_n(q))` (`sum_fF`)
turn this into `GP_insert`.
-/

namespace Erdos7

open Finset

noncomputable section

set_option linter.unusedSectionVars false

/-! ## Weights and the sets `D_F(n)` -/

/-- `s_n(q) = ∑_{1 ≤ e ≤ v_q(n)} q^{-e}`. -/
def sD (n q : ℕ) : ℝ := ∑ e ∈ range (n.factorization q), (1 : ℝ) / (q : ℝ) ^ (e + 1)

/-- `D_F(n)`: the divisors `d > 1` of `n` with no prime factor in `F`. -/
def DF (n : ℕ) (F : Finset ℕ) : Finset ℕ :=
  n.divisors.filter fun d => d ≠ 1 ∧ Disjoint d.primeFactors F

theorem mem_DF {n d : ℕ} {F : Finset ℕ} :
    d ∈ DF n F ↔ d ∣ n ∧ n ≠ 0 ∧ d ≠ 1 ∧ Disjoint d.primeFactors F := by
  simp [DF, Nat.mem_divisors, and_assoc]

theorem DF_empty (n : ℕ) : DF n ∅ = divisorsGtOne n := by
  ext d
  simp [DF, divisorsGtOne, and_comm]

theorem GP_congr {P : Finset ℕ} {s s' : ℕ → ℝ} (h : ∀ q ∈ P, s q = s' q) (t : ℝ) :
    GP P s t = GP P s' t := by
  unfold GP
  refine sum_congr rfl fun Q hQ => ?_
  rw [prod_congr rfl fun q hq => h q (mem_powerset.mp hQ hq)]

/-! ## Splitting off one prime -/

theorem decomp {n : ℕ} (hn : 1 < n) :
    ∃ p e m, p.Prime ∧ 0 < e ∧ 0 < m ∧ ¬ p ∣ m ∧ n = p ^ e * m ∧ m < n := by
  obtain ⟨p, hp, hpn⟩ : ∃ p, p.Prime ∧ p ∣ n :=
    ⟨n.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd n⟩
  obtain ⟨e, m, hpm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) p hp.ne_one
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at he; omega
    · exact h
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h; simp at he; exact absurd (he ▸ hpn) hpm
    · exact h
  have hpe : 1 < p ^ e := Nat.one_lt_pow he0.ne' hp.one_lt
  refine ⟨p, e, m, hp, he0, hm, hpm, he, ?_⟩
  rw [he]; nlinarith

theorem pf_decomp {p e m : ℕ} (hp : p.Prime) (he : 0 < e) (hm : 0 < m) :
    (p ^ e * m).primeFactors = insert p m.primeFactors := by
  rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hm.ne', Nat.primeFactors_prime_pow he.ne' hp,
    Finset.insert_eq]

theorem fact_decomp {p e m : ℕ} (hp : p.Prime) (hm : 0 < m) (q : ℕ) :
    (p ^ e * m).factorization q = (if q = p then e else 0) + m.factorization q := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm.ne', Finsupp.add_apply, hp.factorization_pow,
    Finsupp.single_apply]
  by_cases h : q = p
  · subst h; simp
  · simp [h, Ne.symm h]

theorem sD_decomp_ne {p e m : ℕ} (hp : p.Prime) (hm : 0 < m) {q : ℕ} (hq : q ≠ p) :
    sD (p ^ e * m) q = sD m q := by
  unfold sD; rw [fact_decomp hp hm]; simp [hq]

theorem sD_decomp_p {p e m : ℕ} (hp : p.Prime) (hm : 0 < m) (hpm : ¬ p ∣ m) :
    sD (p ^ e * m) p = ∑ i ∈ range e, (1 : ℝ) / (p : ℝ) ^ (i + 1) := by
  unfold sD; rw [fact_decomp hp hm, Nat.factorization_eq_zero_of_not_dvd hpm]; simp

/-! ## The divisor sum `∑_{d ∣ n, primes(d) ∩ F = ∅} 1/d` -/

theorem sum_divisors_mul_of_mul (f : ℕ → ℝ)
    (hf : ∀ x y, x ≠ 0 → y ≠ 0 → Nat.Coprime x y → f (x * y) = f x * f y) {a b : ℕ} (hab : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, f d = (∑ d ∈ a.divisors, f d) * ∑ d ∈ b.divisors, f d := by
  rw [Nat.divisors_mul, Finset.mul_def, sum_image (fun x hx y hy h => hab.mul_injOn_divisors hx hy h),
    sum_product, sum_mul_sum]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  exact hf x y (Nat.pos_of_mem_divisors hx).ne' (Nat.pos_of_mem_divisors hy).ne'
    (Nat.Coprime.coprime_dvd_left (Nat.mem_divisors.mp hx).1
      (Nat.Coprime.coprime_dvd_right (Nat.mem_divisors.mp hy).1 hab))

/-- `fF F d = 1/d` if `d` has no prime factor in `F`, else `0`. -/
def fF (F : Finset ℕ) (d : ℕ) : ℝ := if Disjoint d.primeFactors F then (1 : ℝ) / d else 0

theorem fF_mul (F : Finset ℕ) :
    ∀ x y, x ≠ 0 → y ≠ 0 → Nat.Coprime x y → fF F (x * y) = fF F x * fF F y := by
  intro x y hx hy _
  unfold fF
  simp only [Nat.primeFactors_mul hx hy, Finset.disjoint_union_left]
  by_cases h1 : Disjoint x.primeFactors F <;> by_cases h2 : Disjoint y.primeFactors F <;>
    simp [h1, h2, mul_comm]

theorem sum_fF_prime_pow {p e : ℕ} (hp : p.Prime) (F : Finset ℕ) :
    ∑ d ∈ (p ^ e).divisors, fF F d =
      if p ∈ F then 1 else 1 + ∑ i ∈ range e, (1 : ℝ) / (p : ℝ) ^ (i + 1) := by
  rw [Nat.sum_divisors_prime_pow hp, sum_range_succ']
  have h0 : fF F (p ^ 0) = 1 := by simp [fF]
  have hi : ∀ i ∈ range e, fF F (p ^ (i + 1)) = if p ∈ F then 0 else (1 : ℝ) / (p : ℝ) ^ (i + 1) := by
    intro i _
    unfold fF
    simp only [Nat.primeFactors_prime_pow (Nat.succ_ne_zero i) hp, Finset.disjoint_singleton_left]
    by_cases h : p ∈ F <;> simp [h]
  rw [sum_congr rfl hi, h0]
  by_cases h : p ∈ F <;> simp [h, add_comm]

/-- **The divisor sum:** `∑_{d ∣ n, primes(d) ∩ F = ∅} 1/d = ∏_{q ∈ primes(n) ∖ F} (1 + s_n(q))`. -/
theorem sum_fF (F : Finset ℕ) :
    ∀ n, 0 < n → ∑ d ∈ n.divisors, fF F d = ∏ q ∈ n.primeFactors \ F, (1 + sD n q) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · obtain ⟨p, e, m, hp, he, hm, hpm, rfl, hmn⟩ := decomp h1
    have hcop : Nat.Coprime (p ^ e) m := Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm)
    have hpm' : p ∉ m.primeFactors := fun h => hpm (Nat.dvd_of_mem_primeFactors h)
    rw [sum_divisors_mul_of_mul _ (fF_mul F) hcop, sum_fF_prime_pow hp, ih m hmn hm, pf_decomp hp he hm]
    have hcong : ∀ q ∈ m.primeFactors \ F, 1 + sD m q = 1 + sD (p ^ e * m) q := fun q hq => by
      rw [sD_decomp_ne hp hm (fun h => hpm' (h ▸ (mem_sdiff.mp hq).1))]
    by_cases hpF : p ∈ F
    · simp only [hpF, ↓reduceIte, one_mul]
      rw [Finset.insert_sdiff_of_mem _ hpF, prod_congr rfl hcong]
    · simp only [hpF, ↓reduceIte]
      rw [Finset.insert_sdiff_of_notMem _ hpF,
        prod_insert (fun h => hpm' (mem_sdiff.mp h).1), prod_congr rfl hcong, sD_decomp_p hp hm hpm]
  · have : n = 1 := by omega
    subst this
    simp [fF]

/-! ## The closed form on the divisor side -/

/-- `GP` of a filtered set, as a sum over the subsets of the whole set. -/
theorem GP_filter (P : Finset ℕ) (pr : ℕ → Prop) [DecidablePred pr] (s : ℕ → ℝ) (t : ℝ) :
    GP (P.filter pr) s t =
      ∑ Q ∈ P.powerset, if ∀ q ∈ Q, pr q then cT t Q.card * ∏ q ∈ Q, s q else 0 := by
  unfold GP
  rw [sum_powerset_ite_forall]

set_option linter.unusedSimpArgs false in
/-- **Simpson–Zeilberger, divisor side (generalised).** For `n > 0` and any `F`,
`Z_{D_F(n)}(t) = ∑_{Q ⊆ primes(n) ∖ F} T_{|Q|}(-t) ∏_{q ∈ Q} s_n(q)`. -/
theorem Z_DF (t : ℝ) : ∀ n, 0 < n → ∀ F : Finset ℕ, Z id (DF n F) t = GP (n.primeFactors \ F) (sD n) t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn F
  rcases Nat.lt_or_ge 1 n with h1 | h1
  swap
  · have : n = 1 := by omega
    subst this
    have hD : DF 1 F = ∅ := by
      ext d; simp only [mem_DF, Nat.dvd_one, Finset.notMem_empty, iff_false]; tauto
    rw [hD, Z_empty]
    simp [GP, cT_zero]
  obtain ⟨p, e, m, hp, he, hm, hpm, rfl, hmn⟩ := decomp h1
  have hpm' : p ∉ m.primeFactors := fun h => hpm (Nat.dvd_of_mem_primeFactors h)
  have hn0 : p ^ e * m ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hm.ne'
  have hcopd : ∀ d, ¬ p ∣ d → d ∣ p ^ e * m → d ∣ m := fun d hd hdn =>
    (Nat.Coprime.pow_right e ((Nat.Prime.coprime_iff_not_dvd hp).2 hd).symm).dvd_of_dvd_mul_left hdn
  have hsub : ∀ q ∈ m.primeFactors, sD (p ^ e * m) q = sD m q :=
    fun q hq => sD_decomp_ne hp hm (fun h => hpm' (h ▸ hq))
  rw [pf_decomp hp he hm]
  by_cases hpF : p ∈ F
  · have hD : DF (p ^ e * m) F = DF m F := by
      ext d
      simp only [mem_DF]
      constructor
      · rintro ⟨hd, -, hd1, hdF⟩
        have hd0 : d ≠ 0 := by rintro rfl; exact hn0 (zero_dvd_iff.mp hd)
        have hpd : ¬ p ∣ d := fun h =>
          Finset.disjoint_left.mp hdF (Nat.mem_primeFactors.2 ⟨hp, h, hd0⟩) hpF
        exact ⟨hcopd d hpd hd, hm.ne', hd1, hdF⟩
      · rintro ⟨hd, -, hd1, hdF⟩
        exact ⟨Dvd.dvd.mul_left hd _, hn0, hd1, hdF⟩
    rw [hD, ih m hmn hm F, Finset.insert_sdiff_of_mem _ hpF]
    exact GP_congr (fun q hq => (hsub q (mem_sdiff.mp hq).1).symm) t
  -- `p ∉ F`
  set n := p ^ e * m with hn_def
  set P := m.primeFactors \ F with hP
  have hPm : ∀ q ∈ P, q ∈ m.primeFactors := fun q hq => (mem_sdiff.mp hq).1
  have hpP : p ∉ P := fun h => hpm' (hPm p h)
  rw [Finset.insert_sdiff_of_notMem _ hpF, GP_insert _ _ hpP]
  set U := (DF n F).filter (fun d => p ∣ d) with hU
  have hUc : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ¬ Nat.Coprime (id i) (id j) := by
    intro i hi j hj _ hc
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (mem_filter.mp hi).2 (mem_filter.mp hj).2 hc
  rw [Z_clique_expand (m := id) t U hUc _ (filter_subset _ _)]
  have hdiff : DF n F \ U = DF m F := by
    ext d
    simp only [hU, mem_sdiff, mem_filter, mem_DF]
    constructor
    · rintro ⟨⟨hd, -, hd1, hdF⟩, hpd⟩
      exact ⟨hcopd d (fun h => hpd ⟨⟨hd, hn0, hd1, hdF⟩, h⟩) hd, hm.ne', hd1, hdF⟩
    · rintro ⟨hd, -, hd1, hdF⟩
      exact ⟨⟨Dvd.dvd.mul_left hd _, hn0, hd1, hdF⟩, fun ⟨_, h⟩ => hpm (h.trans hd)⟩
  have hU0 : ∀ u ∈ U, u ≠ 0 := by
    intro u hu h
    have := (mem_DF.mp (mem_filter.mp hu).1).1
    rw [h] at this; exact hn0 (zero_dvd_iff.mp this)
  have hcop : ∀ u ∈ U, copSet id u (DF m F) = DF m (F ∪ u.primeFactors) := by
    intro u hu
    ext d
    simp only [copSet, mem_filter, mem_DF, id, Finset.disjoint_union_right]
    constructor
    · rintro ⟨⟨hd, hm0, hd1, hdF⟩, hc⟩
      exact ⟨hd, hm0, hd1, hdF, hc.disjoint_primeFactors⟩
    · rintro ⟨hd, hm0, hd1, hdF, hdu⟩
      have hd0 : d ≠ 0 := by rintro rfl; exact hm0 (zero_dvd_iff.mp hd)
      exact ⟨⟨hd, hm0, hd1, hdF⟩, (Nat.disjoint_primeFactors hd0 (hU0 u hu)).mp hdu⟩
  have hfilt : ∀ u ∈ U, m.primeFactors \ (F ∪ u.primeFactors) = P.filter (fun q => q ∉ u.primeFactors) := by
    intro u _
    ext q; simp only [hP, mem_sdiff, mem_union, mem_filter, not_or]; tauto
  rw [hdiff, ih m hmn hm F,
    sum_congr rfl (fun u hu => by rw [hcop u hu, ih m hmn hm _, hfilt u hu, GP_filter])]
  -- the weights `s_n` and `s_m` agree on `P`
  rw [GP_congr (fun q hq => hsub q (hPm q hq)) t]
  have hbr : ∑ Q ∈ P.powerset, cT t Q.card * (∏ q ∈ Q, sD n q) * ∏ q ∈ P \ Q, (1 + sD n q) =
      ∑ Q ∈ P.powerset, cT t Q.card * (∏ q ∈ Q, sD m q) * ∏ q ∈ P \ Q, (1 + sD m q) := by
    refine sum_congr rfl fun Q hQ => ?_
    have hQP := mem_powerset.mp hQ
    rw [prod_congr rfl fun q hq => hsub q (hPm q (hQP hq)),
      prod_congr rfl fun q hq => congrArg (1 + ·) (hsub q (hPm q (mem_sdiff.mp hq).1))]
  rw [hbr]
  -- the key identity
  suffices key : ∀ Q ∈ P.powerset,
      ∑ u ∈ U, (if ∀ q ∈ Q, q ∉ u.primeFactors then (1 : ℝ) / u else 0) =
        sD n p * ∏ q ∈ P \ Q, (1 + sD m q) by
    have e1 : ∑ u ∈ U, t / (id u : ℕ) *
        ∑ Q ∈ P.powerset, (if ∀ q ∈ Q, q ∉ u.primeFactors then cT t Q.card * ∏ q ∈ Q, sD m q else 0) =
        ∑ Q ∈ P.powerset, cT t Q.card * (∏ q ∈ Q, sD m q) * (t *
          ∑ u ∈ U, (if ∀ q ∈ Q, q ∉ u.primeFactors then (1 : ℝ) / u else 0)) := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun Q _ => sum_congr rfl fun u _ => ?_
      split_ifs <;> simp [id]; ring
    rw [e1, sum_congr rfl fun Q hQ => by rw [key Q hQ]]
    rw [sub_right_inj, mul_sum]
    refine sum_congr rfl fun Q _ => ?_
    ring
  intro Q hQ
  have hQP := mem_powerset.mp hQ
  have hpQ : p ∉ Q := fun h => hpP (hQP h)
  -- rewrite the sum over `U` as a difference of two full divisor sums
  have hpt : ∀ d ∈ n.divisors,
      (if d ≠ 1 ∧ Disjoint d.primeFactors F then
        (if p ∣ d then (if ∀ q ∈ Q, q ∉ d.primeFactors then (1 : ℝ) / d else 0) else 0) else 0) =
      fF (F ∪ Q) d - fF (insert p (F ∪ Q)) d := by
    intro d hd
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    have hpd : p ∈ d.primeFactors ↔ p ∣ d := by
      rw [Nat.mem_primeFactors]; exact ⟨fun h => h.2.1, fun h => ⟨hp, h, hd0⟩⟩
    have e1 : Disjoint d.primeFactors (F ∪ Q) ↔ Disjoint d.primeFactors F ∧ ∀ q ∈ Q, q ∉ d.primeFactors := by
      exact Finset.disjoint_union_right.trans (Iff.and Iff.rfl Finset.disjoint_right)
    have e2 : Disjoint d.primeFactors (insert p (F ∪ Q)) ↔
        ¬ p ∣ d ∧ Disjoint d.primeFactors F ∧ ∀ q ∈ Q, q ∉ d.primeFactors := by
      rw [Finset.disjoint_insert_right, hpd, e1]
    unfold fF
    simp only [e1, e2]
    by_cases h1 : p ∣ d
    · have hd1 : d ≠ 1 := fun h => hp.one_lt.ne' (Nat.dvd_one.mp (h ▸ h1))
      by_cases h2 : Disjoint d.primeFactors F <;> by_cases h3 : (∀ q ∈ Q, q ∉ d.primeFactors) <;>
        simp [h1, h2, h3, hd1]
    · by_cases h2 : Disjoint d.primeFactors F <;> by_cases h3 : (∀ q ∈ Q, q ∉ d.primeFactors) <;>
        simp [h1, h2, h3]
  have hsumU : ∑ u ∈ U, (if ∀ q ∈ Q, q ∉ u.primeFactors then (1 : ℝ) / u else 0) =
      ∑ d ∈ n.divisors, (fF (F ∪ Q) d - fF (insert p (F ∪ Q)) d) := by
    rw [hU, DF, sum_filter, sum_filter]
    exact sum_congr rfl hpt
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  rw [hsumU, sum_sub_distrib, sum_fF _ n hnpos, sum_fF _ n hnpos, hn_def, pf_decomp hp he hm, ← hn_def]
  have s1 : insert p m.primeFactors \ (F ∪ Q) = insert p (P \ Q) := by
    ext q
    simp only [hP, mem_sdiff, mem_insert, mem_union, not_or]
    constructor
    · rintro ⟨h | h, h2, h3⟩
      · exact Or.inl h
      · exact Or.inr ⟨⟨h, h2⟩, h3⟩
    · rintro (rfl | ⟨⟨h, h2⟩, h3⟩)
      · exact ⟨Or.inl rfl, hpF, hpQ⟩
      · exact ⟨Or.inr h, h2, h3⟩
  have s2 : insert p m.primeFactors \ insert p (F ∪ Q) = P \ Q := by
    ext q
    simp only [hP, mem_sdiff, mem_insert, mem_union, not_or]
    constructor
    · rintro ⟨h | h, h1, h2, h3⟩
      · exact absurd h h1
      · exact ⟨⟨h, h2⟩, h3⟩
    · rintro ⟨⟨h, h2⟩, h3⟩
      exact ⟨Or.inr h, fun e => hpm' (e ▸ h), h2, h3⟩
  have hpPQ : p ∉ P \ Q := fun h => hpP (mem_sdiff.mp h).1
  rw [s1, s2, prod_insert hpPQ,
    prod_congr rfl fun q hq => congrArg (1 + ·) (hsub q (hPm q (mem_sdiff.mp hq).1))]
  ring

/-- **Simpson–Zeilberger's closed form** (Acta Arith. 59 (1991), Thm 3, Touchard form): for `n > 0`,
`Z_{D(n)}(t) = ∑_{Q ⊆ primes(n)} T_{|Q|}(-t) ∏_{q ∈ Q} s_n(q)`, `s_n(q) = ∑_{1 ≤ e ≤ v_q(n)} q^{-e}`. -/
theorem Z_divisorsGtOne (t : ℝ) {n : ℕ} (hn : 0 < n) :
    Z id (divisorsGtOne n) t = GP n.primeFactors (sD n) t := by
  rw [← DF_empty, Z_DF t n hn ∅, sdiff_empty]

/-! ## Touchard polynomials and Stirling numbers (Brief 118 (3)) -/

open Nat in
/-- `∑_{i ≤ k} C(k, i) S(i, j) = S(k + 1, j + 1)` (Stirling numbers of the second kind). -/
theorem sum_choose_stirling : ∀ k j : ℕ,
    ∑ i ∈ range (k + 1), k.choose i * stirlingSecond i j = stirlingSecond (k + 1) (j + 1) := by
  intro k
  induction k with
  | zero => intro j; simp [stirlingSecond_succ_succ, stirlingSecond_zero_succ]
  | succ k ih =>
    intro j
    have hP : ∀ f : ℕ → ℕ, ∑ i ∈ range (k + 2), (k + 1).choose i * f i =
        ∑ i ∈ range (k + 1), k.choose i * f i + ∑ i ∈ range (k + 1), k.choose i * f (i + 1) := by
      intro f
      rw [sum_range_succ' _ (k + 1)]
      simp only [Nat.choose_succ_succ, add_mul, sum_add_distrib, Nat.choose_zero_right]
      rw [sum_range_succ (fun i => k.choose (i + 1) * f (i + 1)) k, Nat.choose_succ_self, zero_mul, add_zero,
        sum_range_succ' (fun i => k.choose i * f i) k, Nat.choose_zero_right]
      ring
    rw [hP, ih j]
    rcases j with _ | j
    · rw [stirlingSecond_succ_succ (k + 1) 0]
      simp [stirlingSecond_succ_zero]
    · have h : ∀ i ∈ range (k + 1), k.choose i * stirlingSecond (i + 1) (j + 1) =
          (j + 1) * (k.choose i * stirlingSecond i (j + 1)) + k.choose i * stirlingSecond i j := by
        intro i _; rw [stirlingSecond_succ_succ]; ring
      rw [sum_congr rfl h, sum_add_distrib, ← mul_sum, ih (j + 1), ih j, stirlingSecond_succ_succ (k + 1) (j + 1)]
      ring

open Nat in
/-- **Touchard form of `cT`:** `cT t k = T_k(-t) = ∑_j S(k, j) (-t)^j`, for every `k`. -/
theorem cT_eq_touchard (t : ℝ) : ∀ k, cT t k = ∑ j ∈ range (k + 1), (stirlingSecond k j : ℝ) * (-t) ^ j := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  cases k with
  | zero => simp [cT_zero]
  | succ k =>
    rw [cT_succ]
    have h2 : ∀ i ∈ range (k + 1), (k.choose i : ℝ) * cT t i =
        ∑ j ∈ range (k + 1), ((k.choose i * stirlingSecond i j : ℕ) : ℝ) * (-t) ^ j := by
      intro i hi
      have hik : i < k + 1 := mem_range.mp hi
      rw [ih i hik, mul_sum, sum_subset (range_subset_range.mpr (by omega : i + 1 ≤ k + 1))]
      · exact sum_congr rfl fun j _ => by push_cast; ring
      · intro j _ hj
        rw [stirlingSecond_eq_zero_of_lt (by simp at hj; omega)]; simp
    rw [sum_congr rfl h2, sum_comm]
    simp_rw [← sum_mul, ← Nat.cast_sum, sum_choose_stirling]
    rw [sum_range_succ' _ (k + 1), mul_sum]
    simp only [stirlingSecond_succ_zero, CharP.cast_eq_zero, zero_mul, add_zero, pow_succ]
    exact sum_congr rfl fun j _ => by ring

/-- **`cT(1, k) = ∑_j (-1)^j S(k, j)` (complementary Bell numbers) for every `k`** (Brief 108 had `k ≤ 12`). -/
theorem cTZ_eq_compBell_all (k : ℕ) : cTZ k = compBell k := by
  have h := cT_one_eq_cTZ k
  rw [cT_eq_touchard] at h
  have h' : ((compBell k : ℤ) : ℝ) = ∑ j ∈ range (k + 1), (Nat.stirlingSecond k j : ℝ) * (-1) ^ j := by
    unfold compBell; push_cast; exact sum_congr rfl fun j _ => by ring
  exact_mod_cast h.symm.trans h'.symm

/-- At `t = 1` the closed form reads `Z_{D(n)}(1) = ∑_{Q ⊆ primes(n)} B̃(|Q|) ∏_{q ∈ Q} s_n(q)`. -/
theorem Z_divisorsGtOne_one {n : ℕ} (hn : 0 < n) :
    Z id (divisorsGtOne n) 1 = ∑ Q ∈ n.primeFactors.powerset, (compBell Q.card : ℝ) * ∏ q ∈ Q, sD n q := by
  rw [Z_divisorsGtOne 1 hn, GP]
  exact sum_congr rfl fun Q _ => by rw [cT_one_eq_cTZ, cTZ_eq_compBell_all]

end

end Erdos7
