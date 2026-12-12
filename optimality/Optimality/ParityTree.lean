import Optimality.NearSquare

/-!
# The parity rules for every reason of the tree (Brief 12)

`Optimality/NearSquare.lean` proves the seven parity rules for near-square classes, each with
the hypotheses of the family as Elsholtz and Tao state it, and `witII_parity` for the tree's
Type II witnesses. This file connects the rules to *every* reason that the tree checker
`entryOK` (`ErdosStraus/Tree.lean`) accepts, with the hypotheses read off from what the
checker actually verifies.

Throughout, `R mod M` is a near-square class at an odd prime `p` (`NearSquareClass p M R`) and
`8 ∣ M` (every modulus of the tree is a multiple of 840). Then `R ≡ 1 (mod 8)` and
`gcd(R, M) = 1` (`NearSquareClass.mod_eight`, `NearSquareClass.coprime`), and these give every
coprimality condition the families need.

* `witI_parity`: a Type I witness `(1, a, b, c)` passing `witOK R M` is the I4 class
  `(a, b, e)` with `e = (a + b)/c` (`witI_I4`: `c ∣ a + b`, `R e ≡ −1 (mod 4ab)`,
  `(e, 4ab) = 1`), so `v_p(ab)` is odd.
* `famOfTag` kinds 5–10, through `famOfTag_I1` … `famOfTag_II3`, which extract the family
  hypotheses from a successful `famOfTag` and `famOK` is not even needed:

  | kind | family | parameters | odd valuation |
  |---|---|---|---|
  | 5 | I1 | a, d, f | `v_p(d)` |
  | 6 | I2 | a, c, f | `v_p(acf)` |
  | 7 | I3 | c, d, f | `v_p(d)` (and `p ∤ f`) |
  | 8 | I4 | a, b, e | `v_p(ab)` |
  | 9 | II2 | a, d, f | `v_p(f)` |
  | 10 | II3 | a, d, e | `v_p(de)` |

* kind 3 (a divisor `q ≥ 2` of `M` and of the class) never applies: `gcd(R, M) = 1`.
* **`entryOK_parity`** (the corollary): for every reason `w` of nonzero kind that `entryOK M exc R`
  accepts, the number `w.parityPart` has odd `p`-adic valuation, divides the reason's own
  modulus `w.ownModulus`, which divides `M`. In particular `p` divides the reason's own modulus
  (`entryOK_dvd_ownModulus`), which is Lemma A for the tree, now with a forced parity.
-/

open scoped NumberTheorySymbols

namespace ErdosStrausOptimality.Parity

/-! ### Consequences of the near-square hypothesis -/

theorem odd_sq_mod_eight {x : ℕ} (hx : x % 2 = 1) : x * x % 8 = 1 := by
  have h : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rw [Nat.mul_mod]
  rcases h with h | h | h | h <;> rw [h]

/-- A near-square class at an odd prime `p`, with `8 ∣ M`, is `1 mod 8`. -/
theorem NearSquareClass.mod_eight {p M R : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h8 : 8 ∣ M)
    (h : NearSquareClass p M R) : R % 8 = 1 := by
  obtain ⟨x, hx, hxR⟩ := h.sq
  have h8o : 8 ∣ ordCompl[p] M := dvd_ordCompl hp (fun hp8 => hp2 (by
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 by norm_num; exact hp8))
    exact this)) h8
  have hx2 : x % 2 = 1 := by
    have : Nat.Coprime x 2 := hx.coprime_dvd_right ((show (2 : ℕ) ∣ 8 by norm_num).trans h8o)
    rcases Nat.even_or_odd x with he | ho
    · exact absurd (Nat.Coprime.coprime_dvd_left (even_iff_two_dvd.mp he) this) (by decide)
    · exact Nat.odd_iff.mp ho
  have := Nat.ModEq.of_dvd h8o hxR
  unfold Nat.ModEq at this
  rw [← this]; exact odd_sq_mod_eight hx2

/-- A near-square class at an odd prime `p`, with `8 ∣ M`, is prime to `M`. -/
theorem NearSquareClass.coprime {p M R : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h8 : 8 ∣ M)
    (h : NearSquareClass p M R) : Nat.Coprime R M := by
  have hR8 := h.mod_eight hp hp2 h8
  have hS := h.nearSquare hp
  apply Nat.coprime_of_dvd
  intro q hq hqR hqM
  have hq2 : q ≠ 2 := by rintro rfl; omega
  have h0 := jacobi_eq_zero_of_dvd hq (Int.natCast_dvd_natCast.mpr hqR)
  by_cases hqp : q = p
  · subst hqp; rw [hS.nonres] at h0; norm_num at h0
  · rw [hS.res q hq hqM hq2 hqp] at h0; norm_num at h0

/-! ### Arithmetic helpers -/

/-- `m ∣ x + y` as the congruence `x ≡ -y (mod m)` in ℤ. -/
theorem modEq_neg_of_dvd {m x y : ℕ} (h : m ∣ x + y) : (x : ℤ) ≡ -(y : ℤ) [ZMOD (m : ℕ)] := by
  rw [Int.modEq_iff_dvd]
  have := Int.natCast_dvd_natCast.mpr h
  push_cast at this
  have h2 := dvd_neg.mpr this
  convert h2 using 1; ring

/-- If `X ∣ M`, `X ∣ r + f` and `gcd(r, M) = 1`, then `gcd(f, X) = 1`. -/
theorem coprime_of_dvd_add {X M r f : ℕ} (hrM : Nat.Coprime r M) (hXM : X ∣ M)
    (hX : X ∣ r + f) : Nat.Coprime f X := by
  apply Nat.coprime_of_dvd
  intro q _ hqf hqX
  have hqr : q ∣ r := (Nat.dvd_add_left hqf).mp (hqX.trans hX)
  exact Nat.Prime.one_lt ‹_› |>.ne' (Nat.eq_one_of_dvd_coprimes hrM hqr (hqX.trans hXM)) |>.elim

/-- If `X ∣ e·r + 1` then `gcd(e, X) = 1`. -/
theorem coprime_of_dvd_mul_add_one {X e r : ℕ} (h : X ∣ e * r + 1) : Nat.Coprime e X := by
  apply Nat.Coprime.coprime_dvd_right h
  rw [Nat.coprime_mul_left_add_right]; exact Nat.coprime_one_right e

/-- If `f ∣ r·T` and `f ∣ M·T` with `gcd(r, M) = 1`, then `f ∣ T`. -/
theorem dvd_of_dvd_both {f r M T : ℕ} (hrM : Nat.Coprime r M) (h1 : f ∣ r * T)
    (h2 : f ∣ M * T) : f ∣ T := by
  have := Nat.dvd_gcd h1 h2
  rwa [Nat.gcd_mul_right, hrM, one_mul] at this

/-! ### Type I witnesses -/

/-- **Type I witnesses are I4** (`notes/frontier-theory.md` §0). If `(1, a, b, c)` passes
`witOK R M` and `gcd(R, M) = 1`, then `c ∣ a + b`, and with `e = (a + b)/c`:
`4ab ∣ M`, `(e, 4ab) = 1` and `R e ≡ −1 (mod 4ab)`. -/
theorem witI_I4 {R M a b c : ℕ} (hRM : Nat.Coprime R M) (h : witOK R M (1, a, b, c) = true) :
    0 < a ∧ 0 < b ∧ 0 < c ∧ c ∣ a + b ∧ 4 * a * b ∣ M ∧
      Nat.Coprime ((a + b) / c) (4 * a * b) ∧
      (R : ℤ) * ((a + b) / c : ℕ) ≡ -1 [ZMOD (4 * a * b : ℕ)] := by
  simp only [witOK, Wit.modulus, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hc⟩, hM⟩, h⟩ := h
  simp only [show ¬ ((1 : ℕ) = 2) by decide, ite_false, Bool.and_eq_true, beq_iff_eq] at h hM
  obtain ⟨-, h⟩ := h
  have hMd : 4 * a * b * c ∣ M := Nat.dvd_of_mod_eq_zero hM
  have hd : 4 * a * b * c ∣ R * (a + b) + c := Nat.dvd_of_mod_eq_zero h
  -- c ∣ a + b, since c ∣ R (a + b) and (c, R) = 1
  have hcR : Nat.Coprime c R := (hRM.coprime_dvd_right (Dvd.intro_left _ rfl |>.trans hMd)).symm
  have hcab : c ∣ a + b := by
    have h1 : c ∣ R * (a + b) + c := (Dvd.intro_left _ rfl).trans hd
    exact hcR.dvd_of_dvd_mul_left ((Nat.dvd_add_left (dvd_refl c)).mp h1)
  obtain ⟨e, he⟩ := hcab
  have hce : (a + b) / c = e := by rw [he, Nat.mul_div_cancel_left _ hc]
  rw [hce]
  -- 4abc ∣ c (R e + 1), so 4ab ∣ R e + 1
  have hd' : 4 * a * b ∣ R * e + 1 := by
    have : 4 * a * b * c ∣ c * (R * e + 1) := by
      convert hd using 1; rw [he]; ring
    rw [mul_comm (4 * a * b) c] at this
    exact Nat.dvd_of_mul_dvd_mul_left hc this
  refine ⟨ha, hb, hc, ⟨e, he⟩, (Dvd.intro c rfl).trans hMd,
    coprime_of_dvd_mul_add_one (show 4 * a * b ∣ e * R + 1 by rw [mul_comm e R]; exact hd'), ?_⟩
  have := modEq_neg_of_dvd (x := R * e) (y := 1) hd'
  push_cast at this; exact this

/-- **I4 for the tree's Type I witnesses.** If `(1, a, b, c)` passes `witOK R M`, and `R mod M`
is a near-square class at an odd prime `p` with `8 ∣ M`, then `v_p(ab)` is odd. -/
theorem witI_parity {p M R a b c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h8 : 8 ∣ M)
    (h : witOK R M (1, a, b, c) = true) (hR : NearSquareClass p M R) :
    Odd ((a * b).factorization p) := by
  obtain ⟨ha, hb, -, hcab, hM, hcop, hfam⟩ := witI_I4 (hR.coprime hp hp2 h8) h
  exact I4_class hp hp2 hR (hR.mod_eight hp hp2 h8) hM ha hb (Nat.div_dvd_of_dvd hcab) hcop hfam

/-! ### The families of `famOfTag`: what a successful construction implies -/

section families

variable {M r : ℕ} {xyz : Poly × Poly × Poly}

/-- **Kind 5 is I1.** -/
theorem famOfTag_I1 {a d f : ℕ} (hrM : Nat.Coprime r M) (h : famOfTag M r (5, a, d, f) = some xyz) :
    0 < d ∧ 4 * a * d ∣ M ∧ f ∣ 4 * a ^ 2 * d + 1 ∧ (r : ℤ) ≡ -(f : ℤ) [ZMOD (4 * a * d : ℕ)] := by
  simp only [famOfTag] at h
  simp [Option.bind_eq_some_iff, Poly.divC, Poly.add, Poly.smul] at h
  obtain ⟨⟨⟨ha, hd⟩, h1, h2⟩, ⟨-, h3, h4⟩, -⟩ := h
  have h1 := Nat.dvd_of_mod_eq_zero h1
  have h2 := Nat.dvd_of_mod_eq_zero h2
  have h3 := Nat.dvd_of_mod_eq_zero h3
  have h4 := Nat.dvd_of_mod_eq_zero h4
  obtain ⟨X, hX⟩ := h1
  obtain ⟨Y, hY⟩ := h2
  have h0 : 0 < 4 * a * d := by positivity
  have hXd : (r + f) / (4 * a * d) = X := by rw [hX, Nat.mul_div_cancel_left _ h0]
  have hYd : M / (4 * a * d) = Y := by rw [hY, Nat.mul_div_cancel_left _ h0]
  rw [hXd] at h3
  rw [hYd] at h4
  -- f ∣ r (4a²d + 1) and f ∣ M (4a²d + 1)
  have e3 : f ∣ r * (4 * a ^ 2 * d + 1) := by
    have : f ∣ (a * r + X) * (4 * a * d) := h3.mul_right _
    have e : (a * r + X) * (4 * a * d) = r * (4 * a ^ 2 * d + 1) + f := by
      have : (a * r + X) * (4 * a * d) = 4 * a ^ 2 * d * r + 4 * a * d * X := by ring
      rw [this, ← hX]; ring
    rw [e] at this; exact (Nat.dvd_add_left (dvd_refl f)).mp this
  have e4 : f ∣ M * (4 * a ^ 2 * d + 1) := by
    have : f ∣ (a * M + Y) * (4 * a * d) := h4.mul_right _
    have e : (a * M + Y) * (4 * a * d) = M * (4 * a ^ 2 * d + 1) := by
      have : (a * M + Y) * (4 * a * d) = 4 * a ^ 2 * d * M + 4 * a * d * Y := by ring
      rw [this, ← hY]; ring
    rwa [e] at this
  exact ⟨hd, ⟨Y, hY⟩, dvd_of_dvd_both hrM e3 e4, modEq_neg_of_dvd ⟨X, hX⟩⟩

/-- **Kind 6 is I2.** -/
theorem famOfTag_I2 {a c f : ℕ} (hrM : Nat.Coprime r M) (h : famOfTag M r (6, a, c, f) = some xyz) :
    0 < a ∧ 0 < c ∧ 4 * a * c * f ∣ M ∧ Nat.Coprime f (4 * a * c) ∧
      (r : ℤ) ≡ -(f : ℤ) [ZMOD (4 * a * c : ℕ)] ∧ (a : ℤ) * r ≡ -(c : ℤ) [ZMOD f] := by
  simp only [famOfTag] at h
  simp [Option.bind_eq_some_iff, Poly.divC, Poly.add, Poly.smul] at h
  obtain ⟨⟨⟨ha, hc⟩, h1, h2⟩, ⟨-, h3, h4⟩, -⟩ := h
  have h1 := Nat.dvd_of_mod_eq_zero h1
  have h2 := Nat.dvd_of_mod_eq_zero h2
  have h3 := Nat.dvd_of_mod_eq_zero h3
  have h4 := Nat.dvd_of_mod_eq_zero h4
  have hcop : Nat.Coprime f (4 * a * c) := coprime_of_dvd_add hrM h2 h1
  have hfa : Nat.Coprime f a := hcop.coprime_dvd_right ⟨4 * c, by ring⟩
  have hfM : f ∣ M := hfa.dvd_of_dvd_mul_left h4
  refine ⟨ha, hc, hcop.symm.mul_dvd_of_dvd_of_dvd h2 hfM, hcop, modEq_neg_of_dvd h1, ?_⟩
  have := modEq_neg_of_dvd (x := a * r) (y := c) h3
  push_cast at this; exact this

/-- **Kind 7 is I3.** -/
theorem famOfTag_I3 {c d f : ℕ} (hrM : Nat.Coprime r M) (h : famOfTag M r (7, c, d, f) = some xyz) :
    0 < d ∧ 4 * c * d * f ∣ M ∧ Nat.Coprime f (4 * c * d) ∧
      (r : ℤ) ≡ -(f : ℤ) [ZMOD (4 * c * d : ℕ)] ∧
      (r : ℤ) ^ 2 ≡ -(4 * (c : ℤ) ^ 2 * d) [ZMOD f] := by
  simp only [famOfTag] at h
  simp [Option.bind_eq_some_iff, Poly.divC, Poly.add, Poly.smul, Poly.mul] at h
  obtain ⟨⟨⟨-, hd⟩, h1, h2⟩, ⟨-, h3, h4, -⟩, -⟩ := h
  have h1 := Nat.dvd_of_mod_eq_zero h1
  have h2 := Nat.dvd_of_mod_eq_zero h2
  have h3 := Nat.dvd_of_mod_eq_zero h3
  have h4 := Nat.dvd_of_mod_eq_zero h4
  have hcop : Nat.Coprime f (4 * c * d) := coprime_of_dvd_add hrM h2 h1
  -- (f, r) = 1: a common divisor divides 4c²d, which is prime to f
  have hc2 : Nat.Coprime f (4 * c * c * d) :=
    (Nat.Coprime.mul_right hcop hcop).coprime_dvd_right ⟨4 * d, by ring⟩
  have hfr : Nat.Coprime f r := by
    apply Nat.coprime_of_dvd
    intro q hq hqf hqr
    have : q ∣ 4 * c * c * d :=
      (Nat.dvd_add_right ((hqr.mul_right r))).mp (hqf.trans h3)
    exact hq.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hc2 hqf this)
  have hf2 : Nat.Coprime f 2 := hcop.coprime_dvd_right ⟨2 * c * d, by ring⟩
  have hfM : f ∣ M := by
    have : f ∣ (2 * r) * M := by convert h4 using 1; ring
    exact (Nat.Coprime.mul_right hf2 hfr).dvd_of_dvd_mul_left this
  refine ⟨hd, hcop.symm.mul_dvd_of_dvd_of_dvd h2 hfM, hcop, modEq_neg_of_dvd h1, ?_⟩
  have := modEq_neg_of_dvd (x := r * r) (y := 4 * c * c * d) h3
  push_cast at this
  convert this using 2 <;> ring

/-- **Kind 8 is I4.** -/
theorem famOfTag_I4 {a b e : ℕ} (h : famOfTag M r (8, a, b, e) = some xyz) :
    0 < a ∧ 0 < b ∧ e ∣ a + b ∧ 4 * a * b ∣ M ∧ Nat.Coprime e (4 * a * b) ∧
      (r : ℤ) * e ≡ -1 [ZMOD (4 * a * b : ℕ)] := by
  simp only [famOfTag] at h
  simp [Option.bind_eq_some_iff, Poly.divC, Poly.add, Poly.smul] at h
  obtain ⟨⟨-, h0⟩, ⟨⟨ha, hb⟩, h1, h2⟩, -⟩ := h
  have h0 := Nat.dvd_of_mod_eq_zero h0
  have h1 := Nat.dvd_of_mod_eq_zero h1
  have h2 := Nat.dvd_of_mod_eq_zero h2
  have hcop : Nat.Coprime e (4 * a * b) := coprime_of_dvd_mul_add_one h1
  refine ⟨ha, hb, h0, hcop.symm.dvd_of_dvd_mul_left h2, hcop, ?_⟩
  have := modEq_neg_of_dvd (m := 4 * a * b) (x := r * e) (y := 1) (by rw [mul_comm r e]; exact h1)
  push_cast at this; exact this

/-- **Kind 9 is II2.** -/
theorem famOfTag_II2 {a d f : ℕ} (h : famOfTag M r (9, a, d, f) = some xyz) :
    0 < d ∧ f ∣ M ∧ 4 * a * d ∣ f + 1 ∧ (r : ℤ) ≡ -(4 * (a : ℤ) ^ 2 * d) [ZMOD f] := by
  simp only [famOfTag] at h
  simp [Option.bind_eq_some_iff, Poly.divC, Poly.add, Poly.smul, Poly.mul] at h
  obtain ⟨⟨⟨ha, hd⟩, h1⟩, ⟨-, h3, h4⟩, -⟩ := h
  have h1 := Nat.dvd_of_mod_eq_zero h1
  have h3 := Nat.dvd_of_mod_eq_zero h3
  have h4 := Nat.dvd_of_mod_eq_zero h4
  obtain ⟨C, hC⟩ := h1
  have h0 : 0 < 4 * a * d := by positivity
  rw [hC, Nat.mul_div_cancel_left _ h0] at h3 h4
  have hfC : Nat.Coprime f C := by
    apply Nat.coprime_of_dvd
    intro q hq hqf hqC
    have : q ∣ f + 1 := hC ▸ hqC.mul_left _
    exact hq.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right hqf).mp this))
  refine ⟨hd, hfC.dvd_of_dvd_mul_right h4, ⟨C, hC⟩, ?_⟩
  have : f ∣ r + 4 * a * a * d := by
    have h5 : f ∣ (r * C + a) * (4 * a * d) := h3.mul_right _
    have e : (r * C + a) * (4 * a * d) = r * (4 * a * d * C) + 4 * a * a * d := by ring
    rw [e, ← hC, show r * (f + 1) + 4 * a * a * d = r * f + (r + 4 * a * a * d) by ring] at h5
    exact (Nat.dvd_add_right (dvd_mul_left f r)).mp h5
  have := modEq_neg_of_dvd this
  push_cast at this
  convert this using 2; ring

/-- **Kind 10 is II3.** -/
theorem famOfTag_II3 {a d e : ℕ} (hrM : Nat.Coprime r M) (h : famOfTag M r (10, a, d, e) = some xyz) :
    0 < d ∧ 4 * a * d * e ∣ M ∧ Nat.Coprime (4 * a * d) e ∧
      (r : ℤ) ≡ -(4 * (a : ℤ) ^ 2 * d) - e [ZMOD (4 * a * d * e : ℕ)] := by
  simp only [famOfTag] at h
  simp [Option.bind_eq_some_iff, Poly.divC, Poly.add, Poly.smul] at h
  obtain ⟨⟨⟨⟨-, hd⟩, -⟩, h1, h2⟩, -⟩ := h
  have h1 := Nat.dvd_of_mod_eq_zero h1
  have h2 := Nat.dvd_of_mod_eq_zero h2
  have hcop : Nat.Coprime (4 * a * d) e := by
    apply Nat.coprime_of_dvd
    intro q hq hq1 hqe
    have hqX : q ∣ 4 * a * d * e := hqe.mul_left _
    have hqr : q ∣ r := by
      have h3 : q ∣ r + (4 * a * a * d + e) := hqX.trans h1
      have h4 : q ∣ 4 * a * a * d + e := dvd_add (hq1.trans ⟨a, by ring⟩) hqe
      exact (Nat.dvd_add_left h4).mp h3
    exact hq.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hrM hqr (hqX.trans h2))
  refine ⟨hd, h2, hcop, ?_⟩
  have := modEq_neg_of_dvd h1
  push_cast at this
  convert this using 2 <;> push_cast <;> ring

end families

/-! ### Every reason of the tree -/

/-- The modulus of a reason's own class: `4abc` (Type I), `4ab` (Type II), `q` (divisor),
`4ad` (I1), `4acf` (I2), `4cdf` (I3), `4ab` (I4), `f` (II2), `4ade` (II3). -/
def _root_.Wit.ownModulus (w : Wit) : ℕ :=
  let (k, a, b, c) := w
  if k = 1 then 4 * a * b * c
  else if k = 2 then 4 * a * b
  else if k = 3 then a
  else if k = 5 then 4 * a * b
  else if k = 6 then 4 * a * b * c
  else if k = 7 then 4 * a * b * c
  else if k = 8 then 4 * a * b
  else if k = 9 then c
  else if k = 10 then 4 * a * b * c
  else 0

/-- The product of parameters whose `p`-adic valuation the parity rule forces to be odd:
`ab` (Type I, Type II, I4), `d` (I1, I3), `acf` (I2), `f` (II2), `de` (II3). -/
def _root_.Wit.parityPart (w : Wit) : ℕ :=
  let (k, a, b, c) := w
  if k = 1 ∨ k = 2 ∨ k = 8 then a * b
  else if k = 5 ∨ k = 7 then b
  else if k = 6 then a * b * c
  else if k = 9 then c
  else if k = 10 then b * c
  else a

/-- **Every reason of the tree obeys a parity rule.** Let `R mod M` be a near-square class at
an odd prime `p`, with `8 ∣ M`. If `entryOK M exc R w` accepts a reason `w` of nonzero kind
(not an exclusion), then `v_p(w.parityPart)` is odd, and `w.parityPart` divides the reason's own
modulus, which divides `M`. (Kind 3, a divisor, never applies to such a class.) -/
theorem entryOK_parity {p M R : ℕ} {exc : List ℕ} {w : Wit} (hp : p.Prime) (hp2 : p ≠ 2)
    (h8 : 8 ∣ M) (hR : NearSquareClass p M R) (hk : w.1 ≠ 0) (h : entryOK M exc R w = true) :
    Odd (w.parityPart.factorization p) ∧ w.parityPart ∣ w.ownModulus ∧ w.ownModulus ∣ M := by
  have hRM := hR.coprime hp hp2 h8
  have hR8 := hR.mod_eight hp hp2 h8
  obtain ⟨k, a, b, c⟩ := w
  simp only at hk
  unfold entryOK at h
  simp only [hk, ite_false] at h
  by_cases h3 : k = 3
  · subst h3
    simp only [ite_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at h
    obtain ⟨⟨⟨h2, -⟩, hM⟩, hc⟩ := h
    have := Nat.eq_one_of_dvd_coprimes hRM (Nat.dvd_of_mod_eq_zero hc) (Nat.dvd_of_mod_eq_zero hM)
    omega
  simp only [h3, ite_false] at h
  by_cases h5 : 5 ≤ k
  · simp only [h5, ite_true] at h
    split at h
    · rename_i x y z hxyz
      -- kinds 5–10
      have hk5 : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by
        by_contra hne
        simp only [famOfTag] at hxyz
        have h5' : k ≠ 5 := by omega
        have h6 : k ≠ 6 := by omega
        have h7 : k ≠ 7 := by omega
        have h8' : k ≠ 8 := by omega
        have h9 : k ≠ 9 := by omega
        have h10 : k ≠ 10 := by omega
        simp [h5', h6, h7, h8', h9, h10] at hxyz
      rcases hk5 with rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨hd, hM, hf, hfam⟩ := famOfTag_I1 hRM hxyz
        refine ⟨?_, ?_, ?_⟩
        · simpa [Wit.parityPart] using I1_class hp hp2 hR hR8 hM hd hf hfam
        · show b ∣ 4 * a * b; exact ⟨4 * a, by ring⟩
        · simpa [Wit.ownModulus] using hM
      · obtain ⟨ha, hc, hM, hcop, hfam, hfam'⟩ := famOfTag_I2 hRM hxyz
        refine ⟨?_, ?_, ?_⟩
        · simpa [Wit.parityPart] using I2_class hp hp2 hR hR8 hM ha hc hcop hfam hfam'
        · show a * b * c ∣ 4 * a * b * c; exact ⟨4, by ring⟩
        · simpa [Wit.ownModulus] using hM
      · obtain ⟨hd, hM, hcop, hfam, hfam'⟩ := famOfTag_I3 hRM hxyz
        refine ⟨?_, ?_, ?_⟩
        · simpa [Wit.parityPart] using (I3_class hp hp2 hR hR8 hM hd hcop hfam hfam').1
        · show b ∣ 4 * a * b * c; exact ⟨4 * a * c, by ring⟩
        · simpa [Wit.ownModulus] using hM
      · obtain ⟨ha, hb, he, hM, hcop, hfam⟩ := famOfTag_I4 hxyz
        refine ⟨?_, ?_, ?_⟩
        · simpa [Wit.parityPart] using I4_class hp hp2 hR hR8 hM ha hb he hcop hfam
        · show a * b ∣ 4 * a * b; exact ⟨4, by ring⟩
        · simpa [Wit.ownModulus] using hM
      · obtain ⟨hd, hM, hf, hfam⟩ := famOfTag_II2 hxyz
        refine ⟨?_, ?_, ?_⟩
        · simpa [Wit.parityPart] using II2_class hp hR hM hd hf hfam
        · show c ∣ c; exact dvd_rfl
        · simpa [Wit.ownModulus] using hM
      · obtain ⟨hd, hM, hcop, hfam⟩ := famOfTag_II3 hRM hxyz
        refine ⟨?_, ?_, ?_⟩
        · simpa [Wit.parityPart] using II3_class hp hp2 hR hR8 hM hd hcop hfam
        · show b * c ∣ 4 * a * b * c; exact ⟨4 * a, by ring⟩
        · simpa [Wit.ownModulus] using hM
    · contradiction
  · simp only [h5, ite_false] at h
    -- kinds 1, 2 (witOK rejects 4)
    have hk12 : k = 1 ∨ k = 2 := by
      by_contra hne
      simp only [witOK, Bool.and_eq_true, beq_iff_eq] at h
      have h2 : k ≠ 2 := by omega
      simp [h2, show k ≠ 1 by omega] at h
    rcases hk12 with rfl | rfl
    · have hM := (witOK_own h).2.1
      refine ⟨?_, ?_, ?_⟩
      · simpa [Wit.parityPart] using witI_parity hp hp2 h8 h hR
      · show a * b ∣ 4 * a * b * c; exact ⟨4 * c, by ring⟩
      · simpa [Wit.ownModulus, Wit.modulus] using hM
    · have hM := (witOK_own h).2.1
      refine ⟨?_, ?_, ?_⟩
      · simpa [Wit.parityPart] using witII_parity hp hp2 h hR8 hR
      · show a * b ∣ 4 * a * b; exact ⟨4, by ring⟩
      · simpa [Wit.ownModulus, Wit.modulus] using hM

/-- **Lemma A with parity, for the tree.** Under the hypotheses of `entryOK_parity`, `p`
divides the reason's own modulus. -/
theorem entryOK_dvd_ownModulus {p M R : ℕ} {exc : List ℕ} {w : Wit} (hp : p.Prime)
    (hp2 : p ≠ 2) (h8 : 8 ∣ M) (hR : NearSquareClass p M R) (hk : w.1 ≠ 0)
    (h : entryOK M exc R w = true) : p ∣ w.ownModulus := by
  obtain ⟨hodd, hdvd, -⟩ := entryOK_parity hp hp2 h8 hR hk h
  have hpos : 0 < w.parityPart.factorization p := by rcases hodd with ⟨t, ht⟩; omega
  exact (Nat.dvd_of_factorization_pos hpos.ne').trans hdvd

end ErdosStrausOptimality.Parity

#print axioms ErdosStrausOptimality.Parity.NearSquareClass.mod_eight
#print axioms ErdosStrausOptimality.Parity.NearSquareClass.coprime
#print axioms ErdosStrausOptimality.Parity.witI_I4
#print axioms ErdosStrausOptimality.Parity.witI_parity
#print axioms ErdosStrausOptimality.Parity.famOfTag_I1
#print axioms ErdosStrausOptimality.Parity.famOfTag_I2
#print axioms ErdosStrausOptimality.Parity.famOfTag_I3
#print axioms ErdosStrausOptimality.Parity.famOfTag_I4
#print axioms ErdosStrausOptimality.Parity.famOfTag_II2
#print axioms ErdosStrausOptimality.Parity.famOfTag_II3
#print axioms ErdosStrausOptimality.Parity.entryOK_parity
#print axioms ErdosStrausOptimality.Parity.entryOK_dvd_ownModulus
