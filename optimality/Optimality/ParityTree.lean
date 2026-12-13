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
* `famLinOK` kinds 5–10, through `famLinOK_I1` … `famLinOK_II3`, which extract the family
  hypotheses from a successful `famLinOK` (the congruences it checks on the class):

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

/-- The core of the Type I case: if `4abc ∣ R(a + b) + c` and `(c, R) = 1`, then `c ∣ a + b`, and
with `e = (a + b)/c`: `(e, 4ab) = 1` and `4ab ∣ R e + 1`. -/
theorem typeI_I4 {R a b c : ℕ} (hc : 0 < c) (hcR : Nat.Coprime c R)
    (hd : 4 * a * b * c ∣ R * (a + b) + c) :
    c ∣ a + b ∧ Nat.Coprime ((a + b) / c) (4 * a * b) ∧ 4 * a * b ∣ R * ((a + b) / c) + 1 := by
  have hcab : c ∣ a + b := by
    have h1 : c ∣ R * (a + b) + c := (Dvd.intro_left _ rfl).trans hd
    exact hcR.dvd_of_dvd_mul_left ((Nat.dvd_add_left (dvd_refl c)).mp h1)
  obtain ⟨e, he⟩ := hcab
  have hce : (a + b) / c = e := by rw [he, Nat.mul_div_cancel_left _ hc]
  rw [hce]
  have hd' : 4 * a * b ∣ R * e + 1 := by
    have : 4 * a * b * c ∣ c * (R * e + 1) := by
      convert hd using 1; rw [he]; ring
    rw [mul_comm (4 * a * b) c] at this
    exact Nat.dvd_of_mul_dvd_mul_left hc this
  exact ⟨⟨e, he⟩, coprime_of_dvd_mul_add_one (show 4 * a * b ∣ e * R + 1 by
    rw [mul_comm e R]; exact hd'), hd'⟩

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
  have hcR : Nat.Coprime c R := (hRM.coprime_dvd_right (Dvd.intro_left _ rfl |>.trans hMd)).symm
  obtain ⟨hcab, hcop, hd'⟩ := typeI_I4 hc hcR (Nat.dvd_of_mod_eq_zero h)
  refine ⟨ha, hb, hc, hcab, (Dvd.intro c rfl).trans hMd, hcop, ?_⟩
  have := modEq_neg_of_dvd (x := R * ((a + b) / c)) (y := 1) hd'
  push_cast at this; exact this

/-- **I4 for the tree's Type I witnesses.** If `(1, a, b, c)` passes `witOK R M`, and `R mod M`
is a near-square class at an odd prime `p` with `8 ∣ M`, then `v_p(ab)` is odd. -/
theorem witI_parity {p M R a b c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h8 : 8 ∣ M)
    (h : witOK R M (1, a, b, c) = true) (hR : NearSquareClass p M R) :
    Odd ((a * b).factorization p) := by
  obtain ⟨ha, hb, -, hcab, hM, hcop, hfam⟩ := witI_I4 (hR.coprime hp hp2 h8) h
  exact I4_class hp hp2 hR (hR.mod_eight hp hp2 h8) hM ha hb (Nat.div_dvd_of_dvd hcab) hcop hfam

/-! ### The family hypotheses of a reason -/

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

/-- The hypotheses of the family of a reason `w`, for the residue `R`, as divisibilities of
natural numbers. These are what `entryOK` implies for a residue prime to the modulus
(`entryOK_fam`); they mention the level's modulus only through `w.ownModulus ∣ M`. Kind 3 (a
divisor) and the kinds `entryOK` rejects are `False`. -/
def FamConds : Wit → ℕ → Prop
  | (1, a, b, c), R => 0 < a ∧ 0 < b ∧ 0 < c ∧ 4 * a * b * c ∣ R * (a + b) + c
  | (2, a, b, e), R => 0 < a ∧ 0 < b ∧ 0 < e ∧ e ∣ a + b ∧ 4 * a * b ∣ R + e
  | (5, a, d, f), R => 0 < d ∧ f ∣ 4 * a * a * d + 1 ∧ 4 * a * d ∣ R + f
  | (6, a, c, f), R => 0 < a ∧ 0 < c ∧ Nat.Coprime f (4 * a * c) ∧ 4 * a * c ∣ R + f ∧
      f ∣ a * R + c
  | (7, c, d, f), R => 0 < d ∧ Nat.Coprime f (4 * c * d) ∧ 4 * c * d ∣ R + f ∧
      f ∣ R * R + 4 * c * c * d
  | (8, a, b, e), R => 0 < a ∧ 0 < b ∧ e ∣ a + b ∧ Nat.Coprime e (4 * a * b) ∧
      4 * a * b ∣ R * e + 1
  | (9, a, d, f), R => 0 < d ∧ 4 * a * d ∣ f + 1 ∧ f ∣ R + 4 * a * a * d
  | (10, a, d, e), R => 0 < d ∧ Nat.Coprime (4 * a * d) e ∧ 4 * a * d * e ∣ R + (4 * a * a * d + e)
  | _, _ => False

/-- Only kinds 1, 2 and 5–10 have family hypotheses. -/
theorem FamConds.kind {k a b c R : ℕ} (h : FamConds (k, a, b, c) R) :
    k = 1 ∨ k = 2 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by
  unfold FamConds at h
  split at h
  all_goals first
    | exact h.elim
    | (rename_i heq; simp only [Prod.mk.injEq] at heq; omega)

/-! ### The families of `famLinOK`: what a successful check implies -/

section families

variable {M r : ℕ}

/-- What `linOK` checks, as divisibilities. -/
theorem linOK_iff {α β Q : ℕ} : linOK M r α β Q = true ↔ Q ∣ α * M ∧ Q ∣ α * r + β := by
  simp only [linOK, Bool.and_eq_true, beq_iff_eq, Nat.dvd_iff_mod_eq_zero]

/-- What `quadOK` checks, as divisibilities. -/
theorem quadOK_iff {f K Q : ℕ} : quadOK M r f K Q = true ↔
    Q ∣ M * M ∧ Q ∣ (2 * r + f) * M ∧ Q ∣ r * r + f * r + K := by
  simp only [quadOK, Bool.and_eq_true, beq_iff_eq, Nat.dvd_iff_mod_eq_zero, and_assoc]

/-- `famLinOK` on a parameter triple: positivity and the kind's congruences. -/
theorem famLinOK_iff {k a b c : ℕ} : famLinOK M r (k, a, b, c) = true ↔
    0 < a ∧ 0 < b ∧ 0 < c ∧
    (if k = 5 then linOK M r (4 * a * a * b + 1) c (4 * a * b * c)
     else if k = 6 then linOK M r 1 c (4 * a * b) && linOK M r a b c
     else if k = 7 then linOK M r 1 c (4 * a * b) && quadOK M r c (4 * a * a * b) (4 * a * b * c)
     else if k = 8 then (a + b) % c == 0 && linOK M r c 1 (4 * a * b)
     else if k = 9 then (c + 1) % (4 * a * b) == 0 && linOK M r ((c + 1) / (4 * a * b)) a c
     else if k = 10 then linOK M r 1 (4 * a * a * b + c) (4 * a * b * c) &&
       a < c * ((r + (4 * a * a * b + c)) / (4 * a * b * c))
     else false) = true := by
  simp only [famLinOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- **Kind 5 is I1.** -/
theorem famLinOK_I1 {a d f : ℕ} (hrM : Nat.Coprime r M) (h : famLinOK M r (5, a, d, f) = true) :
    FamConds (5, a, d, f) r ∧ 4 * a * d ∣ M := by
  rw [famLinOK_iff] at h
  obtain ⟨-, hd, -, h⟩ := h
  simp only [ite_true, linOK_iff] at h
  obtain ⟨h1, h2⟩ := h
  have hX : 4 * a * d ∣ 4 * a * d * f := ⟨f, rfl⟩
  have e1 : (4 * a * a * d + 1) * r + f = 4 * a * d * (a * r) + (r + f) := by ring
  have e2 : (4 * a * a * d + 1) * M = 4 * a * d * (a * M) + M := by ring
  have hrf : 4 * a * d ∣ r + f := by
    have := hX.trans h2; rw [e1] at this
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp this
  have hM : 4 * a * d ∣ M := by
    have := hX.trans h1; rw [e2] at this
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp this
  have hf : f ∣ 4 * a * d * f := ⟨4 * a * d, by ring⟩
  have e3 : f ∣ r * (4 * a * a * d + 1) := by
    have := hf.trans h2
    rw [mul_comm r]; exact (Nat.dvd_add_left (dvd_refl f)).mp this
  have e4 : f ∣ M * (4 * a * a * d + 1) := by rw [mul_comm M]; exact hf.trans h1
  exact ⟨⟨hd, dvd_of_dvd_both hrM e3 e4, hrf⟩, hM⟩

/-- **Kind 6 is I2.** -/
theorem famLinOK_I2 {a c f : ℕ} (hrM : Nat.Coprime r M) (h : famLinOK M r (6, a, c, f) = true) :
    FamConds (6, a, c, f) r ∧ 4 * a * c * f ∣ M := by
  rw [famLinOK_iff] at h
  obtain ⟨ha, hc, -, h⟩ := h
  simp only [show (6 : ℕ) ≠ 5 by decide, ite_true, ite_false, Bool.and_eq_true, linOK_iff,
    one_mul] at h
  obtain ⟨⟨h2, h1⟩, h4, h3⟩ := h
  have hcop : Nat.Coprime f (4 * a * c) := coprime_of_dvd_add hrM h2 h1
  have hfa : Nat.Coprime f a := hcop.coprime_dvd_right ⟨4 * c, by ring⟩
  have hfM : f ∣ M := hfa.dvd_of_dvd_mul_left h4
  exact ⟨⟨ha, hc, hcop, h1, h3⟩, hcop.symm.mul_dvd_of_dvd_of_dvd h2 hfM⟩

/-- **Kind 7 is I3.** -/
theorem famLinOK_I3 {c d f : ℕ} (hrM : Nat.Coprime r M) (h : famLinOK M r (7, c, d, f) = true) :
    FamConds (7, c, d, f) r ∧ 4 * c * d * f ∣ M := by
  rw [famLinOK_iff] at h
  obtain ⟨-, hd, -, h⟩ := h
  simp only [show (7 : ℕ) ≠ 5 by decide, show (7 : ℕ) ≠ 6 by decide, ite_true, ite_false,
    Bool.and_eq_true, linOK_iff, quadOK_iff, one_mul] at h
  obtain ⟨⟨h2, h1⟩, -, h4, h3'⟩ := h
  have hf : f ∣ 4 * c * d * f := ⟨4 * c * d, by ring⟩
  have h3 : f ∣ r * r + 4 * c * c * d := by
    have := hf.trans h3'
    rw [show r * r + f * r + 4 * c * c * d = (r * r + 4 * c * c * d) + f * r by ring] at this
    exact (Nat.dvd_add_left (dvd_mul_right f r)).mp this
  have hcop : Nat.Coprime f (4 * c * d) := coprime_of_dvd_add hrM h2 h1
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
    have h5 : f ∣ (2 * r + f) * M := hf.trans h4
    have : f ∣ (2 * r) * M := by
      rw [show (2 * r + f) * M = 2 * r * M + f * M by ring] at h5
      exact (Nat.dvd_add_left (dvd_mul_right f M)).mp h5
    exact (Nat.Coprime.mul_right hf2 hfr).dvd_of_dvd_mul_left this
  exact ⟨⟨hd, hcop, h1, h3⟩, hcop.symm.mul_dvd_of_dvd_of_dvd h2 hfM⟩

/-- **Kind 8 is I4.** -/
theorem famLinOK_I4 {a b e : ℕ} (h : famLinOK M r (8, a, b, e) = true) :
    FamConds (8, a, b, e) r ∧ 4 * a * b ∣ M := by
  rw [famLinOK_iff] at h
  obtain ⟨ha, hb, -, h⟩ := h
  simp only [show (8 : ℕ) ≠ 5 by decide, show (8 : ℕ) ≠ 6 by decide,
    show (8 : ℕ) ≠ 7 by decide, ite_true, ite_false, Bool.and_eq_true, linOK_iff,
    beq_iff_eq] at h
  obtain ⟨h0, h2, h1⟩ := h
  have h0 := Nat.dvd_of_mod_eq_zero h0
  have hcop : Nat.Coprime e (4 * a * b) := coprime_of_dvd_mul_add_one h1
  exact ⟨⟨ha, hb, h0, hcop, by rw [mul_comm r e]; exact h1⟩, hcop.symm.dvd_of_dvd_mul_left h2⟩

/-- **Kind 9 is II2.** -/
theorem famLinOK_II2 {a d f : ℕ} (h : famLinOK M r (9, a, d, f) = true) :
    FamConds (9, a, d, f) r ∧ f ∣ M := by
  rw [famLinOK_iff] at h
  obtain ⟨ha, hd, -, h⟩ := h
  simp only [show (9 : ℕ) ≠ 5 by decide, show (9 : ℕ) ≠ 6 by decide,
    show (9 : ℕ) ≠ 7 by decide, show (9 : ℕ) ≠ 8 by decide, ite_true, ite_false,
    Bool.and_eq_true, linOK_iff, beq_iff_eq] at h
  obtain ⟨h1, h4, h3⟩ := h
  obtain ⟨C, hC⟩ := Nat.dvd_of_mod_eq_zero h1
  have h0 : 0 < 4 * a * d := by positivity
  rw [hC, Nat.mul_div_cancel_left _ h0] at h3 h4
  have hfC : Nat.Coprime f C := by
    apply Nat.coprime_of_dvd
    intro q hq hqf hqC
    have : q ∣ f + 1 := hC ▸ hqC.mul_left _
    exact hq.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right hqf).mp this))
  refine ⟨⟨hd, ⟨C, hC⟩, ?_⟩, hfC.dvd_of_dvd_mul_left h4⟩
  have h5 : f ∣ (C * r + a) * (4 * a * d) := h3.mul_right _
  have e : (C * r + a) * (4 * a * d) = r * (4 * a * d * C) + 4 * a * a * d := by ring
  rw [e, ← hC, show r * (f + 1) + 4 * a * a * d = r * f + (r + 4 * a * a * d) by ring] at h5
  exact (Nat.dvd_add_right (dvd_mul_left f r)).mp h5

/-- **Kind 10 is II3.** -/
theorem famLinOK_II3 {a d e : ℕ} (hrM : Nat.Coprime r M) (h : famLinOK M r (10, a, d, e) = true) :
    FamConds (10, a, d, e) r ∧ 4 * a * d * e ∣ M := by
  rw [famLinOK_iff] at h
  obtain ⟨-, hd, -, h⟩ := h
  simp only [show (10 : ℕ) ≠ 5 by decide, show (10 : ℕ) ≠ 6 by decide,
    show (10 : ℕ) ≠ 7 by decide, show (10 : ℕ) ≠ 8 by decide, show (10 : ℕ) ≠ 9 by decide,
    ite_true, ite_false, Bool.and_eq_true, linOK_iff, one_mul, decide_eq_true_eq] at h
  obtain ⟨⟨h2, h1⟩, -⟩ := h
  have hcop : Nat.Coprime (4 * a * d) e := by
    apply Nat.coprime_of_dvd
    intro q hq hq1 hqe
    have hqX : q ∣ 4 * a * d * e := hqe.mul_left _
    have hqr : q ∣ r := by
      have h3 : q ∣ r + (4 * a * a * d + e) := hqX.trans h1
      have h4 : q ∣ 4 * a * a * d + e := dvd_add (hq1.trans ⟨a, by ring⟩) hqe
      exact (Nat.dvd_add_left h4).mp h3
    exact hq.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hrM hqr (hqX.trans h2))
  exact ⟨⟨hd, hcop, h1⟩, h2⟩

/-- Only kinds 5–10 pass `famLinOK`. -/
theorem famLinOK_kind {k a b c : ℕ} (h : famLinOK M r (k, a, b, c) = true) :
    k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by
  by_contra hne
  rw [famLinOK_iff] at h
  simp [show k ≠ 5 by omega, show k ≠ 6 by omega, show k ≠ 7 by omega,
    show k ≠ 8 by omega, show k ≠ 9 by omega, show k ≠ 10 by omega] at h

/-- **The families of `famLinOK` (kinds 5–10) satisfy their family hypotheses**, with own
modulus dividing `M`, for a residue prime to `M`. -/
theorem famLinOK_famConds {k a b c : ℕ} (hrM : Nat.Coprime r M)
    (h : famLinOK M r (k, a, b, c) = true) :
    FamConds (k, a, b, c) r ∧ Wit.ownModulus (k, a, b, c) ∣ M := by
  rcases famLinOK_kind h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact famLinOK_I1 hrM h
  · exact famLinOK_I2 hrM h
  · exact famLinOK_I3 hrM h
  · exact famLinOK_I4 h
  · exact famLinOK_II2 h
  · exact famLinOK_II3 hrM h

end families

/-! ### From `entryOK` to the family hypotheses -/

/-- **Every reason of the tree is a family class.** If `entryOK M exc r w` accepts a reason of
nonzero kind and `gcd(r, M) = 1`, then `w` satisfies its family's hypotheses for `r`, and its own
modulus divides `M`. -/
theorem entryOK_fam {M r : ℕ} {exc : NatTree} {w : Wit} (hrM : Nat.Coprime r M) (hk : w.1 ≠ 0)
    (h : entryOK M exc r w = true) : FamConds w r ∧ w.ownModulus ∣ M := by
  obtain ⟨k, a, b, c⟩ := w
  simp only at hk
  unfold entryOK at h
  simp only [hk, ite_false] at h
  by_cases h3 : k = 3
  · subst h3
    simp only [ite_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at h
    obtain ⟨⟨⟨h2, -⟩, hM⟩, hc⟩ := h
    have := Nat.eq_one_of_dvd_coprimes hrM (Nat.dvd_of_mod_eq_zero hc) (Nat.dvd_of_mod_eq_zero hM)
    omega
  simp only [h3, ite_false] at h
  by_cases h5 : 5 ≤ k
  · simp only [h5, ite_true] at h
    exact famLinOK_famConds hrM h
  · simp only [h5, ite_false] at h
    have hk12 : k = 1 ∨ k = 2 := by
      by_contra hne
      simp only [witOK, Bool.and_eq_true, beq_iff_eq] at h
      simp [show k ≠ 2 by omega, show k ≠ 1 by omega] at h
    have hM := (witOK_own h).2.1
    simp only [witOK, Wit.modulus, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨ha, hb⟩, hc⟩, -⟩, h⟩ := h
    rcases hk12 with rfl | rfl
    · simp only [show ¬ ((1 : ℕ) = 2) by decide, ite_false, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨⟨ha, hb, hc, Nat.dvd_of_mod_eq_zero h.2⟩, by
        show 4 * a * b * c ∣ M; simpa [Wit.modulus] using hM⟩
    · simp only [ite_true, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨⟨ha, hb, hc, Nat.dvd_of_mod_eq_zero h.1, Nat.dvd_of_mod_eq_zero h.2⟩, by
        show 4 * a * b ∣ M; simpa [Wit.modulus] using hM⟩

/-- `R ≡ r (mod X)` and `X ∣ r·s + t` give `X ∣ R·s + t`. -/
theorem dvd_transfer {X R r s t : ℕ} (hRr : R ≡ r [MOD X]) (h : X ∣ r * s + t) : X ∣ R * s + t :=
  Nat.modEq_zero_iff_dvd.mp (((hRr.mul_right s).add_right t).trans (Nat.modEq_zero_iff_dvd.mpr h))

/-- **The family hypotheses depend only on the class modulo the reason's own modulus.** -/
theorem FamConds.transfer {w : Wit} {R r : ℕ} (h : FamConds w r) (hRr : R ≡ r [MOD w.ownModulus]) :
    FamConds w R := by
  obtain ⟨k, a, b, c⟩ := w
  rcases FamConds.kind h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hR : R ≡ r [MOD 4 * a * b * c] := hRr
    exact ⟨h.1, h.2.1, h.2.2.1, dvd_transfer hR h.2.2.2⟩
  · have hR : R ≡ r [MOD 4 * a * b] := hRr
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
    simpa using dvd_transfer (s := 1) hR (by simpa using h.2.2.2.2)
  · have hR : R ≡ r [MOD 4 * a * b] := hRr
    exact ⟨h.1, h.2.1, by simpa using dvd_transfer (s := 1) hR (by simpa using h.2.2)⟩
  · have hR : R ≡ r [MOD 4 * a * b * c] := hRr
    obtain ⟨ha, hb, hcop, h1, h2⟩ := h
    refine ⟨ha, hb, hcop, by simpa using dvd_transfer (s := 1) (hR.of_dvd ⟨c, rfl⟩) (by simpa using h1), ?_⟩
    rw [mul_comm a R]; rw [mul_comm a r] at h2
    exact dvd_transfer (hR.of_dvd ⟨4 * a * b, by ring⟩) h2
  · have hR : R ≡ r [MOD 4 * a * b * c] := hRr
    obtain ⟨hd, hcop, h1, h2⟩ := h
    refine ⟨hd, hcop, by simpa using dvd_transfer (s := 1) (hR.of_dvd ⟨c, rfl⟩) (by simpa using h1), ?_⟩
    have hc : R ≡ r [MOD c] := hR.of_dvd ⟨4 * a * b, by ring⟩
    exact Nat.modEq_zero_iff_dvd.mp (((hc.mul hc).add_right _).trans (Nat.modEq_zero_iff_dvd.mpr h2))
  · have hR : R ≡ r [MOD 4 * a * b] := hRr
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, dvd_transfer hR h.2.2.2.2⟩
  · have hR : R ≡ r [MOD c] := hRr
    exact ⟨h.1, h.2.1, by simpa using dvd_transfer (s := 1) hR (by simpa using h.2.2)⟩
  · have hR : R ≡ r [MOD 4 * a * b * c] := hRr
    exact ⟨h.1, h.2.1, by simpa using dvd_transfer (s := 1) hR (by simpa using h.2.2)⟩

/-! ### The parity rule for every family -/

/-- **The parity rule for every reason's family.** Let `R mod M` be a near-square class at an odd
prime `p` with `8 ∣ M`. If `w` satisfies its family's hypotheses for `R` and its own modulus
divides `M`, then `v_p(w.parityPart)` is odd. -/
theorem famConds_parity {p M R : ℕ} {w : Wit} (hp : p.Prime) (hp2 : p ≠ 2) (h8 : 8 ∣ M)
    (hR : NearSquareClass p M R) (hown : w.ownModulus ∣ M) (h : FamConds w R) :
    Odd (w.parityPart.factorization p) := by
  have hRM := hR.coprime hp hp2 h8
  have hR8 := hR.mod_eight hp hp2 h8
  obtain ⟨k, a, b, c⟩ := w
  rcases FamConds.kind h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- Type I witness: I4 with e = (a + b)/c
    show Odd ((a * b).factorization p)
    have hM : 4 * a * b * c ∣ M := hown
    obtain ⟨ha, hb, hc, hd⟩ := h
    have hcR : Nat.Coprime c R := (hRM.coprime_dvd_right ((Dvd.intro_left _ rfl).trans hM)).symm
    obtain ⟨hcab, hcop, hd'⟩ := typeI_I4 hc hcR hd
    have hfam := modEq_neg_of_dvd (x := R * ((a + b) / c)) (y := 1) hd'
    push_cast at hfam
    exact I4_class hp hp2 hR hR8 ((Dvd.intro c rfl).trans hM) ha hb (Nat.div_dvd_of_dvd hcab)
      hcop hfam
  · -- Type II witness: II1
    show Odd ((a * b).factorization p)
    have hM : 4 * a * b ∣ M := hown
    obtain ⟨ha, hb, -, he, hRe⟩ := h
    exact II1_class hp hp2 hR hR8 hM ha hb he (coprime_of_dvd_add hRM hM hRe)
      (modEq_neg_of_dvd hRe)
  · -- I1
    show Odd (b.factorization p)
    have hM : 4 * a * b ∣ M := hown
    obtain ⟨hd, hf, hRf⟩ := h
    exact I1_class hp hp2 hR hR8 hM hd (by convert hf using 2; ring) (modEq_neg_of_dvd hRf)
  · -- I2
    show Odd ((a * b * c).factorization p)
    have hM : 4 * a * b * c ∣ M := hown
    obtain ⟨ha, hb, hcop, h1, h2⟩ := h
    have hfam' := modEq_neg_of_dvd h2
    push_cast at hfam'
    exact I2_class hp hp2 hR hR8 hM ha hb hcop (modEq_neg_of_dvd h1) hfam'
  · -- I3
    show Odd (b.factorization p)
    have hM : 4 * a * b * c ∣ M := hown
    obtain ⟨hd, hcop, h1, h2⟩ := h
    have hfam' := modEq_neg_of_dvd h2
    push_cast at hfam'
    exact (I3_class hp hp2 hR hR8 hM hd hcop (modEq_neg_of_dvd h1)
      (by convert hfam' using 2 <;> ring)).1
  · -- I4
    show Odd ((a * b).factorization p)
    have hM : 4 * a * b ∣ M := hown
    obtain ⟨ha, hb, he, hcop, h1⟩ := h
    have hfam := modEq_neg_of_dvd h1
    push_cast at hfam
    exact I4_class hp hp2 hR hR8 hM ha hb he hcop hfam
  · -- II2
    show Odd (c.factorization p)
    have hM : c ∣ M := hown
    obtain ⟨hd, hf, h1⟩ := h
    have hfam := modEq_neg_of_dvd h1
    push_cast at hfam
    exact II2_class hp hR hM hd hf (by convert hfam using 2; ring)
  · -- II3
    show Odd ((b * c).factorization p)
    have hM : 4 * a * b * c ∣ M := hown
    obtain ⟨hd, hcop, h1⟩ := h
    have hfam := modEq_neg_of_dvd h1
    push_cast at hfam
    exact II3_class hp hp2 hR hR8 hM hd hcop (by convert hfam using 2 <;> push_cast <;> ring)

/-- The parity part divides the reason's own modulus. -/
theorem parityPart_dvd {w : Wit} {R : ℕ} (h : FamConds w R) : w.parityPart ∣ w.ownModulus := by
  obtain ⟨k, a, b, c⟩ := w
  rcases FamConds.kind h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show a * b ∣ 4 * a * b * c; exact ⟨4 * c, by ring⟩
  · show a * b ∣ 4 * a * b; exact ⟨4, by ring⟩
  · show b ∣ 4 * a * b; exact ⟨4 * a, by ring⟩
  · show a * b * c ∣ 4 * a * b * c; exact ⟨4, by ring⟩
  · show b ∣ 4 * a * b * c; exact ⟨4 * a * c, by ring⟩
  · show a * b ∣ 4 * a * b; exact ⟨4, by ring⟩
  · show c ∣ c; exact dvd_rfl
  · show b * c ∣ 4 * a * b * c; exact ⟨4 * a, by ring⟩

/-! ### The corollary for the tree -/

/-- **Every reason of the tree obeys a parity rule.** Let `R mod M` be a near-square class at
an odd prime `p`, with `8 ∣ M`. If `entryOK M exc R w` accepts a reason `w` of nonzero kind
(not an exclusion), then `v_p(w.parityPart)` is odd, and `w.parityPart` divides the reason's own
modulus, which divides `M`. (Kind 3, a divisor, never applies to such a class.) -/
theorem entryOK_parity {p M R : ℕ} {exc : NatTree} {w : Wit} (hp : p.Prime) (hp2 : p ≠ 2)
    (h8 : 8 ∣ M) (hR : NearSquareClass p M R) (hk : w.1 ≠ 0) (h : entryOK M exc R w = true) :
    Odd (w.parityPart.factorization p) ∧ w.parityPart ∣ w.ownModulus ∧ w.ownModulus ∣ M := by
  obtain ⟨hfam, hown⟩ := entryOK_fam (hR.coprime hp hp2 h8) hk h
  exact ⟨famConds_parity hp hp2 h8 hR hown hfam, parityPart_dvd hfam, hown⟩

/-- **Lemma A with parity, for the tree.** Under the hypotheses of `entryOK_parity`, `p`
divides the reason's own modulus. -/
theorem entryOK_dvd_ownModulus {p M R : ℕ} {exc : NatTree} {w : Wit} (hp : p.Prime)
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
#print axioms ErdosStrausOptimality.Parity.famLinOK_I1
#print axioms ErdosStrausOptimality.Parity.famLinOK_I2
#print axioms ErdosStrausOptimality.Parity.famLinOK_I3
#print axioms ErdosStrausOptimality.Parity.famLinOK_I4
#print axioms ErdosStrausOptimality.Parity.famLinOK_II2
#print axioms ErdosStrausOptimality.Parity.famLinOK_II3
#print axioms ErdosStrausOptimality.Parity.famLinOK_famConds
#print axioms ErdosStrausOptimality.Parity.entryOK_fam
#print axioms ErdosStrausOptimality.Parity.FamConds.transfer
#print axioms ErdosStrausOptimality.Parity.famConds_parity
#print axioms ErdosStrausOptimality.Parity.entryOK_parity
#print axioms ErdosStrausOptimality.Parity.entryOK_dvd_ownModulus
