import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Only non-residues are exceptional (brief 55)

`abL_shape` (`Xi5/TwoHard.lean`, any τ) reduces "a type-ab family class at ℓ contains ξ_ℓ(τ) or
ξ_ℓ(τ⁻¹)" to a solution of

  (★) 4μk·abc = μa + μc + ab + τbc,  a, b, c, k, μ ≥ 1,  a + τc = Zμ,  Z = ℓ^t, t ≥ 1.

Brief 46 observed (computed, τ ≤ 200, 1,684 cases) that whenever such a solution exists for an odd
prime ℓ ∤ τ, τ is a quadratic non-residue mod ℓ. This file proves it for every τ.

**Argument.** Dividing (★) by μ gives 4kabc = a + c + bZ. Put e = 4kab − 1, so c·e = a + bZ and
e ≡ −1 (mod 4ab).
1. `jacobi_of_dvd_succ`: if 4x ∣ e + 1 then J(x | e) = 1 (reciprocity; the even part by J(2 | e) = 1,
   since e ≡ 7 mod 8).
2. `star_jacobi_Z`: bZ ≡ −a (mod e), so J(b | e)·J(Z | e) = J(−1 | e)·J(a | e) = −1, hence
   J(Z | e) = −1. This holds for every Z in the Z-list, prime power or not.
3. `jacobi_neg_of_pow`: for Z = ℓ^t this forces t odd and J(−e | ℓ) = −1 (reciprocity, e ≡ 3 mod 4).
4. c(e + τ) = (μ + b)Z. If ℓ^t ∤ c then ℓ ∣ e + τ, so J(τ | ℓ) = J(−e | ℓ) = −1. Symmetrically, with
   f = 4kbc − 1: a(τf + 1) = (μ + τb)Z, so if ℓ^t ∤ a then ℓ ∣ τf + 1 and again J(τ | ℓ) = −1.
   If ℓ^t divides both a and c, (★) becomes 4kbZ·a'c' = a' + c' + b, impossible for Z ≥ 3.

**Results.**
* `star_jacobi_Z`: for every solution of (★) (any Z), J(Z | 4kab − 1) = −1.
* `star_nonres`: every solution of (★) with Z = ℓ^t (ℓ odd prime, t ≥ 1) has t odd and
  J(τ | ℓ) = −1 (so ℓ ∤ τ is a conclusion, not a hypothesis); `star_not_square` states it as
  "τ is not a square mod ℓ".
* `star_false_of_sq`: if τ is a square mod ℓ, (★) has no such solution. This is exactly the
  hypothesis `hstar` of `abL_shape`, for every τ and every odd prime ℓ (ℓ ∣ τ included: 0 is a
  square, and then there is no such solution either).

As for the rest of `Xi5`, this is about the covering method, not about the conjecture.
-/

open scoped NumberTheorySymbols

namespace Xi5

/-- Congruent tops give equal Jacobi symbols. -/
theorem jac_congr {A B : ℤ} {n : ℕ} (h : (n : ℤ) ∣ A - B) : J(A | n) = J(B | n) := by
  have h' : (n : ℤ) ∣ B - A := by rw [← neg_sub]; exact (dvd_neg).mpr h
  exact jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr h')

/-- If 4x ∣ e + 1 (so e ≡ −1 mod 4x) then J(x | e) = 1. -/
theorem jacobi_of_dvd_succ {x e : ℕ} (hx : 0 < x) (h : 4 * x ∣ e + 1) : J(x | e) = 1 := by
  have he3 : e % 4 = 3 := by
    have : 4 ∣ e + 1 := dvd_trans (Dvd.intro x rfl) h
    omega
  have heo : Odd e := Nat.odd_iff.mpr (by omega)
  obtain ⟨s, y, hy, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hx.ne'
  have hyd : y ∣ e + 1 := dvd_trans (Dvd.intro_left (4 * 2 ^ s) (by ring)) h
  -- the odd part: J(y | e) = 1
  have hJy : J(y | e) = 1 := by
    have hmod : J((e : ℤ) | y) = J(-1 | y) := by
      apply jac_congr
      obtain ⟨m, hm⟩ := hyd
      have : ((e + 1 : ℕ) : ℤ) = ((y * m : ℕ) : ℤ) := by rw [hm]
      push_cast at this
      exact ⟨m, by linarith⟩
    rw [jacobiSym.at_neg_one hy] at hmod
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hy) with hy1 | hy3
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four hy1 heo, hmod,
        ZMod.χ₄_nat_one_mod_four hy1]
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four hy3 he3, hmod,
        ZMod.χ₄_nat_three_mod_four hy3]; norm_num
  -- the even part: J(2 | e) = 1 when s ≥ 1
  have hJ2 : J(2 | e) ^ s = 1 := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    · have h8 : 8 ∣ e + 1 := by
        have : 8 ∣ 4 * (2 ^ s * y) := by
          obtain ⟨r, hr⟩ : 2 ∣ 2 ^ s := dvd_pow_self 2 hs.ne'
          exact ⟨r * y, by rw [hr]; ring⟩
        exact dvd_trans this h
      rw [jacobiSym.at_two heo, ZMod.χ₈_nat_eq_if_mod_eight]
      have : e % 8 = 7 := by omega
      simp [this, show e % 2 = 1 by omega]
  push_cast
  rw [jacobiSym.mul_left, jacobiSym.pow_left, hJ2, hJy, one_mul]

/-- The core sign: 4kbxy = x + y + bZ gives J(Z | 4kbx − 1) = −1. -/
theorem jacobi_Z_core {x y b k Z : ℕ} (hx : 0 < x) (_hy : 0 < y) (hb : 0 < b) (hk : 0 < k)
    (h : 4 * k * b * x * y = x + y + b * Z) : J(Z | 4 * k * b * x - 1) = -1 := by
  have hpos : 1 ≤ 4 * k * b * x := by
    have : 1 ≤ k * b * x := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have : 4 * k * b * x = 4 * (k * b * x) := by ring
    omega
  obtain ⟨e, he1⟩ : ∃ e, e + 1 = 4 * k * b * x := ⟨4 * k * b * x - 1, by omega⟩
  rw [show 4 * k * b * x - 1 = e by omega]
  have he3 : e % 4 = 3 := by
    have : 4 ∣ e + 1 := ⟨k * b * x, by rw [he1]; ring⟩
    omega
  have heo : Odd e := Nat.odd_iff.mpr (by omega)
  -- y·e = x + bZ
  have hye : y * e = x + b * Z := by
    have : y * (e + 1) = x + y + b * Z := by rw [he1, ← h]; ring
    rw [Nat.mul_add, Nat.mul_one] at this; linarith
  have hJx : J(x | e) = 1 := jacobi_of_dvd_succ hx ⟨k * b, by rw [he1]; ring⟩
  have hJb : J(b | e) = 1 := jacobi_of_dvd_succ hb ⟨k * x, by rw [he1]; ring⟩
  have hcong : J(((b * Z : ℕ) : ℤ) | e) = J(-(x : ℤ) | e) := by
    apply jac_congr
    have : ((y * e : ℕ) : ℤ) = ((x + b * Z : ℕ) : ℤ) := by rw [hye]
    push_cast at this ⊢
    exact ⟨y, by linarith⟩
  rw [show -(x : ℤ) = -1 * x by ring, jacobiSym.mul_left, jacobiSym.at_neg_one heo,
    ZMod.χ₄_nat_three_mod_four he3, hJx] at hcong
  push_cast at hcong
  rw [jacobiSym.mul_left, hJb, one_mul] at hcong
  rw [hcong]

/-- J(ℓ^t | e) = −1 with ℓ an odd prime and e ≡ 3 (mod 4): t is odd and J(−e | ℓ) = −1. -/
theorem jacobi_neg_of_pow {ℓ t e : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (he3 : e % 4 = 3)
    (h : J(((ℓ ^ t : ℕ) : ℤ) | e) = -1) : Odd t ∧ J(-(e : ℤ) | ℓ) = -1 := by
  have heo : Odd e := Nat.odd_iff.mpr (by omega)
  have hℓo : Odd ℓ := hℓ.odd_of_ne_two hℓ2
  push_cast at h
  rw [jacobiSym.pow_left] at h
  have hJ : J((ℓ : ℤ) | e) = -1 := by
    rcases jacobiSym.trichotomy (ℓ : ℤ) e with h0 | h1 | h1
    · rw [h0] at h
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · norm_num at h
      · rw [zero_pow ht.ne'] at h; norm_num at h
    · simp [h1] at h
    · exact h1
  refine ⟨?_, ?_⟩
  · rw [hJ] at h
    rcases Nat.even_or_odd t with ht | ht
    · rw [ht.neg_one_pow] at h; norm_num at h
    · exact ht
  · rw [show -(e : ℤ) = -1 * e by ring, jacobiSym.mul_left, jacobiSym.at_neg_one hℓo]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hℓo) with h1 | h3
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 heo] at hJ
      rw [hJ, ZMod.χ₄_nat_one_mod_four h1]; norm_num
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four h3 he3] at hJ
      rw [show J((e : ℤ) | ℓ) = 1 by linarith, ZMod.χ₄_nat_three_mod_four h3]; norm_num

/-- (★) divided by μ: 4kbac = a + c + bZ. -/
theorem star_div {τ μ k a b c Z : ℕ} (hμ : 0 < μ)
    (hstar : 4 * μ * k * a * b * c = μ * a + μ * c + a * b + τ * b * c)
    (hZ : a + τ * c = Z * μ) : 4 * k * b * a * c = a + c + b * Z := by
  apply Nat.eq_of_mul_eq_mul_left hμ
  calc μ * (4 * k * b * a * c) = 4 * μ * k * a * b * c := by ring
    _ = μ * a + μ * c + b * (a + τ * c) := by rw [hstar]; ring
    _ = μ * (a + c + b * Z) := by rw [hZ]; ring

/-- For every solution of (★) (any Z), J(Z | 4kab − 1) = −1. -/
theorem star_jacobi_Z {τ μ k a b c Z : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hk : 0 < k)
    (hμ : 0 < μ) (hstar : 4 * μ * k * a * b * c = μ * a + μ * c + a * b + τ * b * c)
    (hZ : a + τ * c = Z * μ) : J(Z | 4 * k * a * b - 1) = -1 := by
  rw [show 4 * k * a * b = 4 * k * b * a by ring]
  exact jacobi_Z_core ha hc hb hk (star_div hμ hstar hZ)

/-- **Only non-residues are exceptional.** Every solution of (★) with Z = ℓ^t, ℓ an odd prime,
ℓ ∤ τ, t ≥ 1, has t odd and J(τ | ℓ) = −1. -/
theorem star_nonres {τ ℓ t μ k a b c : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (ht : 1 ≤ t)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hk : 0 < k) (hμ : 0 < μ)
    (hstar : 4 * μ * k * a * b * c = μ * a + μ * c + a * b + τ * b * c)
    (hZ : a + τ * c = ℓ ^ t * μ) : Odd t ∧ J((τ : ℤ) | ℓ) = -1 := by
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  set Z := ℓ ^ t with hZdef
  have hZ3 : 3 ≤ Z := le_trans hℓ3 (by
    calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ ℓ ^ t := Nat.pow_le_pow_right (by omega) ht)
  have hE := star_div hμ hstar hZ
  -- e = 4kab − 1 and f = 4kbc − 1
  have hJe := jacobi_Z_core (Z := Z) ha hc hb hk hE
  have hJf := jacobi_Z_core (Z := Z) hc ha hb hk (by rw [show 4 * k * b * c * a = 4 * k * b * a * c by ring, hE]; ring)
  have hmod3 : ∀ x, 0 < x → (4 * k * b * x - 1) % 4 = 3 := by
    intro x hx
    have : 1 ≤ k * b * x := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have : 4 * k * b * x = 4 * (k * b * x) := by ring
    omega
  obtain ⟨hodd, hne⟩ := jacobi_neg_of_pow hℓ hℓ2 (hmod3 a ha) (by rw [← hZdef]; exact_mod_cast hJe)
  obtain ⟨-, hnf⟩ := jacobi_neg_of_pow hℓ hℓ2 (hmod3 c hc) (by rw [← hZdef]; exact_mod_cast hJf)
  refine ⟨hodd, ?_⟩
  have hℓZ : ℓ ∣ Z := dvd_pow_self ℓ (by omega)
  have hpos : ∀ x, 0 < x → 1 ≤ 4 * k * b * x := by
    intro x hx
    have : 1 ≤ k * b * x := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have : 4 * k * b * x = 4 * (k * b * x) := by ring
    omega
  by_cases hc' : Z ∣ c
  · by_cases ha' : Z ∣ a
    · -- both divisible: 4kbZ·a'c' = a' + c' + b is impossible
      exfalso
      obtain ⟨a', rfl⟩ := ha'
      obtain ⟨c', rfl⟩ := hc'
      have ha1 : 0 < a' := Nat.pos_of_mul_pos_left ha
      have hc1 : 0 < c' := Nat.pos_of_mul_pos_left hc
      have h2 : Z * (4 * k * b * Z * a' * c') = Z * (a' + c' + b) := by
        calc Z * (4 * k * b * Z * a' * c') = 4 * k * b * (Z * a') * (Z * c') := by ring
          _ = Z * a' + Z * c' + b * Z := hE
          _ = Z * (a' + c' + b) := by ring
      have h3 := Nat.eq_of_mul_eq_mul_left (by omega) h2
      set P := k * b with hP
      set Q := a' * c' with hQ
      have hPb : b ≤ P := Nat.le_mul_of_pos_left b hk
      have hQa : a' ≤ Q := Nat.le_mul_of_pos_right a' hc1
      have hQc : c' ≤ Q := Nat.le_mul_of_pos_left c' ha1
      have hP1 : 1 ≤ P := le_trans hb hPb
      have hQ1 : 1 ≤ Q := le_trans ha1 hQa
      have h4 : 4 * k * b * Z * a' * c' = 4 * (Z * (P * Q)) := by rw [hP, hQ]; ring
      have h5 : 3 * (P * Q) ≤ Z * (P * Q) := Nat.mul_le_mul_right _ hZ3
      have h6 : b ≤ P * Q := le_trans hPb (Nat.le_mul_of_pos_right P hQ1)
      have h7 : Q ≤ P * Q := Nat.le_mul_of_pos_left Q hP1
      omega
    · -- a(τf + 1) = (μ + τb)Z, so ℓ ∣ τf + 1
      set f := 4 * k * b * c - 1 with hf
      have hf1 : f + 1 = 4 * k * b * c := by have := hpos c hc; omega
      have hkey : a * (τ * f + 1) = (μ + τ * b) * Z := by
        have h1 : a * (f + 1) = a + c + b * Z := by rw [hf1, ← hE]; ring
        have h2 : a * (τ * (f + 1)) = τ * a + τ * c + τ * b * Z := by
          rw [show a * (τ * (f + 1)) = τ * (a * (f + 1)) by ring, h1]; ring
        nlinarith [hZ]
      have hdvd : ℓ ∣ τ * f + 1 := by
        by_contra hnd
        have hcop : Nat.Coprime Z (τ * f + 1) :=
          Nat.Coprime.pow_left t ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hnd)
        exact ha' (hcop.dvd_of_dvd_mul_right ⟨μ + τ * b, by rw [hkey]; ring⟩)
      have hc1 : J(((τ * f : ℕ) : ℤ) | ℓ) = J(-1 | ℓ) := by
        apply jac_congr
        obtain ⟨r, hr⟩ := hdvd
        exact ⟨r, by push_cast; have : ((τ * f + 1 : ℕ) : ℤ) = ((ℓ * r : ℕ) : ℤ) := by rw [hr]
                     push_cast at this; linarith⟩
      push_cast at hc1
      rw [jacobiSym.mul_left] at hc1
      rw [show -(f : ℤ) = -1 * f by ring, jacobiSym.mul_left] at hnf
      have hu : J(-1 | ℓ) * J(-1 | ℓ) = 1 := by
        rw [jacobiSym.at_neg_one (hℓ.odd_of_ne_two hℓ2)]
        rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp (hℓ.odd_of_ne_two hℓ2)) with h1 | h3
        · rw [ZMod.χ₄_nat_one_mod_four h1]; norm_num
        · rw [ZMod.χ₄_nat_three_mod_four h3]; norm_num
      linear_combination J((τ : ℤ) | ℓ) * hnf - J(-1 | ℓ) * hc1 - hu
  · -- c(e + τ) = (μ + b)Z, so ℓ ∣ e + τ
    set e := 4 * k * b * a - 1 with he
    have he1 : e + 1 = 4 * k * b * a := by have := hpos a ha; omega
    have hkey : c * (e + τ) = (μ + b) * Z := by
      have h1 : c * (e + 1) = a + c + b * Z := by rw [he1, ← hE]; ring
      nlinarith [hZ]
    have hdvd : ℓ ∣ e + τ := by
      by_contra hnd
      have hcop : Nat.Coprime Z (e + τ) :=
        Nat.Coprime.pow_left t ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hnd)
      exact hc' (hcop.dvd_of_dvd_mul_right ⟨μ + b, by rw [hkey]; ring⟩)
    rw [← hne]
    apply jac_congr
    obtain ⟨r, hr⟩ := hdvd
    have : ((e + τ : ℕ) : ℤ) = ((ℓ * r : ℕ) : ℤ) := by rw [hr]
    push_cast at this
    exact ⟨r, by linarith⟩

/-- `star_nonres` as a statement about squares: τ is not a square mod ℓ. -/
theorem star_not_square {τ ℓ t μ k a b c : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (ht : 1 ≤ t)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hk : 0 < k) (hμ : 0 < μ)
    (hstar : 4 * μ * k * a * b * c = μ * a + μ * c + a * b + τ * b * c)
    (hZ : a + τ * c = ℓ ^ t * μ) : ¬ IsSquare ((τ : ℤ) : ZMod ℓ) := by
  have h := (star_nonres Fact.out hℓ2 ht ha hb hc hk hμ hstar hZ).2
  rw [← jacobiSym.legendreSym.to_jacobiSym] at h
  exact (legendreSym.eq_neg_one_iff ℓ).mp h

/-- If τ is a square mod the odd prime ℓ, (★) has no solution with Z a power ℓ^t, t ≥ 1: the
hypothesis `hstar` of `abL_shape` (`Xi5/TwoHard.lean`), for every such τ and ℓ. -/
theorem star_false_of_sq {τ ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (hsq : IsSquare ((τ : ℤ) : ZMod ℓ)) :
    ∀ a b c k μ Z : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ k → 1 ≤ μ →
      4 * μ * k * a * b * c = μ * a + μ * c + a * b + τ * b * c → a + τ * c = Z * μ →
      ℓ ∣ Z → (∃ t, Z = ℓ ^ t) → False := by
  intro a b c k μ Z ha hb hc hk hμ hstar hZ hℓZ ⟨t, ht⟩
  subst ht
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · simp at hℓZ; exact absurd hℓZ (Fact.out : ℓ.Prime).one_lt.ne'
    · exact h
  exact star_not_square hℓ2 ht1 ha hb hc hk hμ hstar hZ hsq

end Xi5
