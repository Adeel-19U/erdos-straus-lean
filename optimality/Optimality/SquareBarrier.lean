import Optimality.CondFamilies

/-!
# The square barrier (Brief 125): no square has a Type I or Type II witness

The main filter of `claude/CORE.md`: every square `n = s²` has **no** Type II datum and **no** Type I
datum in the divisor form used throughout the project (`CondII`, `CondI`, kind-2 and kind-1 `witOK`
witnesses with `c·e = a + b`). Odd squares prime to 210 lie in Mordell's six classes mod 840 (`EXC`),
so any argument that Erdős–Straus holds for primes in those classes via Type I/II data must use the
primality of `p` at main-term size: the same local data are present at `s²`, where no witness exists.

This is Elsholtz–Tao, *Counting the number of solutions to the Erdős–Straus equation on unit
fractions* (J. Aust. Math. Soc. 2013), Proposition 1.6, in the project's parametric form.

1. **Type II** (`typeII_square`): for all `s` and positive `a, b`, if `e ∣ a + b` then
   `¬ 4ab ∣ s² + e`. One-step proof (Brief 119, second run): with `a + b = ef`, `s² + e = 4abc`,
   `(4acf − 1)(4bcf − 1) = c(2fs)² + 1`, so `−c` is a square mod `M = 4acf − 1` and `J(−c | M) = 1`,
   while `J(−c | M) = −1` for every `M ≡ −1 (mod 4c)` (`jacobi_neg_of_succ_eq`). No coprimality or
   descent is needed, and `s` may be even.
2. **Type I** (`typeI_square`): for all `s` and positive `a, b`, if `e ∣ a + b` then
   `¬ 4ab ∣ e·s² + 1`. Proof: `s` is odd and `e ≡ 3 (mod 4)`; every `x ∣ e s² + 1` with `4x ∣ e s² + 1`
   has `J(x | e) = 1` (reciprocity: `J(x' | e) = J(−e | x') = J((es)² | x') = 1` for the odd part,
   and `e ≡ 7 (mod 8)` when `x` is even). But `b ≡ −a (mod e)` gives `J(b | e) = −J(a | e)`.
3. **Corollaries**: `noWitnessWith_square` (no `witOK` witness of either kind using any `e`, at any
   modulus), `not_condII_square`, `not_condI_square`, and `square_wall`: an odd square prime to 210 is
   in `EXC` mod 840 and has no such witness.

By contrast, every hard prime `p < 10¹²` does have a witness: **computed** (the project's
verification to 10¹², not formalised here). `witOK_nine` records that a *general* kind-1 witness
(`c ∤ a + b`) can exist at a square (`9`), so the statements are about the `e`-form data only.
-/

namespace ErdosStrausOptimality
namespace SquareBarrier

open CondFamilies

/-! ### Jacobi symbol lemmas -/

/-- `J(−c | M) = −1` whenever `M + 1 = 4cm` with `c, m > 0`. -/
theorem jacobi_neg_of_succ_eq {c m M : ℕ} (hc : 0 < c) (hm : 0 < m) (hM : M + 1 = 4 * c * m) :
    jacobiSym (-(c : ℤ)) M = -1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hMe : M = 4 * c * k + (4 * c - 1) := by
    have : 4 * c * (k + 1) = 4 * c * k + 4 * c := by ring
    omega
  have hodd : Odd M := ⟨2 * c * k + 2 * c - 1, by
    have : 4 * c * k = 2 * (2 * c * k) := by ring
    omega⟩
  rw [jacobiSym.mod_right _ hodd]
  have hna : (-(c : ℤ)).natAbs = c := by simp
  have hmod : M % (4 * c) = 4 * c - 1 := by
    rw [hMe, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  rw [hna, hmod]
  set N := 4 * c - 1 with hN
  have hN3 : N % 4 = 3 := by omega
  have hNo : Odd N := ⟨2 * c - 1, by omega⟩
  have hNz : ((N : ℕ) : ℤ) = 4 * c - 1 := by rw [hN]; push_cast [show 1 ≤ 4 * c by omega]; ring
  have h1 : jacobiSym (4 * (-(c : ℤ))) N = jacobiSym (-1) N := by
    have hd : (N : ℤ) ∣ (-1) - 4 * (-(c : ℤ)) := ⟨1, by rw [hNz]; ring⟩
    exact jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr hd)
  have h4 : jacobiSym 4 N = 1 := by
    have h := jacobiSym.sq_one' (a := 2) (b := N) (by
      show Int.gcd ((2 : ℕ) : ℤ) (N : ℤ) = 1
      rw [Int.gcd_natCast_natCast]
      exact Nat.coprime_two_left.mpr hNo)
    simpa using h
  rw [jacobiSym.mul_left, h4, one_mul, jacobiSym.at_neg_one hNo,
    ZMod.χ₄_nat_three_mod_four hN3] at h1
  exact h1

/-! ### Type II -/

/-- **Type II square barrier** (Elsholtz–Tao 2013, Prop. 1.6; one-step proof of Brief 119, second
run). For every `s` and positive `a, b`: if `e ∣ a + b` then `4ab ∤ s² + e`. -/
theorem typeII_square {s a b e : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : e ∣ a + b) :
    ¬ 4 * a * b ∣ s ^ 2 + e := by
  rintro ⟨c, hc⟩
  obtain ⟨f, hf⟩ := hab
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h; omega
    · exact h
  have hf0 : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · subst h; omega
    · exact h
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; omega
    · exact h
  have hpos : 1 ≤ 4 * a * c * f := by
    have : 0 < 4 * a * c * f := by positivity
    omega
  have hposb : 1 ≤ 4 * b * c * f := by
    have : 0 < 4 * b * c * f := by positivity
    omega
  set M := 4 * a * c * f - 1 with hMdef
  -- the key identity (4acf − 1)(4bcf − 1) = c(2fs)² + 1
  have key : (M : ℤ) ∣ -(c : ℤ) * (2 * f * s) ^ 2 - 1 := by
    refine ⟨-((4 * b * c * f : ℕ) - 1 : ℤ), ?_⟩
    have hM' : (M : ℤ) = 4 * a * c * f - 1 := by rw [hMdef]; push_cast [hpos]; ring
    have hc' : (s : ℤ) ^ 2 + e = 4 * a * b * c := by exact_mod_cast hc
    have hf' : (a : ℤ) + b = e * f := by exact_mod_cast hf
    rw [hM']; push_cast
    linear_combination (-4 * (c : ℤ) * f ^ 2) * hc' + (-4 * (c : ℤ) * f) * hf'
  have hJ : jacobiSym (-(c : ℤ)) M = -1 :=
    jacobi_neg_of_succ_eq hc0 (m := a * f) (by positivity) (by rw [hMdef]; rw [Nat.sub_add_cancel hpos]; ring)
  have hsq : jacobiSym (-(c : ℤ) * (2 * f * s) ^ 2) M = 1 := by
    have h1 : (1 : ℤ) ≡ -(c : ℤ) * (2 * f * s) ^ 2 [ZMOD M] := Int.modEq_iff_dvd.mpr key
    exact (jacobiSym.mod_left' h1.symm).trans (jacobiSym.one_left M)
  rw [jacobiSym.mul_left, hJ, jacobiSym.pow_left] at hsq
  nlinarith [sq_nonneg (jacobiSym (2 * f * s) M)]

/-! ### Type I -/

/-- Reciprocity in the form used here: for `e ≡ 3 (mod 4)` and odd `x`, `J(x | e) = J(−e | x)`. -/
theorem jacobi_recip_three {e x : ℕ} (he : e % 4 = 3) (hx : Odd x) :
    jacobiSym x e = jacobiSym (-(e : ℤ)) x := by
  rw [jacobiSym.neg _ hx]
  have heo : Odd e := Nat.odd_iff.mpr (by omega)
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hx) with h1 | h3
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 heo, ZMod.χ₄_nat_one_mod_four h1, one_mul]
  · rw [jacobiSym.quadratic_reciprocity_three_mod_four h3 he, ZMod.χ₄_nat_three_mod_four h3]
    ring

/-- For `e ≡ 3 (mod 4)` and `x ∣ e s² + 1` (with `e ≡ 7 (mod 8)` if `x` is even), `J(x | e) = 1`. -/
theorem jacobi_eq_one_of_dvd {s e x : ℕ} (he : e % 4 = 3) (h8 : 2 ∣ x → e % 8 = 7) (hx : 0 < x)
    (hdiv : x ∣ e * s ^ 2 + 1) : jacobiSym x e = 1 := by
  have heo : Odd e := Nat.odd_iff.mpr (by omega)
  obtain ⟨k, y, hy, hxy⟩ := Nat.exists_eq_two_pow_mul_odd hx.ne'
  rw [hxy]; push_cast
  rw [jacobiSym.mul_left, jacobiSym.pow_left]
  have h2 : jacobiSym 2 e ^ k = 1 := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk, pow_zero]
    · have he8 : e % 8 = 7 := h8 (by
        rw [hxy]; exact Dvd.dvd.mul_right (dvd_pow_self 2 hk.ne') _)
      rw [jacobiSym.at_two heo, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [show e % 2 = 1 by omega, he8]
  have hyd : y ∣ e * s ^ 2 + 1 := Nat.dvd_trans (Dvd.intro_left _ hxy.symm) hdiv
  have hcop : Nat.Coprime (e * s) y := by
    have h : Nat.Coprime (e * s ^ 2 + 1) (e * s) := by
      have : e * s ^ 2 + 1 = 1 + (e * s) * s := by ring
      rw [this, Nat.coprime_add_mul_left_left]; exact Nat.coprime_one_left _
    exact (Nat.Coprime.coprime_dvd_left hyd h).symm
  have hy1 : jacobiSym y e = 1 := by
    rw [jacobi_recip_three he hy]
    have hd : (y : ℤ) ∣ ((e : ℤ) * s) ^ 2 - (-(e : ℤ)) := by
      obtain ⟨t, ht⟩ := hyd
      exact ⟨e * t, by
        have : ((e * s ^ 2 + 1 : ℕ) : ℤ) = ((y * t : ℕ) : ℤ) := by rw [ht]
        push_cast at this
        linear_combination (e : ℤ) * this⟩
    rw [jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr hd)]
    apply jacobiSym.sq_one'
    show Int.gcd ((e * s : ℕ) : ℤ) (y : ℤ) = 1
    rw [Int.gcd_natCast_natCast]; exact hcop
  rw [h2, hy1, one_mul]

/-- **Type I square barrier** (Elsholtz–Tao 2013, Prop. 1.6; Brief 119 run 1, here without
descent). For every `s` and positive `a, b`: if `e ∣ a + b` then `4ab ∤ e s² + 1`. -/
theorem typeI_square {s a b e : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : e ∣ a + b) :
    ¬ 4 * a * b ∣ e * s ^ 2 + 1 := by
  intro h
  have h4 : 4 ∣ e * s ^ 2 + 1 := Nat.dvd_trans ⟨a * b, by ring⟩ h
  -- `s` is odd and `s² ≡ 1 (mod 8)`
  have hs8 : s ^ 2 % 8 = 1 := by
    have hs : s % 2 = 1 := by
      rcases Nat.even_or_odd s with ⟨t, rfl⟩ | hs
      · have : e * (t + t) ^ 2 + 1 = 4 * (e * t ^ 2) + 1 := by ring
        rw [this] at h4; omega
      · exact Nat.odd_iff.mp hs
    rw [Nat.pow_mod]
    have : s % 8 < 8 := Nat.mod_lt _ (by norm_num)
    interval_cases h' : s % 8 <;> omega
  have hes : (e * s ^ 2) % 8 = e % 8 := by rw [Nat.mul_mod, hs8, Nat.mul_one, Nat.mod_mod]
  have he3 : e % 4 = 3 := by omega
  have h8 : ∀ x, x ∣ a * b → 2 ∣ x → e % 8 = 7 := by
    intro x hx h2
    have : 8 ∣ e * s ^ 2 + 1 := by
      refine Nat.dvd_trans ?_ h
      rw [mul_assoc]; exact Nat.mul_dvd_mul_left 4 (Nat.dvd_trans h2 hx)
    omega
  have hA : jacobiSym a e = 1 :=
    jacobi_eq_one_of_dvd he3 (h8 a ⟨b, rfl⟩) ha (Nat.dvd_trans ⟨4 * b, by ring⟩ h)
  have hB : jacobiSym b e = 1 :=
    jacobi_eq_one_of_dvd he3 (h8 b ⟨a, by ring⟩) hb (Nat.dvd_trans ⟨4 * a, by ring⟩ h)
  have heo : Odd e := Nat.odd_iff.mpr (by omega)
  have hneg : jacobiSym b e = jacobiSym (-(a : ℤ)) e := by
    apply jacobiSym.mod_left'
    obtain ⟨f, hf⟩ := hab
    have hd : (e : ℤ) ∣ -(a : ℤ) - b := ⟨-f, by
      have : ((a + b : ℕ) : ℤ) = ((e * f : ℕ) : ℤ) := by rw [hf]
      push_cast at this; linear_combination -this⟩
    exact Int.modEq_iff_dvd.mpr hd
  rw [jacobiSym.neg _ heo, ZMod.χ₄_nat_three_mod_four he3, hA, hB] at hneg
  norm_num at hneg

/-! ### Corollaries: witnesses, conditions, and the square wall -/

/-- **No square has a witness of either kind** using any `e`, at any modulus: no kind-2 `witOK`
witness `(2, a, b, e)` and no kind-1 witness `(1, a, b, c)` with `c·e = a + b`. -/
theorem noWitnessWith_square (s e : ℕ) : NoWitnessWith (s ^ 2) e := by
  refine ⟨fun M a b h => ?_, fun M a b c hce h => ?_⟩
  · obtain ⟨ha, hb, hab, hd⟩ := typeII_of_witOK h
    exact typeII_square ha hb hab hd
  · obtain ⟨ha, hb, hd⟩ := typeI_dvd h hce
    exact typeI_square ha hb ⟨c, by rw [← hce, mul_comm]⟩ hd

/-- No square satisfies a Type II divisor condition `C(II, e, a)`. -/
theorem not_condII_square {s e a : ℕ} (he : 0 < e) (ha : 0 < a) : ¬ CondII e a (s ^ 2) := by
  intro h
  obtain ⟨M, d, -, hw⟩ := exists_witOK_of_condII he ha h
  exact (noWitnessWith_square s e).1 M a d hw

/-- No square satisfies a Type I divisor condition `C(I, e, a)`. -/
theorem not_condI_square {s e a : ℕ} (ha : 0 < a) : ¬ CondI e a (s ^ 2) := by
  intro h
  obtain ⟨M, d, c, -, hce, hw⟩ := exists_witOK_of_condI ha h
  exact (noWitnessWith_square s e).2 M a d c hce hw

/-- The restriction `c·e = a + b` matters: `9 = 3²` has the general kind-1 witness `(1, 1, 4, 3)`
(`48 ∣ 9·5 + 3`), with `3 ∤ 1 + 4`. Such imprimitive witnesses are not Type I data. -/
theorem witOK_nine : witOK 9 48 (1, 1, 4, 3) = true := by decide

/-- Odd squares prime to 210 lie in Mordell's classes: `s² mod 840 ∈ EXC`. Checked on the 840
residues by `decide`. -/
theorem sq_mod_840_mem_EXC {s : ℕ} (hs : Nat.Coprime s 210) : s ^ 2 % 840 ∈ EXC := by
  have key : ∀ r < 840, Nat.gcd r 210 = 1 → r * r % 840 ∈ EXC := by decide +kernel
  have hg : ∀ m, Nat.gcd (m % 210) 210 = Nat.gcd m 210 := fun m =>
    (Nat.gcd_rec 210 m).symm.trans (Nat.gcd_comm 210 m)
  have hr : Nat.gcd (s % 840) 210 = 1 := by
    rw [← hg, Nat.mod_mod_of_dvd s (by norm_num : 210 ∣ 840), hg]; exact hs
  have := key (s % 840) (Nat.mod_lt _ (by norm_num)) hr
  rwa [← Nat.mul_mod, ← sq] at this

/-- **The square wall.** An odd square `n = s²` with `gcd(s, 210) = 1` lies in Mordell's classes
mod 840, and has no Type I/II witness using any `e` (Elsholtz–Tao 2013, Prop. 1.6). So the residue
classes of the hard primes carry no witness by themselves: any proof for primes via Type I/II data
must use the primality of `p`. (Every hard prime `< 10¹²` has a witness: computed, not formalised.) -/
theorem square_wall {s : ℕ} (hs : Nat.Coprime s 210) :
    s ^ 2 % 840 ∈ EXC ∧ ∀ e, NoWitnessWith (s ^ 2) e :=
  ⟨sq_mod_840_mem_EXC hs, noWitnessWith_square s⟩

end SquareBarrier
end ErdosStrausOptimality
