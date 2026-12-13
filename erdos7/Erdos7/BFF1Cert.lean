import Erdos7.BFF1

/-!
# Per-`n` certificates for BFF condition I (Brief 106)

`psiCheck n fs` checks, by kernel computation, that `fs = [(p₁, s₁), …]` is the prime factorisation of `n`
(trial-division primality, distinct primes, exponents `≥ 1`, product `= n`) and that `ψ(n) < 1`, evaluated in
`ℕ` as `C < 2B + D` with `B = ∏ b`, `C = ∏ (a + b)`, `D = ∑ a ∏_{others} b`, `a = p^s - 1`,
`b = (p - 2) p^s + 1` (so `x̄ = a / b`). No divisor sums are needed. `psiN_lt_one_of_psiCheck` turns a passing
check into `ψ(n) < 1`, and with `bff1` (BFF 1986) no covering with distinct moduli `> 1` has lcm `n`.
-/

namespace Erdos7

open Finset

/-! ## Trial-division primality -/

/-- No divisor `m` with `d ≤ m` and `m * m ≤ p` (fuel-bounded; out of fuel means failure). -/
def noDivFrom (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d => if p < d * d then true else (p % d != 0) && noDivFrom p fuel (d + 1)

theorem noDivFrom_spec (p : ℕ) : ∀ fuel d, noDivFrom p fuel d = true →
    ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [noDivFrom] at h
  | succ f ih =>
    intro d h m hdm hmm
    unfold noDivFrom at h
    split_ifs at h with hlt
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hdm with rfl | hlt'
      · intro hd; exact h.1 (Nat.mod_eq_zero_of_dvd hd)
      · exact ih (d + 1) h.2 m hlt' hmm

/-- Trial division up to `√p`. -/
def primeB (p : ℕ) : Bool := 2 ≤ p && noDivFrom p p 2

theorem prime_of_primeB {p : ℕ} (h : primeB p = true) : p.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1, fun m hm hms => noDivFrom_spec p p 2 h.2 m hm ?_⟩
  exact Nat.le_sqrt.mp hms

/-! ## The factorisation from a list -/

/-- `∏ p ^ s` over the list. -/
def lprod (l : List (ℕ × ℕ)) : ℕ := (l.map fun x => x.1 ^ x.2).prod

theorem lprod_ne_zero (l : List (ℕ × ℕ)) (hp : ∀ x ∈ l, x.1.Prime) : lprod l ≠ 0 := by
  induction l with
  | nil => simp [lprod]
  | cons x l ih =>
    simp only [lprod, List.map_cons, List.prod_cons] at ih ⊢
    exact mul_ne_zero (pow_ne_zero _ (hp x (by simp)).ne_zero) (ih fun y hy => hp y (by simp [hy]))

theorem factorization_lprod (l : List (ℕ × ℕ)) (hp : ∀ x ∈ l, x.1.Prime) :
    ∀ q, (lprod l).factorization q = ((l.filter (fun x => x.1 = q)).map Prod.snd).sum := by
  induction l with
  | nil => intro q; simp [lprod]
  | cons x l ih =>
    intro q
    have hx := hp x (by simp)
    have hl : ∀ y ∈ l, y.1.Prime := fun y hy => hp y (by simp [hy])
    have h0 := lprod_ne_zero l hl
    have e : lprod (x :: l) = x.1 ^ x.2 * lprod l := by simp [lprod]
    rw [e, Nat.factorization_mul (pow_ne_zero _ hx.ne_zero) h0, Finsupp.add_apply, hx.factorization_pow, ih hl q]
    by_cases hq : x.1 = q
    · simp [hq, List.filter_cons]
    · simp [hq, List.filter_cons, Finsupp.single_apply]

/-! ## `ψ` in natural numbers -/

/-- `(B, C, D)` for the list. -/
def bcd : List (ℕ × ℕ) → ℕ × ℕ × ℕ
  | [] => (1, 1, 0)
  | x :: l =>
    let r := bcd l
    let a := x.1 ^ x.2 - 1
    let b := (x.1 - 2) * x.1 ^ x.2 + 1
    (r.1 * b, r.2.1 * (a + b), r.2.2 * b + a * r.1)

theorem bcd_spec (X : ℕ → ℚ) : ∀ l : List (ℕ × ℕ), (l.map Prod.fst).Nodup → (∀ x ∈ l, 2 ≤ x.1) →
    (∀ x ∈ l, X x.1 = xbar x.1 x.2) →
    0 < ((bcd l).1 : ℚ) ∧
    (∏ p ∈ (l.map Prod.fst).toFinset, (1 + X p)) * (bcd l).1 = (bcd l).2.1 ∧
    (∑ p ∈ (l.map Prod.fst).toFinset, X p) * (bcd l).1 = (bcd l).2.2 := by
  intro l
  induction l with
  | nil => intros; simp [bcd]
  | cons x l ih =>
    intro hnd h2 hX
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨i0, i1, i2⟩ := ih hnd.2 (fun y hy => h2 y (by simp [hy])) (fun y hy => hX y (by simp [hy]))
    have hp2 := h2 x (by simp)
    have hxX := hX x (by simp)
    have hnot : x.1 ∉ (l.map Prod.fst).toFinset := by simpa using hnd.1
    simp only [List.map_cons, List.toFinset_cons]
    rw [prod_insert hnot, sum_insert hnot]
    have hps : 1 ≤ x.1 ^ x.2 := Nat.one_le_pow _ _ (by omega)
    have hb : (0 : ℚ) < ((x.1 : ℚ) - 2) * (x.1 : ℚ) ^ x.2 + 1 := by
      have : (2 : ℚ) ≤ x.1 := by exact_mod_cast hp2
      have : (0 : ℚ) ≤ (x.1 : ℚ) - 2 := by linarith
      positivity
    have e1 : ((bcd (x :: l)).1 : ℚ) = (bcd l).1 * (((x.1 : ℚ) - 2) * (x.1 : ℚ) ^ x.2 + 1) := by
      simp only [bcd]; push_cast [Nat.cast_sub hp2]; ring
    have e2 : ((bcd (x :: l)).2.1 : ℚ) =
        (bcd l).2.1 * (((x.1 : ℚ) ^ x.2 - 1) + (((x.1 : ℚ) - 2) * (x.1 : ℚ) ^ x.2 + 1)) := by
      simp only [bcd]; push_cast [Nat.cast_sub hp2, Nat.cast_sub hps]; ring
    have e3 : ((bcd (x :: l)).2.2 : ℚ) =
        (bcd l).2.2 * (((x.1 : ℚ) - 2) * (x.1 : ℚ) ^ x.2 + 1) + ((x.1 : ℚ) ^ x.2 - 1) * (bcd l).1 := by
      simp only [bcd]; push_cast [Nat.cast_sub hp2, Nat.cast_sub hps]; ring
    rw [e1, e2, e3, hxX, xbar]
    generalize ((x.1 : ℚ) - 2) * (x.1 : ℚ) ^ x.2 + 1 = b at *
    have hb0 : b ≠ 0 := hb.ne'
    refine ⟨by positivity, ?_, ?_⟩
    · rw [← i1]; field_simp; ring
    · rw [← i2]; field_simp; ring

theorem sum_filter_key (fs : List (ℕ × ℕ)) (hnd : (fs.map Prod.fst).Nodup) :
    ∀ x ∈ fs, ((fs.filter (fun y => y.1 = x.1)).map Prod.snd).sum = x.2 := by
  induction fs with
  | nil => simp
  | cons y l ih =>
    intro x hx
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hx with rfl | hxl
    · have : l.filter (fun z => z.1 = x.1) = [] :=
        List.filter_eq_nil_iff.mpr (fun z hz h => hnd.1 ⟨z, hz, by simpa using h⟩)
      simp [List.filter_cons, this]
    · have hne : ¬ (y.1 = x.1) := fun h => hnd.1 ⟨x, hxl, h.symm⟩
      simp only [List.filter_cons, hne, decide_false]
      exact ih hnd.2 x hxl

/-- The certificate: `fs` is the factorisation of `n` and `ψ(n) < 1`. -/
def psiCheck (n : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  fs.all (fun x => primeB x.1 && decide (1 ≤ x.2)) && decide ((fs.map Prod.fst).Nodup) && lprod fs == n &&
    let r := bcd fs
    decide (r.2.1 < 2 * r.1 + r.2.2)

theorem psiN_lt_one_of_psiCheck {n : ℕ} {fs : List (ℕ × ℕ)} (h : psiCheck n fs = true) : psiN n < 1 := by
  simp only [psiCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hall, hnd⟩, hprod⟩, hlt⟩ := h
  have hp : ∀ x ∈ fs, x.1.Prime := fun x hx => prime_of_primeB (hall x hx).1
  have hs : ∀ x ∈ fs, 1 ≤ x.2 := fun x hx => (hall x hx).2
  subst hprod
  have hfac := factorization_lprod fs hp
  -- the exponent of each listed prime
  have hexp : ∀ x ∈ fs, (lprod fs).factorization x.1 = x.2 := by
    intro x hx
    rw [hfac]; exact sum_filter_key fs hnd x hx
  have hPF : (lprod fs).primeFactors = (fs.map Prod.fst).toFinset := by
    ext q
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, List.mem_toFinset, List.mem_map]
    constructor
    · intro hq
      by_contra hc
      apply hq
      rw [hfac, List.filter_eq_nil_iff.mpr (fun z hz h => hc ⟨z, hz, by simpa using h⟩)]
      rfl
    · rintro ⟨x, hx, rfl⟩
      rw [hexp x hx]; have := hs x hx; omega
  obtain ⟨hB, hC, hD⟩ := bcd_spec (fun p => xbar p ((lprod fs).factorization p)) fs hnd
    (fun x hx => (hp x hx).two_le) (fun x hx => by simp only [hexp x hx])
  unfold psiN psiOf
  rw [hPF]
  have hlt' : ((bcd fs).2.1 : ℚ) < 2 * (bcd fs).1 + (bcd fs).2.2 := by exact_mod_cast hlt
  rw [← hC, ← hD] at hlt'
  nlinarith

end Erdos7

namespace Erdos7

/-- **No covering with distinct moduli `> 1` has lcm `n`** when a `psiCheck` certificate passes (BFF 1986). -/
theorem CongSys.not_covers_of_psiCheck (S : CongSys) (hA : S.Admissible) {n : ℕ} (hn : S.lcmModuli = n)
    {fs : List (ℕ × ℕ)} (h : psiCheck n fs = true) : ¬ S.Covers :=
  not_covers_of_psiN_lt S hA hn (psiN_lt_one_of_psiCheck h)

theorem psiCheck_945 : psiCheck 945 [(3, 3), (5, 1), (7, 1)] = true := by decide +kernel

/-- `ψ(4729725) ≈ 0.9912 < 1`, so no covering with distinct moduli `> 1` has lcm `4,729,725 = 3³5²7²·11·13`. -/
theorem psiCheck_4729725 : psiCheck 4729725 [(3, 3), (5, 2), (7, 2), (11, 1), (13, 1)] = true := by
  decide +kernel

theorem not_covers_lcm_4729725 (S : CongSys) (hA : S.Admissible) (hn : S.lcmModuli = 4729725) : ¬ S.Covers :=
  S.not_covers_of_psiCheck hA hn psiCheck_4729725

end Erdos7
