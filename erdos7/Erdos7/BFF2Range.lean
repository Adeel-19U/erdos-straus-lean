import Erdos7.BFF1Range
import Erdos7.BFF2Cert

/-!
# BFF conditions I and II over a range (Brief 123)

`bff2Range N = true` certifies, by one kernel computation, that every odd `n < N` is excluded by
Berger–Felzenbaum–Fraenkel's condition I (`ψ(n) < 1`, Acta Arith. 45 (1986)) or condition II (`g(w̄, z̄) < 2` for
the increasing labelling of the primes of `n`, Acta Arith. 48 (1987)), so (`bff1`, `bff2`) no covering with
distinct odd moduli `> 1` has lcm `n`.

The search `go2` is Brief 116's `go` (`BFF1Range.lean`) with the factorisation list `fs` and the current exponent
`s` carried in the state: the range prune is still `gOK` (condition I only; no monotone bound for `g` is used), and
a leaf `n = m · p ^ s` with `ψ(n) ≥ 1` is accepted when `gCheck n` holds for the list `(p, s) :: fs` reversed (primes
in increasing order, so `p₁ = 3` when `3 ∣ n`). The Python mirror `scripts/e7_bff2range.py` counts the calls
(3,775 for `N = 218,243,025`) and the leaves closed by `g` (204, exactly the odd `n` below that bound excluded by II
and not by I, `notes/e7/bff.md` §9).
-/

namespace Erdos7

open Finset

/-- The pruned depth-first search with condition II at the leaves. State: the prefix `fs` (largest prime first),
`(B, C, D) = bcd fs`, `m = lprod fs`, the next candidate prime `p` (odd) and `pk = p ^ s` (`s ≥ 1`). -/
def go2 : ℕ → ℕ → List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _, _, _ => false
  | f + 1, N, fs, B, C, D, m, p, s, pk =>
    gOK N B C D m p || decide (N ≤ m * p) ||
      (if primeB p then
        (if N ≤ m * pk then go2 f N fs B C D m (p + 2) 1 (p + 2)
         else
          (decide (C * (pk - 1 + ((p - 2) * pk + 1)) <
              2 * (B * ((p - 2) * pk + 1)) + (D * ((p - 2) * pk + 1) + (pk - 1) * B)) ||
            gCheck (m * pk) ((p, s) :: fs).reverse) &&
            go2 f N ((p, s) :: fs) (B * ((p - 2) * pk + 1)) (C * (pk - 1 + ((p - 2) * pk + 1)))
              (D * ((p - 2) * pk + 1) + (pk - 1) * B) (m * pk) (p + 2) 1 (p + 2) &&
            go2 f N fs B C D m p (s + 1) (pk * p))
       else go2 f N fs B C D m (p + 2) 1 (p + 2))

theorem go2_sound (N : ℕ) : ∀ f fs B C D m p s pk, go2 f N fs B C D m p s pk = true →
    PrefixOK fs m p → bcd fs = (B, C, D) → 3 ≤ p → p % 2 = 1 → 1 ≤ s → pk = p ^ s →
    ∀ r, 1 < r → (∀ q, q.Prime → q ∣ r → p ≤ q) → m * r < N → (p ∣ r → pk ∣ r) → ExclII (m * r) := by
  intro f
  induction f with
  | zero => intro fs B C D m p s pk h; simp [go2] at h
  | succ f ih =>
    intro fs B C D m p s pk h hfs hbcd hp3 hpo hs1 hpk r hr hrp hN hpr
    have hm0 := hfs.ne_zero
    have moveOn : (∀ q, q.Prime → q ∣ r → q ≠ p) → go2 f N fs B C D m (p + 2) 1 (p + 2) = true →
        ExclII (m * r) := fun hne hgo =>
      ih fs B C D m (p + 2) 1 (p + 2) hgo (hfs.mono (by omega)) hbcd (by omega) (by omega) le_rfl
        (pow_one _).symm r hr (primes_ge_add_two hp3 hpo hrp hne) hN id
    simp only [go2, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (hg | hNp) | h
    · exact Or.inl (psiN_lt_of_gOK hfs hbcd hp3 hg (by omega) hrp hN)
    · exfalso
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show r ≠ 1 by omega)
      have := hrp q hq hqd
      have := Nat.le_of_dvd (by omega) hqd
      have : m * p ≤ m * r := Nat.mul_le_mul_left _ (by omega)
      omega
    · split_ifs at h with hpB hNk
      · refine moveOn (fun q _ hqd hqp => ?_) h
        subst hqp
        have := Nat.le_of_dvd (by omega) (hpr hqd)
        have : m * pk ≤ m * r := Nat.mul_le_mul_left _ this
        omega
      · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hleaf, hchild⟩, hnext⟩ := h
        subst hpk
        have hpp := prime_of_primeB hpB
        by_cases hdiv : p ∣ r ∧ ¬ p ^ s * p ∣ r
        · obtain ⟨r', hr'⟩ := hpr hdiv.1
          have hpr' : ¬ p ∣ r' := fun h' => hdiv.2 (hr' ▸ mul_dvd_mul_left _ h')
          have hfs' := hfs.cons hpp hs1
          have hbcd' : bcd ((p, s) :: fs) = (B * ((p - 2) * p ^ s + 1), C * (p ^ s - 1 + ((p - 2) * p ^ s + 1)),
              D * ((p - 2) * p ^ s + 1) + (p ^ s - 1) * B) := by simp [bcd, hbcd]
          have e : m * r = m * p ^ s * r' := by rw [hr']; ring
          rw [e]
          rcases Nat.lt_or_ge 1 r' with h1 | h1
          · exact ih _ _ _ _ _ _ _ _ hchild hfs' hbcd' (by omega) (by omega) le_rfl (pow_one _).symm r' h1
              (primes_ge_add_two hp3 hpo (fun q hq hqd => hrp q hq (hr' ▸ Dvd.dvd.mul_left hqd _))
                (fun q _ hqd hqp => hpr' (hqp ▸ hqd))) (by rw [← e]; exact hN) id
          · have : r' = 1 := by
              rcases Nat.lt_or_ge r' 1 with h0 | h0
              · have : r' = 0 := by omega
                subst this; simp at hr'; omega
              · omega
            subst this
            rw [mul_one]
            rcases hleaf with hleaf | hleaf
            · exact Or.inl (psiN_lt_of_leaf hfs' (by omega) hbcd' hleaf)
            · exact exclII_of_gCheck hleaf
        · exact ih fs B C D m p (s + 1) (p ^ s * p) hnext hfs hbcd hp3 hpo (by omega) (by ring) r hr hrp hN
            (fun h => by by_contra hc; exact hdiv ⟨h, hc⟩)
      · exact moveOn (fun q hq _ hqp => hpB (hqp ▸ primeB_of_prime hq)) h

/-- The whole range: every odd `n < N` (`go2` started at `m = 1`, `p = 3`, with fuel `N`). -/
def bff2Range (N : ℕ) : Bool := go2 N N [] 1 1 0 1 3 1 3

/-- **If `bff2Range N` passes, every odd `n < N` is excluded by BFF I or II.** -/
theorem exclII_of_bff2Range {N : ℕ} (h : bff2Range N = true) {n : ℕ} (hn : n < N) (hodd : n % 2 = 1) :
    ExclII n := by
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · have := go2_sound N N [] 1 1 0 1 3 1 3 h ⟨by simp, by simp, by simp [lprod]⟩ (by simp [bcd]) le_rfl rfl
      le_rfl rfl n h1 (fun q hq hqd => by
        rcases hq.eq_two_or_odd with h2 | h2
        · subst h2; omega
        · have := hq.two_le; omega) (by omega) id
    simpa using this
  · have : n = 1 := by omega
    subst this
    left
    simp [psiN, psiOf]

/-- **BFF I and II over a range.** If `bff2Range N` passes, no covering with distinct odd moduli `> 1` has
lcm `< N`. -/
theorem odd_covering_lcm_ge_of_bff2Range {N : ℕ} (h : bff2Range N = true) (S : CongSys) (hS : S.Covers)
    (hA : S.Admissible) (hO : S.OddModuli) : N ≤ S.lcmModuli := by
  by_contra hlt
  push Not at hlt
  exact S.not_covers_of_exclII hS hA hO rfl
    (exclII_of_bff2Range h hlt (Nat.odd_iff.mp (S.odd_lcmModuli hO)))

end Erdos7
