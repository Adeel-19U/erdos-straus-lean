import Erdos7.SlabN0

/-!
# BFF I, BFF II and Theorem B over a range (Brief 140)

`go3 L` is Brief 123's `go2` (`BFF2Range.lean`) with one more leaf test: a leaf `n = m · p ^ s` with `ψ(n) ≥ 1`
that `gCheck` (BFF II) does not close is accepted when `n ∈ L`, a list of numbers each certified separately by
Theorem B (`SlabGood n`: no system with distinct moduli `> 1`, all dividing `n`, covers `ℤ`; proved per `n` by
`slabCheck`, `SlabCert.lean`, in the generated files `SlabLeaves*.lean`). So the expensive Theorem B checks live in
separate, chained files, and the range search itself costs about as much as `bff2Range`.

The leaf rule sets are Brief 127's (`notes/e7/beyond-bff-data/pass_2e9.txt`, `pass_2e10.txt` on research-notes):
BFF's own enlargement (`dropBFF p₁`), the template `dropT`, or an explicit rule list (`dropL`).
-/

namespace Erdos7

open Finset

/-- Theorem B's conclusion at `n`. -/
def SlabGood (n : ℕ) : Prop :=
  ∀ S : CongSys, S.Admissible → (∀ i, S.m i ∣ n) → ¬ S.Covers

theorem slabGood_of_check {n : ℕ} {l : List (ℕ × ℕ)} {drop : List ℕ → ℕ} {K : ℕ}
    (h : slabCheck n l drop K = true) : SlabGood n :=
  fun S hA hdiv => not_covers_of_slabCheck h S hA hdiv

/-- Brief 127's template `T`: a support containing `3` but not `5` drops the `3`; a support `{5, q}` with `q ≠ 3`
drops the `5`. -/
def dropT (S : List ℕ) : ℕ :=
  if S.contains 3 && !S.contains 5 && 2 ≤ S.length then 3
  else if S.length == 2 && S.contains 5 && !S.contains 3 then 5 else 0

/-- An explicit rule list: `(support, prime dropped)`. -/
def dropL (R : List (List ℕ × ℕ)) (S : List ℕ) : ℕ :=
  match R.find? (fun r => r.1 == S) with
  | some r => r.2
  | none => 0

/-- Excluded by BFF I, BFF II, or Theorem B. -/
def Excl3 (n : ℕ) : Prop := ExclII n ∨ SlabGood n

/-- The pruned depth-first search with BFF II and a list `L` of Theorem B leaves. -/
def go3 (L : List ℕ) : ℕ → ℕ → List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _, _, _ => false
  | f + 1, N, fs, B, C, D, m, p, s, pk =>
    gOK N B C D m p || decide (N ≤ m * p) ||
      (if primeB p then
        (if N ≤ m * pk then go3 L f N fs B C D m (p + 2) 1 (p + 2)
         else
          (decide (C * (pk - 1 + ((p - 2) * pk + 1)) <
              2 * (B * ((p - 2) * pk + 1)) + (D * ((p - 2) * pk + 1) + (pk - 1) * B)) ||
            gCheck (m * pk) ((p, s) :: fs).reverse || L.contains (m * pk)) &&
            go3 L f N ((p, s) :: fs) (B * ((p - 2) * pk + 1)) (C * (pk - 1 + ((p - 2) * pk + 1)))
              (D * ((p - 2) * pk + 1) + (pk - 1) * B) (m * pk) (p + 2) 1 (p + 2) &&
            go3 L f N fs B C D m p (s + 1) (pk * p))
       else go3 L f N fs B C D m (p + 2) 1 (p + 2))

theorem go3_sound (L : List ℕ) (hL : ∀ n ∈ L, SlabGood n) (N : ℕ) :
    ∀ f fs B C D m p s pk, go3 L f N fs B C D m p s pk = true →
    PrefixOK fs m p → bcd fs = (B, C, D) → 3 ≤ p → p % 2 = 1 → 1 ≤ s → pk = p ^ s →
    ∀ r, 1 < r → (∀ q, q.Prime → q ∣ r → p ≤ q) → m * r < N → (p ∣ r → pk ∣ r) → Excl3 (m * r) := by
  intro f
  induction f with
  | zero => intro fs B C D m p s pk h; simp [go3] at h
  | succ f ih =>
    intro fs B C D m p s pk h hfs hbcd hp3 hpo hs1 hpk r hr hrp hN hpr
    have hm0 := hfs.ne_zero
    have moveOn : (∀ q, q.Prime → q ∣ r → q ≠ p) → go3 L f N fs B C D m (p + 2) 1 (p + 2) = true →
        Excl3 (m * r) := fun hne hgo =>
      ih fs B C D m (p + 2) 1 (p + 2) hgo (hfs.mono (by omega)) hbcd (by omega) (by omega) le_rfl
        (pow_one _).symm r hr (primes_ge_add_two hp3 hpo hrp hne) hN id
    simp only [go3, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (hg | hNp) | h
    · exact Or.inl (Or.inl (psiN_lt_of_gOK hfs hbcd hp3 hg (by omega) hrp hN))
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
            rcases hleaf with (hleaf | hleaf) | hleaf
            · exact Or.inl (Or.inl (psiN_lt_of_leaf hfs' (by omega) hbcd' hleaf))
            · exact Or.inl (exclII_of_gCheck hleaf)
            · exact Or.inr (hL _ (List.elem_iff.mp hleaf))
        · exact ih fs B C D m p (s + 1) (p ^ s * p) hnext hfs hbcd hp3 hpo (by omega) (by ring) r hr hrp hN
            (fun h => by by_contra hc; exact hdiv ⟨h, hc⟩)
      · exact moveOn (fun q hq _ hqp => hpB (hqp ▸ primeB_of_prime hq)) h

/-- The whole range `[1, N)` with Theorem B leaves `L`. -/
def slabRange (L : List ℕ) (N : ℕ) : Bool := go3 L N N [] 1 1 0 1 3 1 3

theorem excl3_of_slabRange {L : List ℕ} (hL : ∀ n ∈ L, SlabGood n) {N : ℕ} (h : slabRange L N = true) {n : ℕ}
    (hn : n < N) (hodd : n % 2 = 1) : Excl3 n := by
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · have := go3_sound L hL N N [] 1 1 0 1 3 1 3 h ⟨by simp, by simp, by simp [lprod]⟩ (by simp [bcd]) le_rfl rfl
      le_rfl rfl n h1 (fun q hq hqd => by
        rcases hq.eq_two_or_odd with h2 | h2
        · subst h2; omega
        · have := hq.two_le; omega) (by omega) id
    simpa using this
  · have : n = 1 := by omega
    subst this
    left; left
    simp [psiN, psiOf]

/-- **BFF I, II and Theorem B over a range.** If `slabRange L N` passes and every `n ∈ L` is `SlabGood`, no
covering with distinct odd moduli `> 1` has lcm `< N`. -/
theorem odd_covering_lcm_ge_of_slabRange {L : List ℕ} (hL : ∀ n ∈ L, SlabGood n) {N : ℕ}
    (h : slabRange L N = true) (S : CongSys) (hS : S.Covers) (hA : S.Admissible) (hO : S.OddModuli) :
    N ≤ S.lcmModuli := by
  by_contra hlt
  push Not at hlt
  rcases excl3_of_slabRange hL h hlt (Nat.odd_iff.mp (S.odd_lcmModuli hO)) with h3 | h3
  · exact S.not_covers_of_exclII hS hA hO rfl h3
  · exact h3 S hA (fun i => S.dvd_lcmModuli i) hS

end Erdos7
