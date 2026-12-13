import Optimality.CondFamilies

/-!
# Hypothesis (H_e) (Brief 31, `notes/conditional.md` §2.6) in Lean (Brief 56)

**(H_e) with bound function `B`** (`HypHe B`): for every prime `p` in Mordell's six classes mod 840
(all `≡ 1 mod 24`) there is `e` with `0 < e ≤ B p` such that `C(II, e, 1)` or `C(I, e, 1)` holds:
`(p + e)/4`, resp. `(e·p + 1)/4`, is an integer with a divisor `d ≡ −1 (mod e)`. Brief 31's target is
`B p = (log p)^C`; here `B : ℕ → ℕ` is arbitrary, so every explicit bound is an instance.
`HypHe B` is a `Prop` (as `HypH` in `CondFamilies.lean`), not an axiom.

1. `conjecture_of_hypHe`: `HypHe B → ErdosStrausConjecture`, for every `B`. Through Lemma 1 with
   `a = 1` (`exists_witOK_of_condII`, `exists_witOK_of_condI`) and `conjecture_iff_witnesses`.
2. `conjecture_iff_hypHeAny`: with **no** bound on `e` and with `a` free
   (`HypHeAny`: some `e > 0`, `a > 0` with `C(II, e, a)` or `C(I, e, a)`), the statement is
   *equivalent* to the conjecture. Every `witOK` witness is such a condition (`cond_of_witOK`).
   So the bound on `e` (and the restriction to `a = 1`) is the whole content of (H_e).
3. `hypHe_mod4`: for these primes every `e` in a condition is `≡ 3 (mod 4)`, so Brief 52's
   "`e ≡ 3 (mod 4)`" is automatic and is not part of the definition.

Not proved here: that the conjecture implies the **`a = 1`** version with no bound on `e`
(`HypHe1Any`). Only `HypHe1Any → ES` is proved (`conjecture_of_hypHe1Any`).
-/

namespace ErdosStrausOptimality
namespace CondFamilies

/-! ### 1. The hypothesis and the forward direction -/

/-- **Hypothesis (H_e)** with bound function `B`: every prime `p` in Mordell's classes has some
`0 < e ≤ B p` with `C(II, e, 1)` or `C(I, e, 1)`. (Brief 31's target: `B p = (log p)^C`.) -/
def HypHe (B : ℕ → ℕ) : Prop :=
  ∀ p, p.Prime → p % 840 ∈ EXC → ∃ e, 0 < e ∧ e ≤ B p ∧ (CondII e 1 p ∨ CondI e 1 p)

/-- (H_e) with `a = 1` and no bound on `e`. -/
def HypHe1Any : Prop :=
  ∀ p, p.Prime → p % 840 ∈ EXC → ∃ e, 0 < e ∧ (CondII e 1 p ∨ CondI e 1 p)

/-- (H_e) with no bound on `e` and `a` free. -/
def HypHeAny : Prop :=
  ∀ p, p.Prime → p % 840 ∈ EXC → ∃ e a, 0 < e ∧ 0 < a ∧ (CondII e a p ∨ CondI e a p)

/-- A condition `C(T, e, a)` (`e, a > 0`) gives a `witOK` witness. -/
theorem witness_of_cond {n e a : ℕ} (he : 0 < e) (ha : 0 < a) (h : CondII e a n ∨ CondI e a n) :
    ∃ M w, 0 < M ∧ witOK (n % M) M w = true := by
  rcases h with h | h
  · obtain ⟨M, d, hM, hw⟩ := exists_witOK_of_condII he ha h
    exact ⟨M, _, hM, hw⟩
  · obtain ⟨M, d, c, hM, -, hw⟩ := exists_witOK_of_condI ha h
    exact ⟨M, _, hM, hw⟩

theorem hypHe_imp_any {B : ℕ → ℕ} (h : HypHe B) : HypHe1Any := fun p hp hexc => by
  obtain ⟨e, he, -, hc⟩ := h p hp hexc
  exact ⟨e, he, hc⟩

theorem hypHe1Any_imp_any (h : HypHe1Any) : HypHeAny := fun p hp hexc => by
  obtain ⟨e, he, hc⟩ := h p hp hexc
  exact ⟨e, 1, he, Nat.one_pos, hc⟩

/-- `HypHe1Any` is `HypHe B` for some bound function `B`. -/
theorem hypHe1Any_iff_exists_bound : HypHe1Any ↔ ∃ B, HypHe B := by
  classical
  constructor
  · intro h
    refine ⟨fun p => if hp : p.Prime ∧ p % 840 ∈ EXC then (h p hp.1 hp.2).choose else 0, ?_⟩
    intro p hp hexc
    obtain ⟨he, hc⟩ := (h p hp hexc).choose_spec
    exact ⟨_, he, by simp [hp, hexc], hc⟩
  · rintro ⟨B, hB⟩
    exact hypHe_imp_any hB

/-- **(H_e) with no bound, `a` free, implies the conjecture.** -/
theorem conjecture_of_hypHeAny (h : HypHeAny) : ErdosStrausConjecture := by
  rw [conjecture_iff_witnesses]
  intro p hp hexc
  obtain ⟨e, a, he, ha, hc⟩ := h p hp hexc
  exact witness_of_cond he ha hc

/-- **(H_e) ⇒ Erdős–Straus**, for every bound function `B`. -/
theorem conjecture_of_hypHe {B : ℕ → ℕ} (h : HypHe B) : ErdosStrausConjecture :=
  conjecture_of_hypHeAny (hypHe1Any_imp_any (hypHe_imp_any h))

/-- (H_e) with `a = 1` and no bound on `e` implies the conjecture. -/
theorem conjecture_of_hypHe1Any (h : HypHe1Any) : ErdosStrausConjecture :=
  conjecture_of_hypHeAny (hypHe1Any_imp_any h)

/-! ### 2. The converse with no bound: every witness is a condition -/

/-- A kind-1 witness for a prime `p` has `c ∣ a + b`. (If `p ∣ c`, then `4abc' ∣ a + b + c'` with
`c = p c'`, impossible since `0 < a + b + c' < 4abc'`.) -/
theorem typeI_c_dvd {p M a b c : ℕ} (hp : p.Prime) (h : witOK (p % M) M (1, a, b, c) = true) :
    c ∣ a + b := by
  obtain ⟨ha, hb, hc, hd⟩ := typeI_of_witOK h
  have hcp : c ∣ p * (a + b) := by
    have : c ∣ p * (a + b) + c := Nat.dvd_trans ⟨4 * a * b, by ring⟩ hd
    exact (Nat.dvd_add_left (dvd_refl c)).mp this
  by_cases hpc : p ∣ c
  · exfalso
    obtain ⟨c', rfl⟩ := hpc
    have hc' : 0 < c' := Nat.pos_of_mul_pos_left hc
    have h' : p * (4 * a * b * c') ∣ p * (a + b + c') := by
      rw [show p * (4 * a * b * c') = 4 * a * b * (p * c') by ring,
        show p * (a + b + c') = p * (a + b) + p * c' by ring]
      exact hd
    have h'' := Nat.le_of_dvd (by omega) (Nat.dvd_of_mul_dvd_mul_left hp.pos h')
    have h1 : a ≤ a * b * c' := by
      rw [show a * b * c' = a * (b * c') by ring]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hb hc')
    have h2 : b ≤ a * b * c' := by
      rw [show a * b * c' = b * (a * c') by ring]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos ha hc')
    have h3 : c' ≤ a * b * c' := Nat.le_mul_of_pos_left _ (Nat.mul_pos ha hb)
    have h4 : 0 < a * b * c' := by positivity
    have : 4 * a * b * c' = 4 * (a * b * c') := by ring
    omega
  · exact ((Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpc)).dvd_of_dvd_mul_left hcp)

/-- **Every witness is a divisor condition.** For a prime `p`, a `witOK` witness of kind 2,
`(2, a, b, e)`, is `C(II, e, a)` with divisor `b`; one of kind 1, `(1, a, b, c)`, is `C(I, e, a)` with
`e = (a + b)/c` and divisor `b`. -/
theorem cond_of_witOK {p M : ℕ} {w : Wit} (hp : p.Prime) (h : witOK (p % M) M w = true) :
    ∃ e a, 0 < e ∧ 0 < a ∧ (CondII e a p ∨ CondI e a p) := by
  obtain ⟨k, a, b, c⟩ := w
  by_cases hk2 : k = 2
  · subst hk2
    obtain ⟨ha, hb, hdv, h4⟩ := typeII_of_witOK h
    have hc : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · subst h0; rw [Nat.zero_dvd] at hdv; omega
      · exact h0
    obtain ⟨k, hk⟩ := h4
    refine ⟨c, a, hc, ha, Or.inl ⟨⟨a * b * k, by rw [hk]; ring⟩, ?_, b, ?_, hdv⟩⟩
    · rw [hk, show 4 * a * b * k = 4 * (a * b * k) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
      exact ⟨b * k, by ring⟩
    · rw [hk, show 4 * a * b * k = 4 * (a * (b * k)) by ring,
        Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ ha]
      exact ⟨k, rfl⟩
  by_cases hk1 : k = 1
  · subst hk1
    have hcd := typeI_c_dvd hp h
    obtain ⟨e, he⟩ := hcd
    obtain ⟨ha, hb, hc, -⟩ := typeI_of_witOK h
    have hce : c * e = a + b := he.symm
    have he0 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · subst h0; omega
      · exact h0
    obtain ⟨-, -, h4⟩ := typeI_dvd h hce
    obtain ⟨k, hk⟩ := h4
    refine ⟨e, a, he0, ha, Or.inr ⟨⟨a * b * k, by rw [hk]; ring⟩, ?_, b, ?_, ⟨c, by rw [← hce]; ring⟩⟩⟩
    · rw [hk, show 4 * a * b * k = 4 * (a * b * k) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
      exact ⟨b * k, by ring⟩
    · rw [hk, show 4 * a * b * k = 4 * (a * (b * k)) by ring,
        Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ ha]
      exact ⟨k, rfl⟩
  · exfalso
    simp [witOK, hk1, hk2] at h

/-- **With no bound on `e` (and `a` free), (H_e) is equivalent to the conjecture.** So the bound on
`e` is the whole content of (H_e). -/
theorem conjecture_iff_hypHeAny : ErdosStrausConjecture ↔ HypHeAny := by
  refine ⟨fun h p hp hexc => ?_, conjecture_of_hypHeAny⟩
  obtain ⟨M, w, -, hw⟩ := (conjecture_iff_witnesses.mp h) p hp hexc
  exact cond_of_witOK hp hw

/-! ### 3. `e ≡ 3 (mod 4)` is automatic -/

/-- For `n ≡ 1 (mod 4)`, any condition `C(T, e, a)` has `e ≡ 3 (mod 4)`. -/
theorem cond_mod4 {n e a : ℕ} (hn : n % 4 = 1) (h : CondII e a n ∨ CondI e a n) : e % 4 = 3 := by
  rcases h with ⟨h4, -⟩ | ⟨h4, -⟩
  · omega
  · have h4' : (e * n + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
    have : e * n % 4 = e % 4 * (n % 4) % 4 := Nat.mul_mod _ _ _
    rw [hn, Nat.mul_one, Nat.mod_mod] at this
    omega

/-- In (H_e), every admissible `e` is `≡ 3 (mod 4)`. -/
theorem hypHe_mod4 {p e : ℕ} (hexc : p % 840 ∈ EXC) (h : CondII e 1 p ∨ CondI e 1 p) :
    e % 4 = 3 :=
  cond_mod4 (by have := EXC_mod24 hexc; omega) h

end CondFamilies
end ErdosStrausOptimality
