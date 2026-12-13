import Xi5.SharpBound

/-!
# Brief 64's Lemma 1 and Theorem 2 in Lean (brief 67)

`notes/nonsq.md` (Brief 64, branch `research-notes`) studies the (★) equation

  4μk·abc = μa + μc + ab + τbc,  a + τc = μZ,  a, b, c, k, μ ≥ 1

whose values Z make up the Z-list of τ (Brief 46). This file proves:

* **Lemma 1** (`starZL_iff`): Z is a value of (★) for τ ⟺ there are a, c, d ≥ 1 with d ∣ a + c,
  Z ∣ a + τc and 4ac ∣ Z + d. The bijection is μ = (a + τc)/Z, k = (Z + d)/(4ac), b = (a + c)/d,
  and conversely d = 4kac − Z (`starZL_of_div`, `div_of_star`).
* **From a Z-list element to a covering witness** (`star_not_noWitnessAt`,
  `star_not_noWitnessAtInv`), in general: if Z = ℓ^t (ℓ prime, t ≥ 1) has data (a, c, d) as in
  Lemma 1 and ℓ ∤ 4abc (b = (a + c)/d), then ξ_ℓ(τ) lies in the class of the Type II witness
  (2, a, Zb, 4abk − 1) and ξ_ℓ(τ⁻¹) in the class of the Type I witness (1, a, Zb, c), both at
  modulus 4abcZ-ish (4a·Zb, resp. 4a·Zb·c). So ¬`NoWitnessAt ℓ τ` and ¬`NoWitnessAtInv ℓ τ`.
  This is the converse of `hard_of_starFree` for every solution with ℓ ∤ 4abc.
* **Theorem 2** (`nonsq_classA`): every τ with τ ≡ 2, 3 (mod 4), τ ≡ 5 (mod 8) or
  τ ≡ 8, 12 (mod 16) has an odd prime ℓ ≤ 2τ + 1, ℓ ∤ τ, with ℓ in the Z-list of τ (¬`StarFree τ ℓ`)
  and ¬`NoWitnessAt ℓ τ`, ¬`NoWitnessAtInv ℓ τ`. The prime is a factor of τ + 1, 2τ + 1 or τ/2 + 1
  in a class where the character χ₄ = (−1/·), resp. χ₈' = (−2/·), is −1 (`exists_prime_dvd_neg_one`:
  a quadratic character that is −1 at N is −1 at a prime factor of N); the pairs are
  (a, c) = (1, 1), (1, 2), (2, 1) as in the note.

As everywhere in `Xi5`, this is about the covering method (where the (★) obstruction is silent and
a witness class does contain the point), not about the conjecture itself.
-/

namespace Xi5

/-- Z is the value (a + τc)/μ of some solution of (★). Same body as `StarZ` in
`Xi5/ZLists.lean` (Brief 58); a separate name so that the two files can merge. -/
def StarZL (τ Z : ℕ) : Prop :=
  ∃ μ k a b c : ℕ, 1 ≤ μ ∧ 1 ≤ k ∧ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧
    4 * μ * k * a * b * c = μ * a + μ * c + a * b + τ * b * c ∧ a + τ * c = Z * μ

/-! ## Lemma 1 -/

/-- Lemma 1, ⇐: the divisor data (a, c, d) give the solution
(μ, k, a, b, c) = ((a + τc)/Z, (Z + d)/(4ac), a, (a + c)/d, c). -/
theorem star_of_div {τ Z a c d : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (hd : 1 ≤ d) (hdv : d ∣ a + c)
    (hZ : Z ∣ a + τ * c) (h4 : 4 * a * c ∣ Z + d) :
    1 ≤ (a + τ * c) / Z ∧ 1 ≤ (Z + d) / (4 * a * c) ∧ 1 ≤ (a + c) / d ∧
      4 * ((a + τ * c) / Z) * ((Z + d) / (4 * a * c)) * a * ((a + c) / d) * c =
        (a + τ * c) / Z * a + (a + τ * c) / Z * c + a * ((a + c) / d) + τ * ((a + c) / d) * c ∧
      a + τ * c = Z * ((a + τ * c) / Z) := by
  obtain ⟨μ, hμ⟩ := hZ
  obtain ⟨k, hk⟩ := h4
  obtain ⟨b, hb⟩ := hdv
  have hZ0 : Z ≠ 0 := by rintro rfl; simp at hμ; omega
  have hac : 0 < 4 * a * c := by positivity
  have hd0 : d ≠ 0 := by omega
  rw [hμ, hk, hb, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hZ0),
    Nat.mul_div_cancel_left _ hac, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)]
  have hμ1 : 1 ≤ μ := by
    rcases Nat.eq_zero_or_pos μ with h | h
    · subst h; simp at hμ; omega
    · exact h
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hk; omega
    · exact h
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h; simp at hb; omega
    · exact h
  refine ⟨hμ1, hk1, hb1, ?_, rfl⟩
  -- 4μk·abc = μb(4kac) = μb(Z + d) = b·μZ + μ·bd = b(a + τc) + μ(a + c)
  have e1 : 4 * μ * k * a * b * c = μ * b * (4 * a * c * k) := by ring
  rw [e1, ← hk]
  have : μ * b * (Z + d) = b * (Z * μ) + μ * (d * b) := by ring
  rw [this, ← hμ, ← hb]; ring

/-- Lemma 1, ⇐, as membership in the Z-list. -/
theorem starZL_of_div {τ Z a c d : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (hd : 1 ≤ d) (hdv : d ∣ a + c)
    (hZ : Z ∣ a + τ * c) (h4 : 4 * a * c ∣ Z + d) : StarZL τ Z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := star_of_div ha hc hd hdv hZ h4
  exact ⟨_, _, a, _, c, h1, h2, ha, h3, hc, h4, h5⟩

/-- Lemma 1, ⇒: a solution of (★) with a + τc = Zμ gives d = 4kac − Z ≥ 1 with b·d = a + c. -/
theorem div_of_star {τ Z a b c k μ : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (hμ : 1 ≤ μ)
    (hE : 4 * μ * k * a * b * c = μ * a + μ * c + a * b + τ * b * c) (hZ : a + τ * c = Z * μ) :
    Z < 4 * k * a * c ∧ b * (4 * k * a * c - Z) = a + c := by
  -- cancel μ: 4kabc = a + c + bZ
  have key : 4 * k * a * b * c = a + c + b * Z := by
    have : μ * (4 * k * a * b * c) = μ * (a + c + b * Z) := by
      have e : μ * (a + c + b * Z) = μ * a + μ * c + b * (Z * μ) := by ring
      rw [e, ← hZ]; rw [show μ * (4 * k * a * b * c) = 4 * μ * k * a * b * c by ring, hE]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hlt : b * Z < b * (4 * k * a * c) := by
    have : b * (4 * k * a * c) = 4 * k * a * b * c := by ring
    rw [this, key]; omega
  refine ⟨Nat.lt_of_mul_lt_mul_left hlt, ?_⟩
  rw [Nat.mul_sub, show b * (4 * k * a * c) = 4 * k * a * b * c by ring, key]; omega

/-- **Lemma 1** (Brief 64): Z is a value of (★) for τ iff there are a, c, d ≥ 1 with d ∣ a + c,
Z ∣ a + τc and 4ac ∣ Z + d. -/
theorem starZL_iff (τ Z : ℕ) :
    StarZL τ Z ↔ ∃ a c d : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ d ∧ d ∣ a + c ∧ Z ∣ a + τ * c ∧
      4 * a * c ∣ Z + d := by
  constructor
  · rintro ⟨μ, k, a, b, c, hμ, hk, ha, hb, hc, hE, hZ⟩
    obtain ⟨hlt, hbd⟩ := div_of_star ha hc hμ hE hZ
    refine ⟨a, c, 4 * k * a * c - Z, ha, hc, by omega, ⟨b, by rw [← hbd, Nat.mul_comm]⟩,
      ⟨μ, hZ⟩, ⟨k, ?_⟩⟩
    rw [Nat.add_sub_cancel' hlt.le]; ring
  · rintro ⟨a, c, d, ha, hc, hd, hdv, hZ, h4⟩
    exact starZL_of_div ha hc hd hdv hZ h4

/-- A value Z of (★) that is a positive power of ℓ gives ¬`StarFree τ ℓ`. -/
theorem not_starFree_of_starZL {τ ℓ t : ℕ} (ht : 1 ≤ t) (h : StarZL τ (ℓ ^ t)) :
    ¬ StarFree τ ℓ := by
  obtain ⟨μ, k, a, b, c, hμ, hk, ha, hb, hc, hE, hZ⟩ := h
  intro hS
  exact hS a b c k μ (ℓ ^ t) ha hb hc hk hμ hE hZ (dvd_pow_self ℓ (by omega)) ⟨t, rfl⟩

/-! ## From a Z-list element to a covering witness -/

/-- For M = ℓ^t·R with ℓ ∤ R, R > 0: the ℓ-part of M is ℓ^t and the rest is R. -/
theorem split_pow {ℓ t R : ℕ} (hℓ : ℓ.Prime) (hR : 0 < R) (hℓR : ¬ ℓ ∣ R) :
    ℓ ^ (ℓ ^ t * R).factorization ℓ = ℓ ^ t ∧ (ℓ ^ t * R) / ℓ ^ (ℓ ^ t * R).factorization ℓ = R := by
  have hf : (ℓ ^ t * R).factorization ℓ = t := by
    rw [Nat.factorization_mul (pow_ne_zero t hℓ.ne_zero) hR.ne', Finsupp.add_apply,
      Nat.Prime.factorization_pow hℓ, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hℓR, Nat.add_zero]
  rw [hf]
  exact ⟨rfl, Nat.mul_div_cancel_left _ (pow_pos hℓ.pos t)⟩

/-- **The Type II witness at a Z-list element.** Let Z = ℓ^t, b·d = a + c, 4kac = Z + d,
Z ∣ a + τc and ℓ ∤ 4abc. Every n agreeing with ξ_ℓ(τ) modulo M = 4a·(Zb) (n ≡ τ mod Z, n ≡ 1 mod 4ab)
passes `witOK` with the Type II witness (2, a, Zb, 4abk − 1): here c·(4abk − 1) = a + Zb. -/
theorem star_witOK {ℓ τ t a b c d k n : ℕ} (hℓ : ℓ.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hk : 1 ≤ k) (hbd : b * d = a + c) (hkZ : 4 * k * a * c = ℓ ^ t + d)
    (hZ : ℓ ^ t ∣ a + τ * c) (hcop : ¬ ℓ ∣ 4 * a * b * c)
    (hn : AgreesL ℓ τ (4 * a * (ℓ ^ t * b)) n) :
    witOK (n % (4 * a * (ℓ ^ t * b))) (4 * a * (ℓ ^ t * b)) (2, a, ℓ ^ t * b, 4 * a * b * k - 1) =
      true := by
  set Z := ℓ ^ t with hZdef
  have hR : ¬ ℓ ∣ 4 * a * b := fun h => hcop (h.mul_right c)
  have hcℓ : ¬ ℓ ∣ c := fun h => hcop (h.mul_left _)
  have hM : 4 * a * (Z * b) = Z * (4 * a * b) := by ring
  obtain ⟨h1, h2⟩ := split_pow (t := t) hℓ (by positivity) hR
  rw [hM] at hn
  obtain ⟨hnZ, hnR⟩ := hn
  rw [h1] at hnZ; rw [h2] at hnR
  have hk4 : 4 ≤ 4 * a * b * k := by
    have : 1 ≤ a * b * k := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  -- c·e = a + Zb
  have hce : c * (4 * a * b * k - 1) = a + Z * b := by
    rw [Nat.mul_sub, Nat.mul_one]
    have : c * (4 * a * b * k) = b * (Z + d) := by rw [← hkZ]; ring
    have h' : b * (Z + d) = a + Z * b + c := by rw [Nat.mul_add, hbd]; ring
    rw [this, h']; omega
  -- Z ∣ n + e
  have hZd : Z ∣ n + (4 * a * b * k - 1) := by
    have h3 : c * n + a ≡ c * τ + a [MOD Z] := (hnZ.mul_left c).add_right a
    have h4 : Z ∣ c * n + a := (Nat.modEq_zero_iff_dvd).mp
      (h3.trans ((Nat.modEq_zero_iff_dvd).mpr (by rw [Nat.mul_comm c τ, Nat.add_comm]; exact hZ)))
    have h5 : Z ∣ c * (n + (4 * a * b * k - 1)) := by
      rw [Nat.mul_add, hce, ← Nat.add_assoc]; exact h4.add (dvd_mul_right Z b)
    exact (Nat.Coprime.pow_left t ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hcℓ)).dvd_of_dvd_mul_left h5
  -- 4ab ∣ n + e
  have hRd : 4 * a * b ∣ n + (4 * a * b * k - 1) := by
    have h3 : n + (4 * a * b * k - 1) ≡ 1 + (4 * a * b * k - 1) [MOD 4 * a * b] := hnR.add_right _
    refine (Nat.modEq_zero_iff_dvd).mp (h3.trans ?_)
    rw [show 1 + (4 * a * b * k - 1) = 4 * a * b * k by omega]
    exact (Nat.modEq_zero_iff_dvd).mpr (dvd_mul_right _ _)
  have hall : Z * (4 * a * b) ∣ n + (4 * a * b * k - 1) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (Nat.Coprime.pow_left t ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hR)) hZd hRd
  have hZ0 : 0 < Z := pow_pos hℓ.pos t
  simp only [witOK, Wit.modulus, ite_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨⟨⟨by omega, by positivity⟩, by omega⟩, Nat.mod_self _⟩, ?_, ?_⟩
  · rw [← hce]; exact Nat.mul_mod_left _ _
  · rw [Nat.mod_add_mod, hM]; exact Nat.mod_eq_zero_of_dvd hall

/-- **The Type I witness at a Z-list element, for the inverse point.** Same data; every n agreeing
with ξ_ℓ(τ⁻¹) modulo M = 4a·(Zb)·c (τn ≡ 1 mod Z, n ≡ 1 mod 4abc) passes `witOK` with (1, a, Zb, c):
a + Zb + c = b(Z + d) = 4abck. -/
theorem star_witOK_inv {ℓ τ t a b c d k n : ℕ} (hℓ : ℓ.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hbd : b * d = a + c) (hkZ : 4 * k * a * c = ℓ ^ t + d)
    (hZ : ℓ ^ t ∣ a + τ * c) (hcop : ¬ ℓ ∣ 4 * a * b * c)
    (hn : AgreesInvL ℓ τ (4 * a * (ℓ ^ t * b) * c) n) :
    witOK (n % (4 * a * (ℓ ^ t * b) * c)) (4 * a * (ℓ ^ t * b) * c) (1, a, ℓ ^ t * b, c) = true := by
  set Z := ℓ ^ t with hZdef
  have hM : 4 * a * (Z * b) * c = Z * (4 * a * b * c) := by ring
  obtain ⟨h1, h2⟩ := split_pow (t := t) hℓ (by positivity) hcop
  rw [hM] at hn
  obtain ⟨hnZ, hnR⟩ := hn
  rw [h1] at hnZ; rw [h2] at hnR
  -- Z ∣ n·a + c: n(a + τc) = na + c(τn) ≡ na + c
  have hZd : Z ∣ n * (a + Z * b) + c := by
    have h3 : n * a + c * (τ * n) ≡ n * a + c * 1 [MOD Z] := (hnZ.mul_left c).add_left _
    have h4 : Z ∣ n * a + c * (τ * n) := by
      rw [show n * a + c * (τ * n) = n * (a + τ * c) by ring]; exact hZ.mul_left n
    have h5 : Z ∣ n * a + c := by
      rw [← Nat.mul_one c]
      exact (Nat.modEq_zero_iff_dvd).mp (h3.symm.trans ((Nat.modEq_zero_iff_dvd).mpr h4))
    rw [show n * (a + Z * b) + c = (n * a + c) + Z * (n * b) by ring]
    exact h5.add (dvd_mul_right _ _)
  -- 4abc ∣ n(a + Zb) + c: ≡ a + Zb + c = b(Z + d) = 4abck
  have hRd : 4 * a * b * c ∣ n * (a + Z * b) + c := by
    have h3 : n * (a + Z * b) + c ≡ 1 * (a + Z * b) + c [MOD 4 * a * b * c] :=
      (hnR.mul_right _).add_right c
    refine (Nat.modEq_zero_iff_dvd).mp (h3.trans ?_)
    have : 1 * (a + Z * b) + c = 4 * a * b * c * k := by
      have : 4 * a * b * c * k = b * (Z + d) := by rw [← hkZ]; ring
      have h' : b * (Z + d) = a + Z * b + c := by rw [Nat.mul_add, hbd]; ring
      rw [this, h']; ring
    rw [this]; exact (Nat.modEq_zero_iff_dvd).mpr (dvd_mul_right _ _)
  have hall : Z * (4 * a * b * c) ∣ n * (a + Z * b) + c :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (Nat.Coprime.pow_left t ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hcop)) hZd hRd
  simp only [witOK, Wit.modulus]
  simp only [show ((1 : ℕ) = 2) = False from by decide, ite_false, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq]
  have hZ0 : 0 < Z := pow_pos hℓ.pos t
  refine ⟨⟨⟨⟨by omega, by positivity⟩, by omega⟩, Nat.mod_self _⟩, trivial, ?_⟩
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod_of_dvd n (dvd_refl _), ← Nat.mul_mod, ← Nat.add_mod,
    hM]
  exact Nat.mod_eq_zero_of_dvd hall

/-- Every modulus L ≠ 0 has a number agreeing with ξ_ℓ(τ⁻¹) modulo L, when ℓ ∤ τ. -/
theorem nonsq_exists_agreesInvL {ℓ τ L : ℕ} (hℓ : ℓ.Prime) (hτ : ¬ ℓ ∣ τ) (hL : L ≠ 0) :
    ∃ a, AgreesInvL ℓ τ L a := by
  set v := L.factorization ℓ
  have hco : Nat.Coprime (ℓ ^ v) (L / ℓ ^ v) :=
    Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hℓ hL)
  have hτv : Nat.Coprime τ (ℓ ^ v) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hτ).symm
  have hφ : 0 < Nat.totient (ℓ ^ v) := Nat.totient_pos.mpr (pow_pos hℓ.pos v)
  set s := τ ^ (Nat.totient (ℓ ^ v) - 1)
  refine ⟨Nat.chineseRemainder hco s 1, ?_, (Nat.chineseRemainder hco s 1).2.2⟩
  refine (((Nat.chineseRemainder hco s 1).2.1).mul_left τ).trans ?_
  have : τ * s = τ ^ Nat.totient (ℓ ^ v) := by
    rw [← pow_succ']; congr 1; omega
  rw [this]; exact Nat.ModEq.pow_totient hτv

/-- **A Z-list element Z = ℓ^t with ℓ ∤ 4abc puts ξ_ℓ(τ) in a witness class.** -/
theorem star_not_noWitnessAt {ℓ τ t a b c d k : ℕ} (hℓ : ℓ.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hk : 1 ≤ k) (hbd : b * d = a + c) (hkZ : 4 * k * a * c = ℓ ^ t + d)
    (hZ : ℓ ^ t ∣ a + τ * c) (hcop : ¬ ℓ ∣ 4 * a * b * c) : ¬ NoWitnessAt ℓ τ := by
  intro H
  have hM : 0 < 4 * a * (ℓ ^ t * b) := by have := pow_pos hℓ.pos t; positivity
  obtain ⟨n, hn⟩ := exists_agreesL (τ := τ) hℓ hM.ne'
  have := H _ n hM hn (2, a, ℓ ^ t * b, 4 * a * b * k - 1)
  rw [star_witOK hℓ ha hb hk hbd hkZ hZ hcop hn] at this
  exact Bool.noConfusion this

/-- The inverse point ξ_ℓ(τ⁻¹) likewise lies in a witness class. -/
theorem star_not_noWitnessAtInv {ℓ τ t a b c d k : ℕ} (hℓ : ℓ.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hbd : b * d = a + c) (hkZ : 4 * k * a * c = ℓ ^ t + d)
    (hZ : ℓ ^ t ∣ a + τ * c) (hcop : ¬ ℓ ∣ 4 * a * b * c) (hτ : ¬ ℓ ∣ τ) :
    ¬ NoWitnessAtInv ℓ τ := by
  intro H
  have hM : 0 < 4 * a * (ℓ ^ t * b) * c := by have := pow_pos hℓ.pos t; positivity
  obtain ⟨n, hn⟩ := nonsq_exists_agreesInvL hℓ hτ hM.ne'
  have := H _ n hM hn (1, a, ℓ ^ t * b, c)
  rw [star_witOK_inv hℓ ha hb hc hbd hkZ hZ hcop hn] at this
  exact Bool.noConfusion this

/-- The same, stated with a solution of (★): every solution (μ, k, a, b, c) with a + τc = μℓ^t,
t ≥ 1 and ℓ ∤ 4abc puts both ξ_ℓ(τ) and ξ_ℓ(τ⁻¹) in witness classes. (The converse of
`hard_of_starFree`, solution by solution, under ℓ ∤ 4abc.) -/
theorem star_covered {ℓ τ t a b c k μ : ℕ} (hℓ : ℓ.Prime) (ht : 1 ≤ t) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hk : 1 ≤ k) (hμ : 1 ≤ μ)
    (hE : 4 * μ * k * a * b * c = μ * a + μ * c + a * b + τ * b * c)
    (hZ : a + τ * c = ℓ ^ t * μ) (hcop : ¬ ℓ ∣ 4 * a * b * c) :
    ¬ NoWitnessAt ℓ τ ∧ ¬ NoWitnessAtInv ℓ τ := by
  obtain ⟨hlt, hbd⟩ := div_of_star ha hc hμ hE hZ
  have hkZ : 4 * k * a * c = ℓ ^ t + (4 * k * a * c - ℓ ^ t) := by omega
  have hZd : ℓ ^ t ∣ a + τ * c := ⟨μ, hZ⟩
  have hτ : ¬ ℓ ∣ τ := fun h => hcop (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left
    ((Nat.dvd_add_left (h.mul_right c)).mp ((dvd_pow_self ℓ (by omega)).trans hZd)) 4) b) c)
  exact ⟨star_not_noWitnessAt hℓ ha hb hk hbd hkZ hZd hcop,
    star_not_noWitnessAtInv hℓ ha hb hc hbd hkZ hZd hcop hτ⟩

/-! ## Quadratic characters and prime factors -/

/-- A quadratic character (values 0, ±1) that is −1 at N is −1 at some prime factor of N. -/
theorem exists_prime_dvd_neg_one {m : ℕ} (χ : MulChar (ZMod m) ℤ) (hχ : χ.IsQuadratic) :
    ∀ N : ℕ, χ (N : ZMod m) = -1 → ∃ p, p.Prime ∧ p ∣ N ∧ χ (p : ZMod m) = -1 := by
  intro N
  induction N using Nat.recOnMul with
  | zero =>
    intro h
    exfalso
    have h00 := map_mul χ (0 : ZMod m) 0
    rw [mul_zero] at h00
    push_cast at h
    rw [h] at h00
    norm_num at h00
  | one => intro h; simp at h
  | prime p hp => intro h; exact ⟨p, hp, dvd_refl p, h⟩
  | mul a b iha ihb =>
    intro h
    push_cast at h
    rw [map_mul] at h
    rcases hχ (a : ZMod m) with h1 | h1 | h1
    · rw [h1] at h; simp at h
    · rw [h1, one_mul] at h
      obtain ⟨p, hp, hpd, hpχ⟩ := ihb h
      exact ⟨p, hp, hpd.mul_left a, hpχ⟩
    · obtain ⟨p, hp, hpd, hpχ⟩ := iha h1
      exact ⟨p, hp, hpd.mul_right b, hpχ⟩

/-- N ≡ 3 (mod 4) has a prime factor ≡ 3 (mod 4). -/
theorem exists_prime_three_mod_four {N : ℕ} (hN : N % 4 = 3) :
    ∃ p, p.Prime ∧ p ∣ N ∧ p % 4 = 3 := by
  obtain ⟨p, hp, hpd, hχ⟩ := exists_prime_dvd_neg_one ZMod.χ₄ ZMod.isQuadratic_χ₄ N
    (ZMod.χ₄_nat_three_mod_four hN)
  refine ⟨p, hp, hpd, ?_⟩
  rw [ZMod.χ₄_nat_eq_if_mod_four] at hχ
  split_ifs at hχ with h1 h2; omega

/-- N ≡ 5, 7 (mod 8) has a prime factor ≡ 5, 7 (mod 8) (the character (−2/·)). -/
theorem exists_prime_five_seven_mod_eight {N : ℕ} (hN : N % 8 = 5 ∨ N % 8 = 7) :
    ∃ p, p.Prime ∧ p ∣ N ∧ (p % 8 = 5 ∨ p % 8 = 7) := by
  have hN' : ZMod.χ₈' (N : ZMod 8) = -1 := by
    rw [ZMod.χ₈'_nat_eq_if_mod_eight]
    split_ifs with h1 h2 <;> omega
  obtain ⟨p, hp, hpd, hχ⟩ := exists_prime_dvd_neg_one ZMod.χ₈' ZMod.isQuadratic_χ₈' N hN'
  refine ⟨p, hp, hpd, ?_⟩
  rw [ZMod.χ₈'_nat_eq_if_mod_eight] at hχ
  split_ifs at hχ with h1 h2; omega

/-! ## Theorem 2 -/

/-- The conclusion of Theorem 2 for a prime ℓ: odd, ℓ ≤ 2τ + 1, ℓ ∤ τ, ℓ in the Z-list of τ, and
both points ξ_ℓ(τ), ξ_ℓ(τ⁻¹) in witness classes. -/
def ExcCovered (τ ℓ : ℕ) : Prop :=
  ℓ.Prime ∧ ℓ % 2 = 1 ∧ ℓ ≤ 2 * τ + 1 ∧ ¬ ℓ ∣ τ ∧ StarZL τ ℓ ∧ ¬ StarFree τ ℓ ∧
    ¬ NoWitnessAt ℓ τ ∧ ¬ NoWitnessAtInv ℓ τ

/-- Assemble `ExcCovered` from Lemma 1 data with Z = ℓ (t = 1). -/
theorem excCovered_of {τ ℓ a b c d k : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ % 2 = 1) (hle : ℓ ≤ 2 * τ + 1)
    (hτ : ¬ ℓ ∣ τ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hbd : b * d = a + c) (hkZ : 4 * k * a * c = ℓ + d) (hZ : ℓ ∣ a + τ * c)
    (hcop : ¬ ℓ ∣ 4 * a * b * c) : ExcCovered τ ℓ := by
  have hkZ' : 4 * k * a * c = ℓ ^ 1 + d := by rw [pow_one]; exact hkZ
  have hZ' : ℓ ^ 1 ∣ a + τ * c := by rw [pow_one]; exact hZ
  have hS : StarZL τ ℓ := starZL_of_div ha hc hd ⟨b, by rw [← hbd, Nat.mul_comm]⟩ hZ
    ⟨k, by rw [← hkZ]; ring⟩
  refine ⟨hℓ, hodd, hle, hτ, hS, not_starFree_of_starZL (t := 1) le_rfl (by rw [pow_one]; exact hS),
    star_not_noWitnessAt hℓ ha hb hk hbd hkZ' hZ' hcop,
    star_not_noWitnessAtInv hℓ ha hb hc hbd hkZ' hZ' hcop hτ⟩

/-- A prime ℓ ≥ 5 does not divide 24·m for m ∈ {1, 2, 3}: helper for ℓ ∤ 4abc. -/
theorem not_dvd_small {ℓ x : ℕ} (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) (hx : x ∣ 24) : ¬ ℓ ∣ x := by
  intro h
  have h24 : ℓ ∣ 24 := h.trans hx
  have : ℓ ≤ 24 := Nat.le_of_dvd (by norm_num) h24
  interval_cases ℓ <;> revert hℓ h24 <;> decide

/-- Case 1 of Theorem 2: a prime ℓ ≡ 3 (mod 4) dividing τ + 1, pair (a, c) = (1, 1), d = 1, b = 2. -/
theorem excCovered_case1 {τ ℓ : ℕ} (hℓ : ℓ.Prime) (h4 : ℓ % 4 = 3) (hd : ℓ ∣ τ + 1) :
    ExcCovered τ ℓ := by
  have h2 := hℓ.two_le
  have hle : ℓ ≤ τ + 1 := Nat.le_of_dvd (by omega) hd
  refine excCovered_of (a := 1) (b := 2) (c := 1) (d := 1) (k := (ℓ + 1) / 4) hℓ (by omega)
    (by omega) ?_ le_rfl (by norm_num) le_rfl le_rfl (by omega) (by norm_num) (by omega)
    (by rw [Nat.mul_one, Nat.add_comm]; exact hd) ?_
  · intro h; exact absurd ((Nat.dvd_add_right h).mp hd) (Nat.Prime.not_dvd_one hℓ)
  · intro h
    have h8 : ℓ ∣ 2 ^ 3 := by norm_num; exact h
    have := Nat.Prime.dvd_of_dvd_pow hℓ h8
    have := Nat.le_of_dvd (by norm_num) this; omega

/-- Case 2 of Theorem 2: a prime ℓ ≡ 5, 7 (mod 8) dividing 2τ + 1, pair (a, c) = (1, 2). -/
theorem excCovered_case2 {τ ℓ : ℕ} (hℓ : ℓ.Prime) (h8 : ℓ % 8 = 5 ∨ ℓ % 8 = 7)
    (hd : ℓ ∣ 2 * τ + 1) : ExcCovered τ ℓ := by
  have h5 : 5 ≤ ℓ := by have := hℓ.two_le; omega
  have hle : ℓ ≤ 2 * τ + 1 := Nat.le_of_dvd (by omega) hd
  have hτ : ¬ ℓ ∣ τ := by
    intro h
    have : ℓ ∣ 1 := (Nat.dvd_add_right (h.mul_left 2)).mp hd
    exact Nat.Prime.not_dvd_one hℓ this
  have hZ : ℓ ∣ 1 + τ * 2 := by rw [Nat.add_comm, Nat.mul_comm]; exact hd
  rcases h8 with h8 | h8
  · -- d = 3, b = 1, k = (ℓ + 3)/8
    exact excCovered_of (a := 1) (b := 1) (c := 2) (d := 3) (k := (ℓ + 3) / 8) hℓ (by omega) hle
      hτ le_rfl le_rfl (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega) hZ
      (not_dvd_small hℓ h5 (by norm_num))
  · -- d = 1, b = 3, k = (ℓ + 1)/8
    exact excCovered_of (a := 1) (b := 3) (c := 2) (d := 1) (k := (ℓ + 1) / 8) hℓ (by omega) hle
      hτ le_rfl (by norm_num) (by norm_num) le_rfl (by omega) (by norm_num) (by omega) hZ
      (not_dvd_small hℓ h5 (by norm_num))

/-- Case 3 of Theorem 2: a prime ℓ ≡ 5, 7 (mod 8) dividing τ/2 + 1 (τ even), pair (a, c) = (2, 1). -/
theorem excCovered_case3 {τ ℓ : ℕ} (hev : τ % 2 = 0) (hℓ : ℓ.Prime) (h8 : ℓ % 8 = 5 ∨ ℓ % 8 = 7)
    (hd : ℓ ∣ τ / 2 + 1) : ExcCovered τ ℓ := by
  have h5 : 5 ≤ ℓ := by have := hℓ.two_le; omega
  have hle : ℓ ≤ τ / 2 + 1 := Nat.le_of_dvd (by omega) hd
  have hZ : ℓ ∣ 2 + τ * 1 := by
    rw [show 2 + τ * 1 = 2 * (τ / 2 + 1) by omega]; exact hd.mul_left 2
  have hτ : ¬ ℓ ∣ τ := by
    intro h
    have h2 : ℓ ∣ 2 := (Nat.dvd_add_left (by rw [Nat.mul_one]; exact h)).mp hZ
    have := Nat.le_of_dvd (by norm_num) h2; omega
  rcases h8 with h8 | h8
  · exact excCovered_of (a := 2) (b := 1) (c := 1) (d := 3) (k := (ℓ + 3) / 8) hℓ (by omega)
      (by omega) hτ (by norm_num) le_rfl le_rfl (by norm_num) (by omega) (by norm_num) (by omega)
      hZ (not_dvd_small hℓ h5 (by norm_num))
  · exact excCovered_of (a := 2) (b := 3) (c := 1) (d := 1) (k := (ℓ + 1) / 8) hℓ (by omega)
      (by omega) hτ (by norm_num) (by norm_num) le_rfl le_rfl (by omega) (by norm_num) (by omega)
      hZ (not_dvd_small hℓ h5 (by norm_num))

/-- **Theorem 2 (Brief 64), with the covering conclusion.** Every τ with τ ≡ 2, 3 (mod 4),
τ ≡ 5 (mod 8) or τ ≡ 8, 12 (mod 16) has an odd prime ℓ ≤ 2τ + 1, ℓ ∤ τ, that is in the Z-list of
τ (so (★) is not silent at ℓ) and at which both ξ_ℓ(τ) and ξ_ℓ(τ⁻¹) lie in witness classes. -/
theorem nonsq_classA {τ : ℕ}
    (hτ : τ % 4 = 2 ∨ τ % 4 = 3 ∨ τ % 8 = 5 ∨ τ % 16 = 8 ∨ τ % 16 = 12) :
    ∃ ℓ, ExcCovered τ ℓ := by
  rcases hτ with h | h | h | h | h
  · -- τ + 1 ≡ 3 (mod 4)
    obtain ⟨ℓ, hℓ, hd, h4⟩ := exists_prime_three_mod_four (N := τ + 1) (by omega)
    exact ⟨ℓ, excCovered_case1 hℓ h4 hd⟩
  · -- 2τ + 1 ≡ 7 (mod 8)
    obtain ⟨ℓ, hℓ, hd, h8⟩ := exists_prime_five_seven_mod_eight (N := 2 * τ + 1) (by omega)
    exact ⟨ℓ, excCovered_case2 hℓ h8 hd⟩
  · -- τ + 1 = 2·(odd ≡ 3 mod 4)
    obtain ⟨ℓ, hℓ, hd, h4⟩ := exists_prime_three_mod_four (N := (τ + 1) / 2) (by omega)
    exact ⟨ℓ, excCovered_case1 hℓ h4 (hd.trans ⟨2, by omega⟩)⟩
  · obtain ⟨ℓ, hℓ, hd, h8⟩ := exists_prime_five_seven_mod_eight (N := τ / 2 + 1) (by omega)
    exact ⟨ℓ, excCovered_case3 (by omega) hℓ h8 hd⟩
  · obtain ⟨ℓ, hℓ, hd, h8⟩ := exists_prime_five_seven_mod_eight (N := τ / 2 + 1) (by omega)
    exact ⟨ℓ, excCovered_case3 (by omega) hℓ h8 hd⟩

end Xi5
