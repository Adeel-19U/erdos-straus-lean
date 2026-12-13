import Xi5.NonSq

/-!
# Brief 68's Lemma A, the eleven full residues, Theorem 4 and Corollary 5 in Lean (brief 74)

`notes/nonsq-b.md` (Brief 68, branch `research-notes`) extends Theorem 2 of `notes/nonsq.md`
(in Lean as `nonsq_classA`, `Xi5/NonSq.lean`) towards class B (τ ≡ 1 (mod 8), 4 (mod 16), 0 (mod 16)).
This file proves:

* **Lemma A** (`lemmaA`, `lemmaA_inv`): let a, b, k ≥ 1, j + 1 = 4abk, ℓ an odd prime with ℓ ∤ 4ab,
  c·j = bℓ + a and b ∣ a + c. If ℓ ∣ τ + j, then ℓ ∤ τ, ℓ is in the Z-list of τ and both ξ_ℓ(τ) and
  ξ_ℓ(τ⁻¹) lie in witness classes (`ExcCov τ ℓ`). The same holds if ℓ ∣ jτ + 1 (the symmetry
  a ↔ c of Lemma 1).
* **The eleven full residues** (`full_one`, `full_two`, `full_half`, `full_four`, `full_four_inv`,
  `full_three`, `full_three_inv`, `full_seven`, `full_seven_inv`, `full_fifteen`, `full_fifteen_inv`):
  for r = p/q ∈ {1, 2, 1/2, 4, 1/4, 3, 1/3, 7, 1/7, 15, 1/15}, every odd prime ℓ with (−pq/ℓ) = −1 and
  ℓ ∣ qτ + p satisfies `ExcCov τ ℓ`. The condition (−pq/ℓ) = −1 is written as the explicit residue
  classes: ℓ ≡ 3 (mod 4) for pq = 1, 4; ℓ ≡ 5, 7 (mod 8) for pq = 2; ℓ ≡ 2 (mod 3) for pq = 3;
  ℓ ≡ 3, 5, 6 (mod 7) for pq = 7; ℓ ≡ 7, 11, 13, 14 (mod 15) for pq = 15 (quadratic reciprocity,
  not formalised here; the Lean statements use the classes).
* **Theorem 4** (`thm4_*`): for each of the eleven forms N = qτ + p, every divisor m of N in the
  non-residue classes of the corresponding modulus (6 for pq = 3, i.e. m odd and m ≡ 2 (mod 3); 4, 8,
  7, 15 otherwise) has a prime factor ℓ with `ExcCov τ ℓ`. The note's N* (N without the primes of
  2pq) with (−pq/N*) = −1 is one such m. The engine is `exists_prime_dvd_mem`: a set of residues
  whose complement is closed under multiplication and contains 1 is met by a prime factor of every
  N ≠ 0 it contains.
* **Corollary 5** (`cor5_classB`; `cor5_seven`, `cor5_fifteen` for every τ): every class-B τ with
  τ ≡ 2 (mod 3), or (τ/7) = −1, or (τ/15) = −1, or τ ≡ 20 (mod 32) has an odd prime ℓ ≤ τ + 15 with
  `ExcCov τ ℓ` (via `star_covered`'s witnesses). The Legendre/Jacobi conditions are again the explicit
  classes τ ≡ 3, 5, 6 (mod 7) and τ ≡ 7, 11, 13, 14 (mod 15).

As everywhere in `Xi5`, this is about the covering method, not about the conjecture itself.
-/

namespace Xi5

/-- ℓ is an odd prime not dividing τ, in the Z-list of τ (so (★) is not silent at ℓ), and both
ξ_ℓ(τ) and ξ_ℓ(τ⁻¹) lie in witness classes. `ExcCovered` (`Xi5/NonSq.lean`) without its size bound. -/
def ExcCov (τ ℓ : ℕ) : Prop :=
  ℓ.Prime ∧ ℓ % 2 = 1 ∧ ¬ ℓ ∣ τ ∧ StarZL τ ℓ ∧ ¬ StarFree τ ℓ ∧
    ¬ NoWitnessAt ℓ τ ∧ ¬ NoWitnessAtInv ℓ τ

theorem ExcCovered.excCov {τ ℓ : ℕ} (h : ExcCovered τ ℓ) : ExcCov τ ℓ :=
  ⟨h.1, h.2.1, h.2.2.2⟩

/-- Assemble `ExcCov` from Lemma 1 data with Z = ℓ. -/
theorem excCov_of {τ ℓ a b c d k : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ % 2 = 1)
    (hτ : ¬ ℓ ∣ τ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hbd : b * d = a + c) (hkZ : 4 * k * a * c = ℓ + d) (hZ : ℓ ∣ a + τ * c)
    (hcop : ¬ ℓ ∣ 4 * a * b * c) : ExcCov τ ℓ := by
  have hkZ' : 4 * k * a * c = ℓ ^ 1 + d := by rw [pow_one]; exact hkZ
  have hZ' : ℓ ^ 1 ∣ a + τ * c := by rw [pow_one]; exact hZ
  have hS : StarZL τ ℓ := starZL_of_div ha hc hd ⟨b, by rw [← hbd, Nat.mul_comm]⟩ hZ
    ⟨k, by rw [← hkZ]; ring⟩
  exact ⟨hℓ, hodd, hτ, hS, not_starFree_of_starZL (t := 1) le_rfl (by rw [pow_one]; exact hS),
    star_not_noWitnessAt hℓ ha hb hk hbd hkZ' hZ' hcop,
    star_not_noWitnessAtInv hℓ ha hb hc hbd hkZ' hZ' hcop hτ⟩

/-! ## Lemma A -/

/-- The arithmetic of Lemma A: c ≥ 1, d = (a + c)/b satisfies b·d = a + c, 4kac = ℓ + d, d ≥ 1,
and ℓ ∤ c. -/
theorem lemmaA_data {ℓ a b c k j : ℕ} (hb : 1 ≤ b) (hj : j + 1 = 4 * a * b * k)
    (hc : c * j = b * ℓ + a) (hbc : b ∣ a + c) (ha : 1 ≤ a) (hℓa : ¬ ℓ ∣ a) :
    1 ≤ c ∧ b * ((a + c) / b) = a + c ∧ 4 * k * a * c = ℓ + (a + c) / b ∧
      1 ≤ (a + c) / b ∧ ¬ ℓ ∣ c := by
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; simp at hc; omega
    · exact h
  have hbd : b * ((a + c) / b) = a + c := Nat.mul_div_cancel' hbc
  refine ⟨hc1, hbd, ?_, ?_, ?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (show 0 < b by omega)
    have e1 : b * (4 * k * a * c) = c * (j + 1) := by rw [hj]; ring
    rw [e1, Nat.mul_add, Nat.mul_add, hbd, hc]; ring
  · rcases Nat.eq_zero_or_pos ((a + c) / b) with h | h
    · rw [h] at hbd; omega
    · exact h
  · intro h
    have h1 : ℓ ∣ b * ℓ + a := hc ▸ h.mul_right j
    exact hℓa ((Nat.dvd_add_right (dvd_mul_left ℓ b)).mp h1)

/-- **Lemma A** (Brief 68): with j + 1 = 4abk, c·j = bℓ + a, b ∣ a + c and ℓ an odd prime with
ℓ ∤ 4ab, every τ with ℓ ∣ τ + j has `ExcCov τ ℓ`, with (a, c, d = (a + c)/b) in Lemma 1. -/
theorem lemmaA {τ ℓ a b c k j : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ % 2 = 1) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hk : 1 ≤ k) (hj : j + 1 = 4 * a * b * k) (hc : c * j = b * ℓ + a) (hbc : b ∣ a + c)
    (hℓab : ¬ ℓ ∣ 4 * a * b) (hτ : ℓ ∣ τ + j) : ExcCov τ ℓ := by
  have hℓa : ¬ ℓ ∣ a := fun h => hℓab (h.mul_left 4 |>.mul_right b)
  obtain ⟨hc1, hbd, hkZ, hd, hℓc⟩ := lemmaA_data hb hj hc hbc ha hℓa
  -- c(τ + j) = (a + τc) + bℓ
  have hZ : ℓ ∣ a + τ * c := by
    have e : c * (τ + j) = (a + τ * c) + ℓ * b := by rw [Nat.mul_add, hc]; ring
    have h1 : ℓ ∣ c * (τ + j) := hτ.mul_left c
    rw [e] at h1
    exact (Nat.dvd_add_left (dvd_mul_right ℓ b)).mp h1
  have hτ' : ¬ ℓ ∣ τ := fun h =>
    hℓa ((Nat.dvd_add_left (h.mul_right c)).mp hZ)
  have hcop : ¬ ℓ ∣ 4 * a * b * c := by
    intro h
    rcases (Nat.Prime.dvd_mul hℓ).mp h with h | h
    · exact hℓab h
    · exact hℓc h
  exact excCov_of hℓ hodd hτ' ha hb hc1 hd hk hbd hkZ hZ hcop

/-- **Lemma A, inverse form**: the same data, with ℓ ∣ jτ + 1 (τ ≡ −1/j), give `ExcCov τ ℓ` with
the pair (c, a) in Lemma 1 (Lemma 1 is symmetric in a and c). -/
theorem lemmaA_inv {τ ℓ a b c k j : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ % 2 = 1) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hk : 1 ≤ k) (hj : j + 1 = 4 * a * b * k) (hc : c * j = b * ℓ + a)
    (hbc : b ∣ a + c) (hℓab : ¬ ℓ ∣ 4 * a * b) (hτ : ℓ ∣ j * τ + 1) : ExcCov τ ℓ := by
  have hℓa : ¬ ℓ ∣ a := fun h => hℓab (h.mul_left 4 |>.mul_right b)
  obtain ⟨hc1, hbd, hkZ, hd, hℓc⟩ := lemmaA_data hb hj hc hbc ha hℓa
  have hℓj : ¬ ℓ ∣ j := by
    intro h
    have h1 : ℓ ∣ b * ℓ + a := hc ▸ h.mul_left c
    exact hℓa ((Nat.dvd_add_right (dvd_mul_left ℓ b)).mp h1)
  -- j(c + τa) = cj + a·jτ = bℓ + a(jτ + 1)
  have hZ : ℓ ∣ c + τ * a := by
    have e : j * (c + τ * a) = a * (j * τ + 1) + ℓ * b := by
      have : j * (c + τ * a) = c * j + a * (j * τ) := by ring
      rw [this, hc]; ring
    have h1 : ℓ ∣ j * (c + τ * a) := by rw [e]; exact (hτ.mul_left a).add (dvd_mul_right ℓ b)
    rcases (Nat.Prime.dvd_mul hℓ).mp h1 with h | h
    · exact absurd h hℓj
    · exact h
  have hτ' : ¬ ℓ ∣ τ := by
    intro h
    exact Nat.Prime.not_dvd_one hℓ ((Nat.dvd_add_right (h.mul_left j)).mp hτ)
  have hcop : ¬ ℓ ∣ 4 * c * b * a := by
    intro h
    rw [show 4 * c * b * a = 4 * a * b * c by ring] at h
    rcases (Nat.Prime.dvd_mul hℓ).mp h with h | h
    · exact hℓab h
    · exact hℓc h
  exact excCov_of hℓ hodd hτ' hc1 hb ha hd hk (by rw [hbd, Nat.add_comm])
    (by rw [show 4 * k * c * a = 4 * k * a * c by ring]; exact hkZ) hZ hcop

/-! ## The eleven full residues -/

/-- An odd prime does not divide a divisor of 64. -/
theorem odd_prime_not_dvd {ℓ x : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ % 2 = 1) (hx : x ∣ 64) :
    ¬ ℓ ∣ x := by
  intro h
  have h64 : ℓ ∣ 2 ^ 6 := h.trans (by norm_num at hx ⊢; exact hx)
  have h2 : ℓ ∣ 2 := hℓ.dvd_of_dvd_pow h64
  have := Nat.le_of_dvd (by norm_num) h2
  have := hℓ.two_le
  omega

/-- r = 1: ℓ ≡ 3 (mod 4), ℓ ∣ τ + 1 (Theorem 2's case 1). -/
theorem full_one {τ ℓ : ℕ} (hℓ : ℓ.Prime) (h4 : ℓ % 4 = 3) (hd : ℓ ∣ τ + 1) : ExcCov τ ℓ :=
  (excCovered_case1 hℓ h4 hd).excCov

/-- r = 1/2: ℓ ≡ 5, 7 (mod 8), ℓ ∣ 2τ + 1 (Theorem 2's case 2). -/
theorem full_half {τ ℓ : ℕ} (hℓ : ℓ.Prime) (h8 : ℓ % 8 = 5 ∨ ℓ % 8 = 7) (hd : ℓ ∣ 2 * τ + 1) :
    ExcCov τ ℓ :=
  (excCovered_case2 hℓ h8 hd).excCov

/-- r = 2: ℓ ≡ 5, 7 (mod 8), ℓ ∣ τ + 2, pair (a, c) = (2, 1) (no parity condition on τ). -/
theorem full_two {τ ℓ : ℕ} (hℓ : ℓ.Prime) (h8 : ℓ % 8 = 5 ∨ ℓ % 8 = 7) (hd : ℓ ∣ τ + 2) :
    ExcCov τ ℓ := by
  have h5 : 5 ≤ ℓ := by have := hℓ.two_le; omega
  have hZ : ℓ ∣ 2 + τ * 1 := by rw [Nat.mul_one, Nat.add_comm]; exact hd
  have hτ : ¬ ℓ ∣ τ := by
    intro h
    have h2 : ℓ ∣ 2 := (Nat.dvd_add_right h).mp hd
    have := Nat.le_of_dvd (by norm_num) h2; omega
  rcases h8 with h8 | h8
  · exact excCov_of (a := 2) (b := 1) (c := 1) (d := 3) (k := (ℓ + 3) / 8) hℓ (by omega) hτ
      (by norm_num) le_rfl le_rfl (by norm_num) (by omega) (by norm_num) (by omega) hZ
      (not_dvd_small hℓ h5 (by norm_num))
  · exact excCov_of (a := 2) (b := 3) (c := 1) (d := 1) (k := (ℓ + 1) / 8) hℓ (by omega) hτ
      (by norm_num) (by norm_num) le_rfl le_rfl (by omega) (by norm_num) (by omega) hZ
      (not_dvd_small hℓ h5 (by norm_num))

/-- The data for r = 4: a = 1, c = (ℓ + 1)/4, b = 1 + c, k = 1, j = ℓ + 4. -/
theorem four_data {ℓ : ℕ} (hℓ : ℓ.Prime) (h4 : ℓ % 4 = 3) :
    (ℓ + 4) + 1 = 4 * 1 * (1 + (ℓ + 1) / 4) * 1 ∧
      (ℓ + 1) / 4 * (ℓ + 4) = (1 + (ℓ + 1) / 4) * ℓ + 1 ∧
      ¬ ℓ ∣ 4 * 1 * (1 + (ℓ + 1) / 4) := by
  have h3 := hℓ.two_le
  refine ⟨by omega, ?_, ?_⟩
  · obtain ⟨c, hc⟩ : ∃ c, ℓ + 1 = 4 * c := ⟨(ℓ + 1) / 4, by omega⟩
    have : (ℓ + 1) / 4 = c := by omega
    rw [this]
    have hl : ℓ = 4 * c - 1 := by omega
    have hc1 : 1 ≤ c := by omega
    subst hl
    obtain ⟨e, rfl⟩ : ∃ e, c = e + 1 := ⟨c - 1, by omega⟩
    rw [show 4 * (e + 1) - 1 = 4 * e + 3 by omega]; ring
  · intro h
    rcases (Nat.Prime.dvd_mul hℓ).mp h with h | h
    · exact odd_prime_not_dvd hℓ (by omega) (by norm_num) h
    · have := Nat.le_of_dvd (by omega) h; omega

/-- r = 4: ℓ ≡ 3 (mod 4), ℓ ∣ τ + 4; (a, c, d) = (1, (ℓ + 1)/4, 1) (Lemma A with j = ℓ + 4). -/
theorem full_four {τ ℓ : ℕ} (hℓ : ℓ.Prime) (h4 : ℓ % 4 = 3) (hd : ℓ ∣ τ + 4) : ExcCov τ ℓ := by
  obtain ⟨hj, hc, hab⟩ := four_data hℓ h4
  refine lemmaA (b := 1 + (ℓ + 1) / 4) (k := 1) hℓ (by omega) le_rfl (by omega) le_rfl hj hc
    (dvd_refl _) hab ?_
  rw [show τ + (ℓ + 4) = (τ + 4) + ℓ by ring]; exact hd.add (dvd_refl ℓ)

/-- r = 1/4: ℓ ≡ 3 (mod 4), ℓ ∣ 4τ + 1. -/
theorem full_four_inv {τ ℓ : ℕ} (hℓ : ℓ.Prime) (h4 : ℓ % 4 = 3) (hd : ℓ ∣ 4 * τ + 1) :
    ExcCov τ ℓ := by
  obtain ⟨hj, hc, hab⟩ := four_data hℓ h4
  refine lemmaA_inv (b := 1 + (ℓ + 1) / 4) (k := 1) hℓ (by omega) le_rfl (by omega) le_rfl hj hc
    (dvd_refl _) hab ?_
  rw [show (ℓ + 4) * τ + 1 = (4 * τ + 1) + ℓ * τ by ring]; exact hd.add (dvd_mul_right ℓ τ)

/-- r = 3: ℓ odd, ℓ ≡ 2 (mod 3), ℓ ∣ τ + 3; (a, b, k) = (1, 1, 1), c = (ℓ + 1)/3. -/
theorem full_three {τ ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ % 2 = 1) (h3 : ℓ % 3 = 2)
    (hd : ℓ ∣ τ + 3) : ExcCov τ ℓ :=
  lemmaA (a := 1) (b := 1) (k := 1) (c := (ℓ + 1) / 3) hℓ hodd le_rfl le_rfl le_rfl (by norm_num)
    (by omega) (one_dvd _) (odd_prime_not_dvd hℓ hodd (by norm_num)) hd

/-- r = 1/3: ℓ odd, ℓ ≡ 2 (mod 3), ℓ ∣ 3τ + 1. -/
theorem full_three_inv {τ ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ % 2 = 1) (h3 : ℓ % 3 = 2)
    (hd : ℓ ∣ 3 * τ + 1) : ExcCov τ ℓ :=
  lemmaA_inv (a := 1) (b := 1) (k := 1) (c := (ℓ + 1) / 3) hℓ hodd le_rfl le_rfl le_rfl
    (by norm_num) (by omega) (one_dvd _) (odd_prime_not_dvd hℓ hodd (by norm_num)) hd

/-- The three Lemma A data for j = 7, by ℓ mod 7 ∈ {6, 5, 3}: (a, b, k) = (1, 1, 2), (2, 1, 1),
(1, 2, 1); in the last case c = (2ℓ + 1)/7 is odd, so 2 ∣ 1 + c. -/
theorem seven_cases {ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ % 2 = 1)
    (h7 : ℓ % 7 = 3 ∨ ℓ % 7 = 5 ∨ ℓ % 7 = 6) :
    ∃ a b c k, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ k ∧ 7 + 1 = 4 * a * b * k ∧ c * 7 = b * ℓ + a ∧
      b ∣ a + c ∧ ¬ ℓ ∣ 4 * a * b := by
  rcases h7 with h | h | h
  · exact ⟨1, 2, (2 * ℓ + 1) / 7, 1, le_rfl, by norm_num, le_rfl, by norm_num, by omega,
      Nat.dvd_of_mod_eq_zero (by omega), odd_prime_not_dvd hℓ hodd (by norm_num)⟩
  · exact ⟨2, 1, (ℓ + 2) / 7, 1, by norm_num, le_rfl, le_rfl, by norm_num, by omega,
      one_dvd _, odd_prime_not_dvd hℓ hodd (by norm_num)⟩
  · exact ⟨1, 1, (ℓ + 1) / 7, 2, le_rfl, le_rfl, by norm_num, by norm_num, by omega,
      one_dvd _, odd_prime_not_dvd hℓ hodd (by norm_num)⟩

/-- r = 7: ℓ odd, (ℓ/7) = −1 (ℓ ≡ 3, 5, 6 mod 7), ℓ ∣ τ + 7. -/
theorem full_seven {τ ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ % 2 = 1)
    (h7 : ℓ % 7 = 3 ∨ ℓ % 7 = 5 ∨ ℓ % 7 = 6) (hd : ℓ ∣ τ + 7) : ExcCov τ ℓ := by
  obtain ⟨a, b, c, k, ha, hb, hk, hj, hc, hbc, hab⟩ := seven_cases hℓ hodd h7
  exact lemmaA hℓ hodd ha hb hk hj hc hbc hab hd

/-- r = 1/7: ℓ odd, ℓ ≡ 3, 5, 6 (mod 7), ℓ ∣ 7τ + 1. -/
theorem full_seven_inv {τ ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ % 2 = 1)
    (h7 : ℓ % 7 = 3 ∨ ℓ % 7 = 5 ∨ ℓ % 7 = 6) (hd : ℓ ∣ 7 * τ + 1) : ExcCov τ ℓ := by
  obtain ⟨a, b, c, k, ha, hb, hk, hj, hc, hbc, hab⟩ := seven_cases hℓ hodd h7
  exact lemmaA_inv hℓ hodd ha hb hk hj hc hbc hab hd

/-- The four Lemma A data for j = 15, by ℓ mod 15 ∈ {7, 11, 13, 14}: (a, b, k) = (1, 2, 2),
(4, 1, 1), (2, 1, 2), (1, 1, 4); in the first case c = (2ℓ + 1)/15 is odd. -/
theorem fifteen_cases {ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ % 2 = 1)
    (h15 : ℓ % 15 = 7 ∨ ℓ % 15 = 11 ∨ ℓ % 15 = 13 ∨ ℓ % 15 = 14) :
    ∃ a b c k, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ k ∧ 15 + 1 = 4 * a * b * k ∧ c * 15 = b * ℓ + a ∧
      b ∣ a + c ∧ ¬ ℓ ∣ 4 * a * b := by
  rcases h15 with h | h | h | h
  · exact ⟨1, 2, (2 * ℓ + 1) / 15, 2, le_rfl, by norm_num, by norm_num, by norm_num, by omega,
      Nat.dvd_of_mod_eq_zero (by omega), odd_prime_not_dvd hℓ hodd (by norm_num)⟩
  · exact ⟨4, 1, (ℓ + 4) / 15, 1, by norm_num, le_rfl, le_rfl, by norm_num, by omega,
      one_dvd _, odd_prime_not_dvd hℓ hodd (by norm_num)⟩
  · exact ⟨2, 1, (ℓ + 2) / 15, 2, by norm_num, le_rfl, by norm_num, by norm_num, by omega,
      one_dvd _, odd_prime_not_dvd hℓ hodd (by norm_num)⟩
  · exact ⟨1, 1, (ℓ + 1) / 15, 4, le_rfl, le_rfl, by norm_num, by norm_num, by omega,
      one_dvd _, odd_prime_not_dvd hℓ hodd (by norm_num)⟩

/-- r = 15: ℓ odd, (ℓ/15) = −1 (ℓ ≡ 7, 11, 13, 14 mod 15), ℓ ∣ τ + 15. -/
theorem full_fifteen {τ ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ % 2 = 1)
    (h15 : ℓ % 15 = 7 ∨ ℓ % 15 = 11 ∨ ℓ % 15 = 13 ∨ ℓ % 15 = 14) (hd : ℓ ∣ τ + 15) :
    ExcCov τ ℓ := by
  obtain ⟨a, b, c, k, ha, hb, hk, hj, hc, hbc, hab⟩ := fifteen_cases hℓ hodd h15
  exact lemmaA hℓ hodd ha hb hk hj hc hbc hab hd

/-- r = 1/15: ℓ odd, ℓ ≡ 7, 11, 13, 14 (mod 15), ℓ ∣ 15τ + 1. -/
theorem full_fifteen_inv {τ ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ % 2 = 1)
    (h15 : ℓ % 15 = 7 ∨ ℓ % 15 = 11 ∨ ℓ % 15 = 13 ∨ ℓ % 15 = 14) (hd : ℓ ∣ 15 * τ + 1) :
    ExcCov τ ℓ := by
  obtain ⟨a, b, c, k, ha, hb, hk, hj, hc, hbc, hab⟩ := fifteen_cases hℓ hodd h15
  exact lemmaA_inv hℓ hodd ha hb hk hj hc hbc hab hd

/-! ## Prime factors in a residue set -/

/-- If the residues mod M outside S contain 1 and are closed under multiplication, every N ≠ 0 with
N mod M ∈ S has a prime factor p with p mod M ∈ S. (The multiplicativity of a quadratic character,
in the form used by Theorem 4; the closure hypothesis is a finite check, done by `decide`.) -/
theorem exists_prime_dvd_mem (M : ℕ) (S : List ℕ) (h1 : 1 % M ∉ S)
    (hcl : ∀ x ∈ List.range M, ∀ y ∈ List.range M, x ∉ S → y ∉ S → x * y % M ∉ S) (hM : 0 < M) :
    ∀ N : ℕ, N ≠ 0 → N % M ∈ S → ∃ p, p.Prime ∧ p ∣ N ∧ p % M ∈ S := by
  intro N
  induction N using Nat.recOnMul with
  | zero => intro h; exact absurd rfl h
  | one => intro _ h; exact absurd h h1
  | prime p hp => intro _ h; exact ⟨p, hp, dvd_refl p, h⟩
  | mul a b iha ihb =>
    intro h0 h
    have ha0 : a ≠ 0 := fun e => h0 (by rw [e, Nat.zero_mul])
    have hb0 : b ≠ 0 := fun e => h0 (by rw [e, Nat.mul_zero])
    by_cases hA : a % M ∈ S
    · obtain ⟨p, hp, hpd, hpS⟩ := iha ha0 hA
      exact ⟨p, hp, hpd.mul_right b, hpS⟩
    · by_cases hB : b % M ∈ S
      · obtain ⟨p, hp, hpd, hpS⟩ := ihb hb0 hB
        exact ⟨p, hp, hpd.mul_left a, hpS⟩
      · exfalso
        rw [Nat.mul_mod] at h
        exact hcl _ (List.mem_range.mpr (Nat.mod_lt _ hM)) _ (List.mem_range.mpr (Nat.mod_lt _ hM)) hA hB h

/-! ## Theorem 4 -/

/-- Theorem 4 for a form F with residue set S mod M: every divisor m of F with m mod M ∈ S has a
prime factor ℓ with `ExcCov τ ℓ`, given the full-residue statement for the primes of S. -/
theorem thm4_of (M : ℕ) (S : List ℕ) (h0 : 0 ∉ S) (h1 : 1 % M ∉ S)
    (hcl : ∀ x ∈ List.range M, ∀ y ∈ List.range M, x ∉ S → y ∉ S → x * y % M ∉ S) (hM : 0 < M)
    {τ F m : ℕ} (hfull : ∀ ℓ, ℓ.Prime → ℓ % M ∈ S → ℓ ∣ F → ExcCov τ ℓ)
    (hm : m ∣ F) (hmS : m % M ∈ S) : ∃ ℓ, ℓ ∣ m ∧ ExcCov τ ℓ := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [Nat.zero_mod] at hmS
    exact h0 hmS
  obtain ⟨ℓ, hℓ, hℓm, hℓS⟩ := exists_prime_dvd_mem M S h1 hcl hM m hm0 hmS
  exact ⟨ℓ, hℓm, hfull ℓ hℓ hℓS (hℓm.trans hm)⟩

/-- r = 1: every divisor m ≡ 3 (mod 4) of τ + 1 has a prime factor ℓ with `ExcCov τ ℓ`. -/
theorem thm4_one {τ m : ℕ} (hm : m ∣ τ + 1) (h : m % 4 = 3) : ∃ ℓ, ℓ ∣ m ∧ ExcCov τ ℓ :=
  thm4_of 4 [3] (by decide) (by decide) (by decide) (by norm_num)
    (fun ℓ hℓ hS hd => full_one hℓ (by simpa using hS) hd) hm (by simp [h])

/-- r = 4: divisors m ≡ 3 (mod 4) of τ + 4. -/
theorem thm4_four {τ m : ℕ} (hm : m ∣ τ + 4) (h : m % 4 = 3) : ∃ ℓ, ℓ ∣ m ∧ ExcCov τ ℓ :=
  thm4_of 4 [3] (by decide) (by decide) (by decide) (by norm_num)
    (fun ℓ hℓ hS hd => full_four hℓ (by simpa using hS) hd) hm (by simp [h])

/-- r = 1/4: divisors m ≡ 3 (mod 4) of 4τ + 1. -/
theorem thm4_four_inv {τ m : ℕ} (hm : m ∣ 4 * τ + 1) (h : m % 4 = 3) :
    ∃ ℓ, ℓ ∣ m ∧ ExcCov τ ℓ :=
  thm4_of 4 [3] (by decide) (by decide) (by decide) (by norm_num)
    (fun ℓ hℓ hS hd => full_four_inv hℓ (by simpa using hS) hd) hm (by simp [h])

/-- r = 2: divisors m ≡ 5, 7 (mod 8) of τ + 2. -/
theorem thm4_two {τ m : ℕ} (hm : m ∣ τ + 2) (h : m % 8 = 5 ∨ m % 8 = 7) :
    ∃ ℓ, ℓ ∣ m ∧ ExcCov τ ℓ :=
  thm4_of 8 [5, 7] (by decide) (by decide) (by decide) (by norm_num)
    (fun ℓ hℓ hS hd => full_two hℓ (by simpa using hS) hd) hm (by simpa using h)

/-- r = 1/2: divisors m ≡ 5, 7 (mod 8) of 2τ + 1. -/
theorem thm4_half {τ m : ℕ} (hm : m ∣ 2 * τ + 1) (h : m % 8 = 5 ∨ m % 8 = 7) :
    ∃ ℓ, ℓ ∣ m ∧ ExcCov τ ℓ :=
  thm4_of 8 [5, 7] (by decide) (by decide) (by decide) (by norm_num)
    (fun ℓ hℓ hS hd => full_half hℓ (by simpa using hS) hd) hm (by simpa using h)

/-- r = 3: odd divisors m ≡ 2 (mod 3) (i.e. m ≡ 5 mod 6) of τ + 3. -/
theorem thm4_three {τ m : ℕ} (hm : m ∣ τ + 3) (h : m % 6 = 5) : ∃ ℓ, ℓ ∣ m ∧ ExcCov τ ℓ :=
  thm4_of 6 [5] (by decide) (by decide) (by decide) (by norm_num)
    (fun ℓ hℓ hS hd => by
      have : ℓ % 6 = 5 := by simpa using hS
      exact full_three hℓ (by omega) (by omega) hd) hm (by simp [h])

/-- r = 1/3: odd divisors m ≡ 2 (mod 3) of 3τ + 1. -/
theorem thm4_three_inv {τ m : ℕ} (hm : m ∣ 3 * τ + 1) (h : m % 6 = 5) :
    ∃ ℓ, ℓ ∣ m ∧ ExcCov τ ℓ :=
  thm4_of 6 [5] (by decide) (by decide) (by decide) (by norm_num)
    (fun ℓ hℓ hS hd => by
      have : ℓ % 6 = 5 := by simpa using hS
      exact full_three_inv hℓ (by omega) (by omega) hd) hm (by simp [h])

/-- r = 7: divisors m with (m/7) = −1 (m ≡ 3, 5, 6 mod 7) of τ + 7. -/
theorem thm4_seven {τ m : ℕ} (hm : m ∣ τ + 7) (h : m % 7 = 3 ∨ m % 7 = 5 ∨ m % 7 = 6) :
    ∃ ℓ, ℓ ∣ m ∧ ExcCov τ ℓ :=
  thm4_of 7 [3, 5, 6] (by decide) (by decide) (by decide) (by norm_num)
    (fun ℓ hℓ hS hd => by
      have h7 : ℓ % 7 = 3 ∨ ℓ % 7 = 5 ∨ ℓ % 7 = 6 := by simpa using hS
      have hodd : ℓ % 2 = 1 := by
        rcases hℓ.eq_two_or_odd with e | e
        · subst e; omega
        · exact e
      exact full_seven hℓ hodd h7 hd) hm (by simpa using h)

/-- r = 1/7: divisors m ≡ 3, 5, 6 (mod 7) of 7τ + 1. -/
theorem thm4_seven_inv {τ m : ℕ} (hm : m ∣ 7 * τ + 1) (h : m % 7 = 3 ∨ m % 7 = 5 ∨ m % 7 = 6) :
    ∃ ℓ, ℓ ∣ m ∧ ExcCov τ ℓ :=
  thm4_of 7 [3, 5, 6] (by decide) (by decide) (by decide) (by norm_num)
    (fun ℓ hℓ hS hd => by
      have h7 : ℓ % 7 = 3 ∨ ℓ % 7 = 5 ∨ ℓ % 7 = 6 := by simpa using hS
      have hodd : ℓ % 2 = 1 := by
        rcases hℓ.eq_two_or_odd with e | e
        · subst e; omega
        · exact e
      exact full_seven_inv hℓ hodd h7 hd) hm (by simpa using h)

/-- r = 15: divisors m with (m/15) = −1 (m ≡ 7, 11, 13, 14 mod 15) of τ + 15. -/
theorem thm4_fifteen {τ m : ℕ} (hm : m ∣ τ + 15)
    (h : m % 15 = 7 ∨ m % 15 = 11 ∨ m % 15 = 13 ∨ m % 15 = 14) : ∃ ℓ, ℓ ∣ m ∧ ExcCov τ ℓ :=
  thm4_of 15 [7, 11, 13, 14] (by decide) (by decide) (by decide) (by norm_num)
    (fun ℓ hℓ hS hd => by
      have h15 : ℓ % 15 = 7 ∨ ℓ % 15 = 11 ∨ ℓ % 15 = 13 ∨ ℓ % 15 = 14 := by simpa using hS
      have hodd : ℓ % 2 = 1 := by
        rcases hℓ.eq_two_or_odd with e | e
        · subst e; omega
        · exact e
      exact full_fifteen hℓ hodd h15 hd) hm (by simpa using h)

/-- r = 1/15: divisors m ≡ 7, 11, 13, 14 (mod 15) of 15τ + 1. -/
theorem thm4_fifteen_inv {τ m : ℕ} (hm : m ∣ 15 * τ + 1)
    (h : m % 15 = 7 ∨ m % 15 = 11 ∨ m % 15 = 13 ∨ m % 15 = 14) : ∃ ℓ, ℓ ∣ m ∧ ExcCov τ ℓ :=
  thm4_of 15 [7, 11, 13, 14] (by decide) (by decide) (by decide) (by norm_num)
    (fun ℓ hℓ hS hd => by
      have h15 : ℓ % 15 = 7 ∨ ℓ % 15 = 11 ∨ ℓ % 15 = 13 ∨ ℓ % 15 = 14 := by simpa using hS
      have hodd : ℓ % 2 = 1 := by
        rcases hℓ.eq_two_or_odd with e | e
        · subst e; omega
        · exact e
      exact full_fifteen_inv hℓ hodd h15 hd) hm (by simpa using h)

/-- The hypothesis of Theorem 4: m divides one of the eleven forms qτ + p and lies in the classes
where (−pq/m) = −1 (m odd and m ≡ 2 (mod 3) for pq = 3). -/
def Thm4Hyp (τ m : ℕ) : Prop :=
  (m ∣ τ + 1 ∧ m % 4 = 3) ∨ (m ∣ τ + 2 ∧ (m % 8 = 5 ∨ m % 8 = 7)) ∨
  (m ∣ 2 * τ + 1 ∧ (m % 8 = 5 ∨ m % 8 = 7)) ∨ (m ∣ τ + 4 ∧ m % 4 = 3) ∨
  (m ∣ 4 * τ + 1 ∧ m % 4 = 3) ∨ (m ∣ τ + 3 ∧ m % 6 = 5) ∨ (m ∣ 3 * τ + 1 ∧ m % 6 = 5) ∨
  (m ∣ τ + 7 ∧ (m % 7 = 3 ∨ m % 7 = 5 ∨ m % 7 = 6)) ∨
  (m ∣ 7 * τ + 1 ∧ (m % 7 = 3 ∨ m % 7 = 5 ∨ m % 7 = 6)) ∨
  (m ∣ τ + 15 ∧ (m % 15 = 7 ∨ m % 15 = 11 ∨ m % 15 = 13 ∨ m % 15 = 14)) ∨
  (m ∣ 15 * τ + 1 ∧ (m % 15 = 7 ∨ m % 15 = 11 ∨ m % 15 = 13 ∨ m % 15 = 14))

/-- **Theorem 4** (Brief 68), for all eleven full residues r = p/q ∈ {1, 2, 1/2, 4, 1/4, 3, 1/3, 7,
1/7, 15, 1/15}: if m divides qτ + p and (−pq/m) = −1 (as residue classes, `Thm4Hyp`), then m has a
prime factor ℓ that is odd, does not divide τ, is in the Z-list of τ, and at which ξ_ℓ(τ) and
ξ_ℓ(τ⁻¹) lie in witness classes. (The note takes m = N*, qτ + p without the primes of 2pq.) -/
theorem theorem4 {τ m : ℕ} (h : Thm4Hyp τ m) : ∃ ℓ, ℓ ∣ m ∧ ExcCov τ ℓ := by
  rcases h with ⟨hm, h⟩ | ⟨hm, h⟩ | ⟨hm, h⟩ | ⟨hm, h⟩ | ⟨hm, h⟩ | ⟨hm, h⟩ | ⟨hm, h⟩ | ⟨hm, h⟩ |
    ⟨hm, h⟩ | ⟨hm, h⟩ | ⟨hm, h⟩
  · exact thm4_one hm h
  · exact thm4_two hm h
  · exact thm4_half hm h
  · exact thm4_four hm h
  · exact thm4_four_inv hm h
  · exact thm4_three hm h
  · exact thm4_three_inv hm h
  · exact thm4_seven hm h
  · exact thm4_seven_inv hm h
  · exact thm4_fifteen hm h
  · exact thm4_fifteen_inv hm h

/-! ## Corollary 5 -/

/-- Class B of Brief 64: τ ≡ 1 (mod 8), τ ≡ 4 (mod 16) or τ ≡ 0 (mod 16) (the complement of
`nonsq_classA`'s classes). -/
def ClassB (τ : ℕ) : Prop := τ % 8 = 1 ∨ τ % 16 = 4 ∨ τ % 16 = 0

/-- Corollary 5.2 (every τ): if (τ/7) = −1 (τ ≡ 3, 5, 6 mod 7), some prime ℓ ∣ τ + 7 has
`ExcCov τ ℓ`. -/
theorem cor5_seven {τ : ℕ} (h : τ % 7 = 3 ∨ τ % 7 = 5 ∨ τ % 7 = 6) :
    ∃ ℓ, ℓ ∣ τ + 7 ∧ ExcCov τ ℓ :=
  thm4_seven (m := τ + 7) (dvd_refl _) (by omega)

/-- Corollary 5.3 (every τ): if (τ/15) = −1 (τ ≡ 7, 11, 13, 14 mod 15), some prime ℓ ∣ τ + 15
has `ExcCov τ ℓ`. -/
theorem cor5_fifteen {τ : ℕ} (h : τ % 15 = 7 ∨ τ % 15 = 11 ∨ τ % 15 = 13 ∨ τ % 15 = 14) :
    ∃ ℓ, ℓ ∣ τ + 15 ∧ ExcCov τ ℓ :=
  thm4_fifteen (m := τ + 15) (dvd_refl _) (by omega)

/-- Corollary 5.1: a class-B τ ≡ 2 (mod 3) has a prime ℓ ∣ τ + 3 with `ExcCov τ ℓ`. -/
theorem cor5_three {τ : ℕ} (hB : ClassB τ) (h3 : τ % 3 = 2) : ∃ ℓ, ℓ ∣ τ + 3 ∧ ExcCov τ ℓ := by
  rcases hB with h | h | h
  · have hdv : (τ + 3) / 4 ∣ τ + 3 := ⟨4, by omega⟩
    obtain ⟨ℓ, hℓ, hc⟩ := thm4_three hdv (by omega)
    exact ⟨ℓ, hℓ.trans hdv, hc⟩
  · exact thm4_three (m := τ + 3) (dvd_refl _) (by omega)
  · exact thm4_three (m := τ + 3) (dvd_refl _) (by omega)

/-- Corollary 5.4: τ ≡ 20 (mod 32) has a prime ℓ ≡ 3 (mod 4) dividing τ + 4 with `ExcCov τ ℓ`. -/
theorem cor5_twenty {τ : ℕ} (h : τ % 32 = 20) : ∃ ℓ, ℓ ∣ τ + 4 ∧ ExcCov τ ℓ := by
  have hdv : (τ + 4) / 8 ∣ τ + 4 := ⟨8, by omega⟩
  obtain ⟨ℓ, hℓ, hc⟩ := thm4_four hdv (by omega)
  exact ⟨ℓ, hℓ.trans hdv, hc⟩

/-- **Corollary 5** (Brief 68): every class-B τ with τ ≡ 2 (mod 3), or (τ/7) = −1, or (τ/15) = −1,
or τ ≡ 20 (mod 32) has an odd prime ℓ ≤ τ + 15, ℓ ∤ τ, in the Z-list of τ, at which ξ_ℓ(τ) and
ξ_ℓ(τ⁻¹) lie in witness classes. (11/15 of class B, paper.) -/
theorem cor5_classB {τ : ℕ} (hB : ClassB τ)
    (h : τ % 3 = 2 ∨ (τ % 7 = 3 ∨ τ % 7 = 5 ∨ τ % 7 = 6) ∨
      (τ % 15 = 7 ∨ τ % 15 = 11 ∨ τ % 15 = 13 ∨ τ % 15 = 14) ∨ τ % 32 = 20) :
    ∃ ℓ, ℓ ≤ τ + 15 ∧ ExcCov τ ℓ := by
  rcases h with h | h | h | h
  · obtain ⟨ℓ, hd, hc⟩ := cor5_three hB h
    exact ⟨ℓ, by have := Nat.le_of_dvd (by omega) hd; omega, hc⟩
  · obtain ⟨ℓ, hd, hc⟩ := cor5_seven h
    exact ⟨ℓ, by have := Nat.le_of_dvd (by omega) hd; omega, hc⟩
  · obtain ⟨ℓ, hd, hc⟩ := cor5_fifteen h
    exact ⟨ℓ, Nat.le_of_dvd (by omega) hd, hc⟩
  · obtain ⟨ℓ, hd, hc⟩ := cor5_twenty h
    exact ⟨ℓ, by have := Nat.le_of_dvd (by omega) hd; omega, hc⟩

end Xi5
