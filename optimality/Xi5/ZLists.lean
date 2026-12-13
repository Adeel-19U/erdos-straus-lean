import Xi5.TauGeneral

/-!
# A τ-generic Z-list check, with the search box of brief 45 (brief 58)

`Xi5/ThreeFiveHard.lean` (brief 36) and `Xi5/HardResidues.lean` (brief 39) certify the possible
values Z of the equation

  (★) 4μk·abc = μa + μc + ab + τbc,  a, b, c, k, μ ≥ 1,  a + τc = Zμ

for τ ≤ 13 only (the search box came from `star_bounds13`). Here the box is valid for **every** τ:

* `star_a_mul_le`: every solution has a·4μk ≤ a(2μ + 1) + τ, i.e. a·(4μk − 2μ − 1) ≤ τ. Hence
  2μ ≤ τ + 1, 4k ≤ τ + 3 and a ≤ τ/(4μk − 2μ − 1) (this sharpens brief 45's a ≤ τ);
* ABAll's `b_bound`: b ≤ μ(1 + 2a);
* c is then determined by (★) (`starZA`, from brief 36).

`starZCheckG τ Zs` runs through this box (about 2τ² cases; 8,850 for τ = 60) and
`star_Z_memG` proves it sound for every τ. `exCheckC` (prime powers in the list lie in `E`, by a
certificate per Z) and `divCheckG` (primes dividing 4τ lie in `E`) replace brief 39's `exCheck` and
`divCheck`. `TauOKG τ ℓ Zs E` packages the checks for one prime ℓ ∉ E and gives, as `TauOK` does:

* `tauG_not_in_witness`, `tauG_inv_not_in_witness`, `TauOKG.noWitnessAt`, `TauOKG.noWitnessAtInv`;
* brief 37's corollaries `TauOKG.infinite_primes`, `…_modulus`, `…_inv`, `…'`.

For exactness, `solsOK` checks a list of solutions, one for each listed Z, and `excExact` that every
element of `E` is a prime that divides 4τ or has a power in the list. `Entry.exc_iff` then gives:
for a prime ℓ, ℓ ∈ E ↔ ℓ ∣ 4τ ∨ some solution of (★) has Z a positive power of ℓ
(`StarZ τ Z`: Z is the value of some solution). The table itself is in `Xi5/ZListsTable.lean`.

As everywhere in `Xi5`, this is about the covering method, not about the conjecture itself.
-/

namespace Xi5

/-! ## The box -/

/-- Every solution of (★) has a·4μk ≤ a(2μ + 1) + τ. -/
theorem star_a_mul_le {τ a b c k μ : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hE : 4 * μ * k * a * b * c = μ * a + μ * c + a * b + τ * b * c) :
    a * (4 * μ * k) ≤ a * (2 * μ + 1) + τ := by
  have hbc : 1 ≤ b * c := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h : (a * (4 * μ * k)) * (b * c) ≤ (a * (2 * μ + 1) + τ) * (b * c) := by
    have e1 : (a * (4 * μ * k)) * (b * c) = μ * a + μ * c + a * b + τ * b * c := by
      rw [← hE]; ring
    rw [e1]
    have : μ * a ≤ μ * (a * (b * c)) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hbc)
    have : μ * c ≤ μ * (a * (b * c)) := by
      apply Nat.mul_le_mul_left
      calc c ≤ b * c := Nat.le_mul_of_pos_left _ hb
        _ ≤ a * (b * c) := Nat.le_mul_of_pos_left _ ha
    have : a * b ≤ a * (b * c) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hc)
    nlinarith
  exact Nat.le_of_mul_le_mul_right h hbc

/-- **The check**: 1 ≤ μ ≤ (τ + 1)/2, 1 ≤ k ≤ (τ + 3)/4, 1 ≤ a ≤ τ/(4μk − 2μ − 1),
1 ≤ b ≤ μ(1 + 2a); c is solved for by `starZA`. -/
def starZCheckG (τ : ℕ) (Zs : List ℕ) : Bool :=
  allBelow ((τ + 1) / 2) fun μ => allBelow ((τ + 3) / 4) fun k =>
    allBelow (τ / (4 * (μ + 1) * (k + 1) - 2 * (μ + 1) - 1)) fun a =>
      allBelow ((μ + 1) * (1 + 2 * (a + 1))) fun b =>
        starZA τ (μ + 1) (k + 1) (a + 1) (b + 1) Zs

/-- **Every solution of (★) with a + τc = Zμ has Z in `Zs`**, if the check passes (any τ). -/
theorem star_Z_memG {τ : ℕ} {Zs : List ℕ} (hchk : starZCheckG τ Zs = true)
    {a b c k μ Z : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hk : 1 ≤ k) (hμ : 1 ≤ μ)
    (hE : 4 * μ * k * a * b * c = μ * a + μ * c + a * b + τ * b * c)
    (hZ : a + τ * c = Z * μ) : Z ∈ Zs := by
  have hm := star_a_mul_le ha hb hc hE
  have hμk : 4 * μ * 1 ≤ 4 * μ * k := Nat.mul_le_mul_left _ hk
  have hμk2 : 4 * 1 * k ≤ 4 * μ * k := by
    have := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 4 hμ); simpa using this
  have hμk3 : 4 * μ + 4 * k ≤ 4 * μ * k + 4 := by nlinarith
  set D := 4 * μ * k - 2 * μ - 1 with hD
  have hDeq : D + (2 * μ + 1) = 4 * μ * k := by omega
  have hD1 : 1 ≤ D := by omega
  have haD : a * D ≤ τ := by
    have e : a * D + a * (2 * μ + 1) = a * (4 * μ * k) := by rw [← hDeq]; ring
    omega
  have hDτ : D ≤ τ := le_trans (Nat.le_mul_of_pos_left D ha) haD
  have hμ2 : 2 * μ ≤ τ + 1 := by omega
  have hk4 : 4 * k ≤ τ + 3 := by omega
  have haB : a ≤ τ / D := (Nat.le_div_iff_mul_le hD1).mpr haD
  -- b ≤ μ(1 + 2a)
  have hE' : (4 * (μ : ℤ) * k) * a * b * c = μ * a + μ * c + 1 * a * b + τ * b * c := by
    exact_mod_cast (by rw [hE]; ring :
      4 * μ * k * a * b * c = μ * a + μ * c + 1 * a * b + τ * b * c)
  have hb' : (b : ℤ) ≤ μ + μ * a + μ * a * 1 := by
    refine b_bound (N := 4 * μ * k) (y := c) (l := τ) (by exact_mod_cast ha)
      (by exact_mod_cast hc) (by exact_mod_cast hb) (by exact_mod_cast hμ) (by norm_num) ?_
    linear_combination hE'
  have hbB : b ≤ μ * (1 + 2 * a) := by zify; linarith
  -- the check at (μ, k, a, b)
  have h1 := allBelow_spec hchk (μ - 1) (by omega)
  have h2 := allBelow_spec h1 (k - 1) (by omega)
  rw [Nat.sub_add_cancel hμ, Nat.sub_add_cancel hk, ← hD] at h2
  have h3 := allBelow_spec h2 (a - 1) (by omega)
  rw [Nat.sub_add_cancel ha] at h3
  have h4 := allBelow_spec h3 (b - 1) (by omega)
  rw [Nat.sub_add_cancel hb] at h4
  have hmod : (a + τ * c) % μ = 0 := by rw [hZ]; simp
  have hdiv : (a + τ * c) / μ = Z := by rw [hZ]; exact Nat.mul_div_cancel Z (by omega)
  by_contra hnot
  have hnc : Zs.contains Z = false := by simpa using hnot
  obtain ⟨s1, s2, s3⟩ := solve_lin (N := 4 * μ * k * a * b) (s := μ + τ * b)
    (n := μ * a + a * b) (y := c) (by positivity) (by linarith [hE])
  unfold starZA at h4
  rw [s3, show (μ * a + a * b) % (4 * μ * k * a * b - (μ + τ * b)) = 0 from s2, hmod, hdiv,
    hnc] at h4
  simp [decide_eq_true s1] at h4

/-! ## Prime powers in the list, primes dividing 4τ -/

theorem prime_of_primeB {ℓ : ℕ} (h : primeB ℓ = true) : ℓ.Prime := by
  unfold primeB at h
  rw [Bool.and_eq_true, decide_eq_true_iff] at h
  obtain ⟨h2, hall⟩ := h
  rw [Nat.prime_def_lt]
  refine ⟨h2, fun m hm hdvd => ?_⟩
  have := allBelow_spec hall m hm
  by_cases hm2 : m < 2
  · rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · rw [zero_dvd_iff] at hdvd; omega
    · rfl
  · have hb : Nat.beq (ℓ % m) 0 = true := by
      rw [Nat.mod_eq_zero_of_dvd hdvd]; rfl
    simp [hm2, hb] at this

/-- Every prime with a power ℓ^t (t ≥ 1) in `Zs` lies in `E`, by certificates: `C` lists, for each
Z (in order), either (ℓ, 0) with Z = ℓ^t (1 ≤ t ≤ 16), ℓ prime and ℓ ∈ E, or (x, y) with
x, y ≥ 2, x ∣ Z, y ∣ Z and gcd(x, y) = 1 (so Z is not a prime power). -/
def zCertB (E : List ℕ) (c : ℕ × ℕ × ℕ) : Bool :=
  let (Z, x, y) := c
  if y = 0 then
    !(allBelow 16 fun t => !(Nat.beq (x ^ (t + 1)) Z)) && E.contains x && primeB x
  else
    Nat.ble 2 x && Nat.ble 2 y && Nat.beq (Z % x) 0 && Nat.beq (Z % y) 0 && Nat.beq (Nat.gcd x y) 1

def exCheckC (Zs E : List ℕ) (C : List (ℕ × ℕ × ℕ)) : Bool :=
  decide (C.map (fun c => c.1) = Zs) && C.all (zCertB E)

theorem dvd_of_dvd_prime_pow {ℓ t x : ℕ} (hℓ : ℓ.Prime) (hx : 2 ≤ x) (h : x ∣ ℓ ^ t) : ℓ ∣ x := by
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hℓ).mp h
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp at hx
  · exact dvd_pow_self ℓ hi0.ne'

/-- From the check: a prime outside `E` has no power ℓ^t, t ≥ 1, in `Zs`. -/
theorem not_pow_of_exCheckC {Zs E : List ℕ} {C : List (ℕ × ℕ × ℕ)}
    (hchk : exCheckC Zs E C = true) {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ E) :
    ∀ Z ∈ Zs, ∀ t, 1 ≤ t → Z ≠ ℓ ^ t := by
  intro Z hZ t ht hZt
  unfold exCheckC at hchk
  rw [Bool.and_eq_true, decide_eq_true_iff] at hchk
  obtain ⟨hmap, hall⟩ := hchk
  rw [← hmap, List.mem_map] at hZ
  obtain ⟨⟨Z', x, y⟩, hc, rfl⟩ := hZ
  have h := List.all_eq_true.mp hall _ hc
  simp only at hZt
  simp only [zCertB] at h
  by_cases hy : y = 0
  · simp only [hy, ↓reduceIte, Bool.and_eq_true] at h
    obtain ⟨⟨hpow, hx⟩, hp⟩ := h
    have hxp := prime_of_primeB hp
    rw [Bool.not_eq_true'] at hpow
    -- x^(s+1) = Z' for some s
    have : ∃ s, x ^ (s + 1) = Z' := by
      by_contra hno
      push Not at hno
      have : allBelow 16 (fun t => !(Nat.beq (x ^ (t + 1)) Z')) = true := allBelow_of fun s _ => by
        have : Nat.beq (x ^ (s + 1)) Z' = false := by
          cases hb : Nat.beq (x ^ (s + 1)) Z'
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true hb) (hno s)
        simp [this]
      rw [this] at hpow
      exact Bool.noConfusion hpow
    obtain ⟨s, hs⟩ := this
    have hdvd : ℓ ∣ x ^ (s + 1) := by rw [hs, hZt]; exact dvd_pow_self ℓ (by omega)
    have := (Nat.prime_dvd_prime_iff_eq hℓ hxp).mp (hℓ.dvd_of_dvd_pow hdvd)
    subst this
    exact hE (List.contains_iff_mem.mp hx)
  · simp only [hy, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨hx2, hy2⟩, hxZ⟩, hyZ⟩, hg⟩ := h
    have hxd : x ∣ ℓ ^ t := hZt ▸ Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hxZ)
    have hyd : y ∣ ℓ ^ t := hZt ▸ Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hyZ)
    have h1 := dvd_of_dvd_prime_pow hℓ hx2 hxd
    have h2 := dvd_of_dvd_prime_pow hℓ hy2 hyd
    have : ℓ ∣ Nat.gcd x y := Nat.dvd_gcd h1 h2
    rw [Nat.eq_of_beq_eq_true hg] at this
    exact hℓ.one_lt.ne' (Nat.dvd_one.mp this)

/-- Every prime d dividing 4τ lies in `E`. -/
def divCheckG (τ : ℕ) (E : List ℕ) : Bool :=
  allBelow (4 * τ + 1) fun d => !(Nat.beq ((4 * τ) % d) 0) || E.contains d || !(primeB d)

theorem not_dvd_of_divCheckG {τ ℓ : ℕ} {E : List ℕ} (h1 : 1 ≤ τ)
    (hd : divCheckG τ E = true) (hℓ : ℓ.Prime) (hE : ℓ ∉ E) : ¬ ℓ ∣ 4 * τ := by
  intro h
  have hle : ℓ ≤ 4 * τ := Nat.le_of_dvd (by omega) h
  have h2 := allBelow_spec hd ℓ (by omega)
  have hb : Nat.beq ((4 * τ) % ℓ) 0 = true := by
    rw [Nat.mod_eq_zero_of_dvd h]; rfl
  have hEc : E.contains ℓ = false := by simpa using hE
  rw [primeB_of_prime hℓ, hb, hEc] at h2
  simp at h2

/-! ## The hypotheses for one τ and one prime ℓ, and what they give -/

/-- The checks for τ with lists `Zs`, `E`, at a prime ℓ ∉ E (generic form of `TauOK`). -/
structure TauOKG (τ ℓ : ℕ) (Zs E : List ℕ) : Prop where
  pos : 1 ≤ τ
  check : starZCheckG τ Zs = true
  ex : ∀ Z ∈ Zs, ∀ t, 1 ≤ t → Z ≠ ℓ ^ t
  div : divCheckG τ E = true
  prime : ℓ.Prime
  notE : ℓ ∉ E

theorem TauOKG.not_dvd {τ ℓ : ℕ} {Zs E : List ℕ} (h : TauOKG τ ℓ Zs E) : ¬ ℓ ∣ 4 * τ :=
  not_dvd_of_divCheckG h.pos h.div h.prime h.notE

theorem TauOKG.not4 {τ ℓ : ℕ} {Zs E : List ℕ} (h : TauOKG τ ℓ Zs E) : ¬ ℓ ∣ 4 :=
  fun h' => h.not_dvd (Dvd.dvd.mul_right h' τ)

theorem TauOKG.notτ {τ ℓ : ℕ} {Zs E : List ℕ} (h : TauOKG τ ℓ Zs E) : ¬ ℓ ∣ τ :=
  fun h' => h.not_dvd (Dvd.dvd.mul_left h' 4)

theorem TauOKG.shape {τ ℓ : ℕ} {Zs E : List ℕ} (h : TauOKG τ ℓ Zs E) {j Q a b e : ℕ} :
    0 < a → 0 < b → 0 < e → 4 * a * b = ℓ ^ j * Q → ¬ ℓ ∣ Q →
      Q ∣ e + 1 → (ℓ ^ j ∣ e + τ ∨ ℓ ^ j ∣ τ * e + 1) → e ∣ a + b → False := by
  intro ha hb he h1 hQ h2 hT h4
  refine abL_shape h.prime h.not4 h.notτ ?_ ha hb he h1 hQ h2 hT h4
  intro a b c k μ Z ha hb hc hk hμ hE hZ hℓZ ⟨t, hZt⟩
  have hmem := star_Z_memG h.check ha hb hc hk hμ hE hZ
  have ht : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0, pow_zero] at hZt; rw [hZt] at hℓZ
      exact absurd (Nat.le_of_dvd one_pos hℓZ) (by have := h.prime.two_le; omega)
    · exact h0
  exact h.ex Z hmem t ht hZt

theorem TauOKG.not_mem {inv : Bool} {τ ℓ : ℕ} {Zs E : List ℕ} (h : TauOKG τ ℓ Zs E) {F : Fam}
    (hF : F.Pos) (hab : F.IsABL ℓ) {n : ℕ}
    (hnP : Tgt inv τ (ℓ ^ F.modulus.factorization ℓ) n)
    (hnQ : n ≡ 1 [MOD F.modulus / ℓ ^ F.modulus.factorization ℓ]) : ¬ F.Mem n := by
  have hm := Fam.modulus_pos hF
  exact abL_mem_false_of h.prime h.shape (Nat.not_dvd_ordCompl h.prime hm.ne') hnP hnQ hF hab
    (Nat.ordProj_mul_ordCompl_eq_self _ ℓ)

/-- Family classes: ξ_ℓ(τ) lies in no type-ab family class at ℓ. -/
theorem tauG_not_in_abL {τ ℓ : ℕ} {Zs E : List ℕ} (h : TauOKG τ ℓ Zs E) (F : Fam) (hF : F.Pos)
    (hab : F.IsABL ℓ) (n : ℕ) (hn : AgreesL ℓ τ F.modulus n) : ¬ F.Mem n :=
  h.not_mem (inv := false) hF hab hn.1 hn.2

/-- Family classes: ξ_ℓ(τ⁻¹) lies in no type-ab family class at ℓ. -/
theorem tauG_inv_not_in_abL {τ ℓ : ℕ} {Zs E : List ℕ} (h : TauOKG τ ℓ Zs E) (F : Fam)
    (hF : F.Pos) (hab : F.IsABL ℓ) (n : ℕ) (hn : AgreesInvL ℓ τ F.modulus n) : ¬ F.Mem n :=
  h.not_mem (inv := true) hF hab hn.1 hn.2

/-- Witnesses: no witness passes `witOK` on the class of a number agreeing with ξ_ℓ(τ). -/
theorem tauG_not_in_witness {τ ℓ : ℕ} {Zs E : List ℕ} (h : TauOKG τ ℓ Zs E) {M n : ℕ}
    (hM : 0 < M) (hn : AgreesL ℓ τ M n) (w : Wit) : witOK (n % M) M w = false :=
  no_witness_of_II1_I4 (hn.coprime h.prime h.notτ)
    (fun a b e ha hb he hD => tauG_not_in_abL h (Fam.II1 a b e) ⟨ha, hb, he⟩ trivial n
      (hn.of_dvd hM.ne' hD))
    (fun a b e ha hb he hD => tauG_not_in_abL h (Fam.I4 a b e) ⟨ha, hb, he⟩ trivial n
      (hn.of_dvd hM.ne' hD)) w

/-- Witnesses, for ξ_ℓ(τ⁻¹). -/
theorem tauG_inv_not_in_witness {τ ℓ : ℕ} {Zs E : List ℕ} (h : TauOKG τ ℓ Zs E) {M n : ℕ}
    (hM : 0 < M) (hn : AgreesInvL ℓ τ M n) (w : Wit) : witOK (n % M) M w = false :=
  no_witness_of_II1_I4 hn.coprime
    (fun a b e ha hb he hD => tauG_inv_not_in_abL h (Fam.II1 a b e) ⟨ha, hb, he⟩ trivial n
      (hn.of_dvd hM.ne' hD))
    (fun a b e ha hb he hD => tauG_inv_not_in_abL h (Fam.I4 a b e) ⟨ha, hb, he⟩ trivial n
      (hn.of_dvd hM.ne' hD)) w

theorem TauOKG.noWitnessAt {τ ℓ : ℕ} {Zs E : List ℕ} (h : TauOKG τ ℓ Zs E) :
    NoWitnessAt ℓ τ :=
  fun _ _ hM hn w => tauG_not_in_witness h hM hn w

theorem TauOKG.noWitnessAtInv {τ ℓ : ℕ} {Zs E : List ℕ} (h : TauOKG τ ℓ Zs E) :
    NoWitnessAtInv ℓ τ :=
  fun _ _ hM hn w => tauG_inv_not_in_witness h hM hn w

/-- Brief 37's corollary: infinitely many primes p ≡ τ (mod ℓ), p ≡ 1 (mod Q) have no witness of
modulus ≤ X. -/
theorem TauOKG.infinite_primes {τ ℓ : ℕ} {Zs E : List ℕ} (h : TauOKG τ ℓ Zs E) {Q : ℕ}
    (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ τ [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  infinite_primes_no_small_witness h.prime h.notτ hQ hQℓ h.noWitnessAt X

theorem TauOKG.infinite_primes_modulus {τ ℓ : ℕ} {Zs E : List ℕ} (h : TauOKG τ ℓ Zs E) {Q : ℕ}
    (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ τ [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, witOK (p % M) M w = true → X < w.modulus}.Infinite :=
  infinite_primes_no_small_witness_modulus h.prime h.notτ hQ hQℓ h.noWitnessAt X

theorem TauOKG.infinite_primes_inv {τ ℓ : ℕ} {Zs E : List ℕ} (h : TauOKG τ ℓ Zs E) {Q : ℕ}
    (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ τ * p ≡ 1 [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  infinite_primes_no_small_witness_inv h.prime h.notτ hQ hQℓ h.noWitnessAtInv X

theorem TauOKG.infinite_primes' {τ ℓ : ℕ} {Zs E : List ℕ} (h : TauOKG τ ℓ Zs E) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ τ [MOD ℓ] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  (h.infinite_primes one_pos h.prime.not_dvd_one X).mono <| by
    rintro p ⟨hp, h1, -, h3⟩; exact ⟨hp, h1, h3⟩

/-! ## Exactness: the listed Z occur, the listed primes are needed -/

/-- Z is the value (a + τc)/μ of some solution of (★). -/
def StarZ (τ Z : ℕ) : Prop :=
  ∃ μ k a b c : ℕ, 1 ≤ μ ∧ 1 ≤ k ∧ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧
    4 * μ * k * a * b * c = μ * a + μ * c + a * b + τ * b * c ∧ a + τ * c = Z * μ

/-- A solution (μ, k, a, b, c, Z) of (★), all of μ, k, a, b, c positive. -/
def solB (τ : ℕ) (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (μ, k, a, b, c, _) := s
  Nat.blt 0 μ && Nat.blt 0 k && Nat.blt 0 a && Nat.blt 0 b && Nat.blt 0 c && isSol τ s

/-- The solutions in `W` are valid and their values are exactly `Zs`, in order. -/
def solsOK (τ : ℕ) (Zs : List ℕ) (W : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  W.all (solB τ) && decide (W.map (fun s => s.2.2.2.2.2) = Zs)

theorem starZ_of_solsOK {τ : ℕ} {Zs : List ℕ} {W : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    (h : solsOK τ Zs W = true) {Z : ℕ} (hZ : Z ∈ Zs) : StarZ τ Z := by
  unfold solsOK at h
  rw [Bool.and_eq_true, decide_eq_true_iff] at h
  obtain ⟨hW, hmap⟩ := h
  rw [← hmap, List.mem_map] at hZ
  obtain ⟨⟨μ, k, a, b, c, Z'⟩, hs, rfl⟩ := hZ
  have := List.all_eq_true.mp hW _ hs
  simp only [solB, isSol, Bool.and_eq_true, Nat.blt_eq, and_assoc] at this
  obtain ⟨h1, h2, h3, h4, h5, h7, h8⟩ := this
  exact ⟨μ, k, a, b, c, h1, h2, h3, h4, h5, Nat.eq_of_beq_eq_true h7, Nat.eq_of_beq_eq_true h8⟩

/-- Every element of `E` is a prime dividing 4τ or with a power ℓ^t (1 ≤ t ≤ 16) in `Zs`. -/
def excExact (τ : ℕ) (Zs E : List ℕ) : Bool :=
  E.all fun ℓ => primeB ℓ && (Nat.beq ((4 * τ) % ℓ) 0 ||
    Zs.any fun Z => !(allBelow 16 fun t => !(Nat.beq (ℓ ^ (t + 1)) Z)))

theorem excExact_spec {τ : ℕ} {Zs E : List ℕ} (h : excExact τ Zs E = true) {ℓ : ℕ}
    (hℓ : ℓ ∈ E) : ℓ.Prime ∧ (ℓ ∣ 4 * τ ∨ ∃ t, 1 ≤ t ∧ ℓ ^ t ∈ Zs) := by
  have := List.all_eq_true.mp h ℓ hℓ
  rw [Bool.and_eq_true] at this
  obtain ⟨hp, hor⟩ := this
  refine ⟨prime_of_primeB hp, ?_⟩
  rw [Bool.or_eq_true] at hor
  rcases hor with hd | hz
  · exact Or.inl (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hd))
  · right
    obtain ⟨Z, hZ, hpow⟩ := List.any_eq_true.mp hz
    rw [Bool.not_eq_true'] at hpow
    by_contra hno
    push Not at hno
    have : allBelow 16 (fun t => !(Nat.beq (ℓ ^ (t + 1)) Z)) = true := allBelow_of fun t _ => by
      have hne : ℓ ^ (t + 1) ≠ Z := fun he => hno (t + 1) (by omega) (he ▸ hZ)
      have : Nat.beq (ℓ ^ (t + 1)) Z = false := by
        cases hb : Nat.beq (ℓ ^ (t + 1)) Z
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) hne
      simp [this]
    rw [this] at hpow
    exact Bool.noConfusion hpow

/-! ## One row of the table -/

/-- A row: τ, its Z-list, its exceptional primes, one solution (μ, k, a, b, c, Z) per Z, and one
certificate (Z, x, y) per Z for `exCheckC`. -/
abbrev Entry := ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ)

/-- All checks for one row. -/
def entryOK (e : Entry) : Bool :=
  let (τ, Zs, E, W, C) := e
  Nat.blt 0 τ && starZCheckG τ Zs && exCheckC Zs E C && divCheckG τ E && solsOK τ Zs W &&
    excExact τ Zs E

theorem entryOK_spec {τ : ℕ} {Zs E : List ℕ} {W : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    {C : List (ℕ × ℕ × ℕ)} (h : entryOK (τ, Zs, E, W, C) = true) :
    1 ≤ τ ∧ starZCheckG τ Zs = true ∧ exCheckC Zs E C = true ∧
      divCheckG τ E = true ∧ solsOK τ Zs W = true ∧ excExact τ Zs E = true := by
  simp only [entryOK, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- A row that passes gives `TauOKG` at every prime ℓ ∉ E. -/
theorem tauOKG_of_entryOK {τ ℓ : ℕ} {Zs E : List ℕ} {W : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    {C : List (ℕ × ℕ × ℕ)} (h : entryOK (τ, Zs, E, W, C) = true) (hℓ : ℓ.Prime) (hE : ℓ ∉ E) :
    TauOKG τ ℓ Zs E :=
  have s := entryOK_spec h
  ⟨s.1, s.2.1, not_pow_of_exCheckC s.2.2.1 hℓ hE, s.2.2.2.1, hℓ, hE⟩

/-- **The Z-list of a passing row is exact**: Z ∈ Zs ↔ Z is the value of a solution of (★). -/
theorem Entry.zs_iff {τ : ℕ} {Zs E : List ℕ} {W : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    {C : List (ℕ × ℕ × ℕ)} (h : entryOK (τ, Zs, E, W, C) = true) (Z : ℕ) :
    Z ∈ Zs ↔ StarZ τ Z := by
  have s := entryOK_spec h
  refine ⟨starZ_of_solsOK s.2.2.2.2.1, ?_⟩
  rintro ⟨μ, k, a, b, c, hμ, hk, ha, hb, hc, hE, hZ⟩
  exact star_Z_memG s.2.1 ha hb hc hk hμ hE hZ

/-- **The exceptional list of a passing row is exact**: a prime ℓ is in E iff ℓ ∣ 4τ or some
solution of (★) has Z a positive power of ℓ. -/
theorem Entry.exc_iff {τ : ℕ} {Zs E : List ℕ} {W : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    {C : List (ℕ × ℕ × ℕ)} (h : entryOK (τ, Zs, E, W, C) = true) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ℓ ∈ E ↔ ℓ ∣ 4 * τ ∨ ∃ t, 1 ≤ t ∧ StarZ τ (ℓ ^ t) := by
  have s := entryOK_spec h
  constructor
  · intro hE
    rcases (excExact_spec s.2.2.2.2.2 hE).2 with hd | ⟨t, ht, hmem⟩
    · exact Or.inl hd
    · exact Or.inr ⟨t, ht, (Entry.zs_iff h _).mp hmem⟩
  · rintro (hd | ⟨t, ht, hst⟩)
    · by_contra hE
      exact not_dvd_of_divCheckG s.1 s.2.2.2.1 hℓ hE hd
    · by_contra hE
      exact not_pow_of_exCheckC s.2.2.1 hℓ hE _ ((Entry.zs_iff h _).mpr hst) t ht rfl

end Xi5
