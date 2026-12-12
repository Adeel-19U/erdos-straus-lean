import Optimality.PrimeConstraint
import ErdosStraus.Reduction

/-!
# Erdős–Straus for a prime is the existence of one witness

`ES_prime_iff_witness`: for every prime p,

  `ES p ↔ ∃ M w, 0 < M ∧ witOK (p % M) M w = true`,

with `ES` and `witOK` the main package's own definitions (`ErdosStraus/Basic.lean`,
`ErdosStraus/Congruence.lean`).

* (←) is `witOK_sound`.
* (→) Every solution for an odd prime is Type I or Type II (`p` divides exactly one or exactly
  two denominators). Type II gives, by `typeII_params`, `4abd = p + e` and `ce = a + b`, hence the
  kind-2 witness `(2, a, b, e)` at modulus `4ab`; Type I gives `4abd = pe + 1`, `ce = a + b`,
  hence `p(a + b) + c = 4abcd` and the kind-1 witness `(1, a, b, c)` at modulus `4abc`.
  `witOK` asks for no coprimality, so nothing more is needed. `p = 2` has the witness
  `(2, 1, 1, 2)` mod 4.

`ES_prime_iff_witness_le` bounds the modulus: `M ≤ 2 p³` always suffices (Type II needs only
`M = 4ab ≤ 4(p+1)/3`; Type I needs `e ∣ 4a²d + 1`, whence `min(a,b) ≤ p/2` and
`max(a,b) ≤ p(min(a,b)+1)`). Since the parameters of a witness divide `M`, the statement is then
a finite search per prime: `witSearch` and `ES_prime_iff_witSearch`.

`conjecture_iff_witnesses`: the whole conjecture is equivalent to the existence of a witness for
every prime in Mordell's six classes mod 840 (all ≡ 1 mod 24), via `reduction_to_primes`.
-/

open ErdosTrackA

namespace ErdosStrausOptimality

/-! ### The two witnesses -/

/-- Type II parameters give a kind-2 witness at modulus `4ab`. -/
theorem witOK_of_typeII {p a b c d e : ℕ} (ha : 0 < a) (hb : 0 < b) (he : 0 < e)
    (h4 : 4 * a * b * d = p + e) (hce : c * e = a + b) :
    witOK (p % (4 * a * b)) (4 * a * b) (2, a, b, e) = true := by
  have hdiv : (a + b) % e = 0 := Nat.mod_eq_zero_of_dvd ⟨c, by rw [← hce, Nat.mul_comm]⟩
  have hm : (p % (4 * a * b) + e) % (4 * a * b) = 0 := by
    rw [Nat.mod_add_mod, ← h4]; exact Nat.mod_eq_zero_of_dvd ⟨d, rfl⟩
  simp [witOK, Wit.modulus, ha, hb, he, hdiv, hm]

/-- Type I parameters give a kind-1 witness at modulus `4abc`. -/
theorem witOK_of_typeI {p a b c d e : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h4 : 4 * a * b * d = p * e + 1) (hce : c * e = a + b) :
    witOK (p % (4 * a * b * c)) (4 * a * b * c) (1, a, b, c) = true := by
  have hkey : p * (a + b) + c = 4 * a * b * c * d := by
    rw [← hce]
    have : 4 * a * b * c * d = c * (4 * a * b * d) := by ring
    rw [this, h4]; ring
  have hm : (p % (4 * a * b * c) * (a + b) + c) % (4 * a * b * c) = 0 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, hkey]
    exact Nat.mod_eq_zero_of_dvd ⟨d, rfl⟩
  simp [witOK, Wit.modulus, ha, hb, hc, hm]

/-! ### Bounds on the modulus -/

/-- Type II: `M = 4ab ≤ 2p³`. -/
theorem typeII_modulus_le {p a b c d e : ℕ} (hp : 2 ≤ p) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (h4 : 4 * a * b * d = p + e) (hce : c * e = a + b) :
    4 * a * b ≤ 2 * p ^ 3 := by
  have h1 : 4 * a * b ≤ 4 * a * b * d := Nat.le_mul_of_pos_right _ hd
  have h2 : e ≤ a + b := by rw [← hce]; exact Nat.le_mul_of_pos_left _ hc
  have h3 : a + b ≤ a * b + 1 := by nlinarith
  have h4' : 3 * (a * b) ≤ p + 1 := by nlinarith
  have hp3 : p + 1 ≤ p ^ 3 := by
    have hpp : 4 ≤ p * p := Nat.mul_le_mul hp hp
    have : p ^ 3 = p * (p * p) := by ring
    nlinarith
  nlinarith

/-- One half of the Type I bound: `b ≤ p (a + 1)`. -/
theorem typeI_b_le {p a b c d e : ℕ} (hp : 1 ≤ p) (ha : 0 < a) (hd : 0 < d)
    (h4 : 4 * a * b * d = p * e + 1) (hce : c * e = a + b) : b ≤ p * (a + 1) := by
  -- e · (4adc) = 4a²d + 1 + pe, so 4adc > p and e ≤ 4a²d + 1
  have hE : e * (4 * a * d * c) = 4 * a * a * d + 1 + p * e := by
    have : e * (4 * a * d * c) = 4 * a * d * (c * e) := by ring
    rw [this, hce]; linear_combination h4
  have hlt : p < 4 * a * d * c := by
    by_contra hh
    push Not at hh
    have : e * (4 * a * d * c) ≤ e * p := Nat.mul_le_mul_left _ hh
    nlinarith
  have he : e ≤ 4 * a * a * d + 1 := by
    have : e * (p + 1) ≤ e * (4 * a * d * c) := Nat.mul_le_mul_left _ hlt
    nlinarith
  have h5 : 4 * a * b * d ≤ p * (4 * a * a * d + 1) + 1 := by
    rw [h4]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ he) 1
  have had : 1 ≤ a * d := Nat.mul_pos ha hd
  have h6 : (4 * a * d) * b ≤ (4 * a * d) * (p * (a + 1)) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h6 (by positivity)

/-- Type I: `M = 4abc ≤ 2p³`. -/
theorem typeI_modulus_le {p a b c d e : ℕ} (hp : 2 ≤ p) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (h4 : 4 * a * b * d = p * e + 1) (hce : c * e = a + b) :
    4 * a * b * c ≤ 2 * p ^ 3 := by
  have hba : b ≤ p * (a + 1) := typeI_b_le (by omega) ha hd h4 hce
  have hab : a ≤ p * (b + 1) :=
    typeI_b_le (b := a) (a := b) (c := c) (by omega) hb hd (by rw [← h4]; ring)
      (by rw [hce]; ring)
  have he : e ≤ a + b := by rw [← hce]; exact Nat.le_mul_of_pos_left _ hc
  -- 4ab ≤ p(a+b) + 1
  have h1 : 4 * a * b ≤ p * (a + b) + 1 := by
    have : 4 * a * b ≤ 4 * a * b * d := Nat.le_mul_of_pos_right _ hd
    have : p * e ≤ p * (a + b) := Nat.mul_le_mul_left _ he
    omega
  -- M · d = p(a+b) + c ≤ (p+1)(a+b)
  have hkey : 4 * a * b * c * d = p * (a + b) + c := by
    have : 4 * a * b * c * d = c * (4 * a * b * d) := by ring
    rw [this, h4, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm c p, Nat.mul_assoc, hce]; ring
  have hcab : c ≤ a + b := by
    have he0 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · rw [h0] at hce; omega
      · exact h0
    rw [← hce]; exact Nat.le_mul_of_pos_right _ he0
  have hM : 4 * a * b * c ≤ (p + 1) * (a + b) := by
    have : 4 * a * b * c ≤ 4 * a * b * c * d := Nat.le_mul_of_pos_right _ hd
    nlinarith
  have hp3 : (p + 1) * (p + 3) ≤ 4 * p ^ 2 := by nlinarith
  rcases le_total a b with hle | hle
  · have h2a : 2 * a ≤ p := by
      have : 4 * a * b ≤ 2 * p * b + b := by nlinarith
      have : 4 * a ≤ 2 * p + 1 := by
        have h' : b * (4 * a) ≤ b * (2 * p + 1) := by nlinarith
        exact Nat.le_of_mul_le_mul_left h' hb
      omega
    -- 2(a+b) ≤ 2a + 2p(a+1) ≤ p + p(p+2) = p(p+3)
    have hs : 2 * (a + b) ≤ p * (p + 3) := by nlinarith
    have : 2 * (4 * a * b * c) ≤ (p + 1) * (p * (p + 3)) := by nlinarith
    nlinarith
  · have h2b : 2 * b ≤ p := by
      have : 4 * a * b ≤ 2 * p * a + a := by nlinarith
      have : 4 * b ≤ 2 * p + 1 := by
        have h' : a * (4 * b) ≤ a * (2 * p + 1) := by nlinarith
        exact Nat.le_of_mul_le_mul_left h' ha
      omega
    have hs : 2 * (a + b) ≤ p * (p + 3) := by nlinarith
    have : 2 * (4 * a * b * c) ≤ (p + 1) * (p * (p + 3)) := by nlinarith
    nlinarith

/-! ### From a solution to a witness -/

/-- The witness statement with the modulus bounded by `2p³`. -/
def HasWitnessLE (p : ℕ) : Prop :=
  ∃ M w, 0 < M ∧ M ≤ 2 * p ^ 3 ∧ witOK (p % M) M w = true

theorem witness_of_typeI {p x y z : ℕ} (hp : 2 ≤ p) (h : IsTypeISolution p x y z) :
    HasWitnessLE p := by
  obtain ⟨a, b, c, d, e, ha, hb, hc, hd, he, h4, hce, -⟩ := typeI_params (by omega) h
  exact ⟨_, _, by positivity, typeI_modulus_le hp ha hb hc hd h4 hce,
    witOK_of_typeI ha hb hc h4 hce⟩

theorem witness_of_typeII {p x y z : ℕ} (hp : 2 ≤ p) (h : IsTypeIISolution p x y z) :
    HasWitnessLE p := by
  obtain ⟨a, b, c, d, e, ha, hb, hc, hd, he, h4, hce, -⟩ := typeII_params (by omega) h
  exact ⟨_, _, by positivity, typeII_modulus_le hp ha hb hc hd h4 hce,
    witOK_of_typeII ha hb he h4 hce⟩

/-- Every solution for a prime gives a witness with `M ≤ 2p³`. -/
theorem witness_of_ES {p : ℕ} (hp : p.Prime) (hES : ES p) : HasWitnessLE p := by
  have hp2' : 2 ≤ p := hp.two_le
  by_cases hp2 : p = 2
  · subst hp2
    exact ⟨4, (2, 1, 1, 2), by norm_num, by norm_num, by decide⟩
  obtain ⟨x, y, z, hx, hy, hz, heq⟩ := hES
  have hp_not_dvd_4 : ¬ p ∣ 4 := by
    intro h4
    have := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h4)
    rw [Nat.prime_dvd_prime_iff_eq hp Nat.prime_two] at this
    exact hp2 this
  have hpdvd : p ∣ x * y * z := by
    have h4 : p ∣ 4 * (x * y * z) := ⟨y * z + x * z + x * y, by linear_combination heq⟩
    exact (hp.dvd_mul.mp h4).resolve_left hp_not_dvd_4
  have hnot_all : ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z) := by
    rintro ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩⟩
    have hx' : 0 < x' := Nat.pos_of_mul_pos_left hx
    have hy' : 0 < y' := Nat.pos_of_mul_pos_left hy
    have hz' : 0 < z' := Nat.pos_of_mul_pos_left hz
    have hp0 : 0 < p * p * p := by have := hp.pos; positivity
    have hcore : 4 * (x' * y' * z') = y' * z' + x' * z' + x' * y' := by
      apply Nat.eq_of_mul_eq_mul_left hp0
      linear_combination heq
    have h1 : y' * z' ≤ x' * y' * z' := by
      rw [show x' * y' * z' = x' * (y' * z') by ring]; exact Nat.le_mul_of_pos_left _ hx'
    have h2 : x' * z' ≤ x' * y' * z' := by
      rw [show x' * y' * z' = y' * (x' * z') by ring]; exact Nat.le_mul_of_pos_left _ hy'
    have h3 : x' * y' ≤ x' * y' * z' := by
      rw [show x' * y' * z' = z' * (x' * y') by ring]; exact Nat.le_mul_of_pos_left _ hz'
    have hpos : 0 < x' * y' * z' := by positivity
    omega
  have cop : ∀ u, ¬ p ∣ u → Nat.Coprime p u := fun u hu => hp.coprime_iff_not_dvd.mpr hu
  by_cases hx_d : p ∣ x <;> by_cases hy_d : p ∣ y <;> by_cases hz_d : p ∣ z
  · exact absurd ⟨hx_d, hy_d, hz_d⟩ hnot_all
  · exact witness_of_typeII hp2' ⟨hz, hx, hy, by linear_combination heq, cop z hz_d, hx_d, hy_d⟩
  · exact witness_of_typeII hp2' ⟨hy, hx, hz, by linear_combination heq, cop y hy_d, hx_d, hz_d⟩
  · exact witness_of_typeI hp2' ⟨hx, hy, hz, heq, hx_d, cop y hy_d, cop z hz_d⟩
  · exact witness_of_typeII hp2' ⟨hx, hy, hz, heq, cop x hx_d, hy_d, hz_d⟩
  · exact witness_of_typeI hp2' ⟨hy, hx, hz, by linear_combination heq, hy_d, cop x hx_d,
      cop z hz_d⟩
  · exact witness_of_typeI hp2' ⟨hz, hx, hy, by linear_combination heq, hz_d, cop x hx_d,
      cop y hy_d⟩
  · exfalso
    rcases hp.dvd_mul.mp hpdvd with hxy | hz'
    · rcases hp.dvd_mul.mp hxy with hx' | hy'
      · exact hx_d hx'
      · exact hy_d hy'
    · exact hz_d hz'

/-! ### The equivalences -/

/-- **Erdős–Straus for a prime is the existence of one witness.** For every prime `p`,
`ES p` holds iff some residue class mod some `M > 0` containing `p` passes `witOK`. -/
theorem ES_prime_iff_witness {p : ℕ} (hp : p.Prime) :
    ES p ↔ ∃ M w, 0 < M ∧ witOK (p % M) M w = true := by
  constructor
  · intro h
    obtain ⟨M, w, hM, -, hw⟩ := witness_of_ES hp h
    exact ⟨M, w, hM, hw⟩
  · rintro ⟨M, w, -, hw⟩
    exact witOK_sound hp.pos hw

/-- The same with the modulus bounded: `M ≤ 2p³` suffices. -/
theorem ES_prime_iff_witness_le {p : ℕ} (hp : p.Prime) :
    ES p ↔ ∃ M w, 0 < M ∧ M ≤ 2 * p ^ 3 ∧ witOK (p % M) M w = true :=
  ⟨witness_of_ES hp, fun ⟨_, _, _, _, hw⟩ => witOK_sound hp.pos hw⟩

/-! ### A finite search per prime -/

/-- A witness that passes `witOK` has kind 1 or 2 and parameters dividing `M`, so at most `M`. -/
theorem witOK_bounds {r M : ℕ} {w : Wit} (hM : 0 < M) (h : witOK r M w = true) :
    (w.1 = 1 ∨ w.1 = 2) ∧ w.2.1 ≤ M ∧ w.2.2.1 ≤ M ∧ w.2.2.2 ≤ M := by
  obtain ⟨k, a, b, c⟩ := w
  simp only [witOK, Wit.modulus, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hc⟩, hMm⟩, h⟩ := h
  have hdvd : ∀ t, t ∣ M → t ≤ M := fun t ht => Nat.le_of_dvd hM ht
  split at h <;> split at hMm
  · rename_i hk _
    have hd : 4 * a * b ∣ M := Nat.dvd_of_mod_eq_zero hMm
    refine ⟨Or.inr hk, hdvd _ (Nat.dvd_trans ⟨4 * b, by ring⟩ hd),
      hdvd _ (Nat.dvd_trans ⟨4 * a, by ring⟩ hd), ?_⟩
    obtain ⟨hdiv, -⟩ := by simpa using h
    -- c ∣ a + b ≤ 4ab ≤ M
    have hcab : c ≤ a + b := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hdiv)
    have := hdvd _ hd
    nlinarith
  · contradiction
  · contradiction
  · rename_i hk _
    have hd : 4 * a * b * c ∣ M := Nat.dvd_of_mod_eq_zero hMm
    obtain ⟨hk1, -⟩ := by simpa using h
    exact ⟨Or.inl hk1, hdvd _ (Nat.dvd_trans ⟨4 * b * c, by ring⟩ hd),
      hdvd _ (Nat.dvd_trans ⟨4 * a * c, by ring⟩ hd),
      hdvd _ (Nat.dvd_trans ⟨4 * a * b, by ring⟩ hd)⟩

/-- The finite search: some `0 < M ≤ 2p³`, kind `k ∈ {1, 2}` and `a, b, c ≤ M` pass `witOK`.
(Decidable by construction; far too slow to run for large `p`, but a definite finite check.) -/
def witSearch (p : ℕ) : Bool :=
  (List.range (2 * p ^ 3 + 1)).any fun M => 0 < M &&
    (List.range (M + 1)).any fun a => (List.range (M + 1)).any fun b =>
      (List.range (M + 1)).any fun c =>
        witOK (p % M) M (1, a, b, c) || witOK (p % M) M (2, a, b, c)

theorem witSearch_iff (p : ℕ) :
    witSearch p = true ↔ ∃ M w, 0 < M ∧ M ≤ 2 * p ^ 3 ∧ witOK (p % M) M w = true := by
  simp only [witSearch, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true]
  constructor
  · rintro ⟨M, hM, hM0, a, -, b, -, c, -, h | h⟩
    · exact ⟨M, _, hM0, by omega, h⟩
    · exact ⟨M, _, hM0, by omega, h⟩
  · rintro ⟨M, ⟨k, a, b, c⟩, hM0, hM, hw⟩
    obtain ⟨hk, ha, hb, hc⟩ := witOK_bounds hM0 hw
    refine ⟨M, by omega, hM0, a, by simpa using Nat.lt_succ_of_le ha, b,
      by simpa using Nat.lt_succ_of_le hb, c, by simpa using Nat.lt_succ_of_le hc, ?_⟩
    rcases hk with rfl | rfl
    · exact Or.inl hw
    · exact Or.inr hw

/-- **Decidable per prime.** For a prime `p`, `ES p` is the finite check `witSearch p`. -/
theorem ES_prime_iff_witSearch {p : ℕ} (hp : p.Prime) : ES p ↔ witSearch p = true :=
  (ES_prime_iff_witness_le hp).trans (witSearch_iff p).symm

/-! ### The conjecture -/

/-- The root package's `IsPrime` is Mathlib's `Nat.Prime`. -/
theorem isPrime_iff {p : ℕ} : IsPrime p ↔ p.Prime := by
  rw [Nat.prime_def]; rfl

/-- Mordell's six classes mod 840 are all ≡ 1 (mod 24). -/
theorem EXC_mod24 {p : ℕ} (h : p % 840 ∈ EXC) : p % 24 = 1 := by
  have : p % 24 = p % 840 % 24 := (Nat.mod_mod_of_dvd p (by norm_num : 24 ∣ 840)).symm
  simp only [EXC, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h <;> rw [this, h]

/-- **The conjecture as a statement about witnesses.** Erdős–Straus for all `n ≥ 2` holds iff
every prime in Mordell's six classes mod 840 (all ≡ 1 mod 24) has a witness. -/
theorem conjecture_iff_witnesses :
    ErdosStrausConjecture ↔
      ∀ p, p.Prime → p % 840 ∈ EXC → ∃ M w, 0 < M ∧ witOK (p % M) M w = true := by
  constructor
  · intro h p hp _
    exact (ES_prime_iff_witness hp).mp (h p hp.two_le)
  · intro h
    apply reduction_to_primes
    intro p hp hexc
    exact (ES_prime_iff_witness (isPrime_iff.mp hp)).mpr (h p (isPrime_iff.mp hp) hexc)

/-- The same with the modulus bounded by `2p³`: the conjecture is a finite check for each prime
in the six classes (`witSearch`), though not a finite check overall. -/
theorem conjecture_iff_witSearch :
    ErdosStrausConjecture ↔ ∀ p, p.Prime → p % 840 ∈ EXC → witSearch p = true := by
  rw [conjecture_iff_witnesses]
  refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun _ => ?_
  rw [← ES_prime_iff_witSearch hp, ES_prime_iff_witness hp]

end ErdosStrausOptimality
