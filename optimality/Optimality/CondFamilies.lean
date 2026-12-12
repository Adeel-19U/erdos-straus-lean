import Optimality.Witness

/-!
# Divisor conditions (Brief 31, `notes/cond-families.md`) in Lean

For `e > 0`, `a > 0` and any `n`, write `N_II = (n + e)/4` (when `4 ∣ n + e`) and
`N_I = (e·n + 1)/4` (when `4 ∣ e·n + 1`). The condition `C(T, e, a)` says: `a ∣ N_T` and `N_T / a` has
a divisor `d ≡ −a (mod e)`.

1. **Lemma 1** (`witOK_of_condII`, `witOK_of_condI`, `ES_of_condII`, `ES_of_condI`): `C(II, e, a)`
   gives the kind-2 witness `(2, a, d, e)` at modulus `4ad`, `C(I, e, a)` gives the kind-1 witness
   `(1, a, d, (a + d)/e)` at modulus `4ad(a + d)/e`; hence `ES n`. Stated for every `n > 0`.

2. **Proposition 3** (`prop3`), conditional on Schinzel's Hypothesis H, which enters only as the
   hypothesis `HypH (forms E)`, a `Prop` defined below for the specific linear forms used (not an
   axiom). For every finite `E ⊆ ℕ` there are infinitely many primes `p ≡ 1 (mod 840)` (so
   `p ≡ 1 (mod 24)` and `p mod 840 ∈ EXC`, Mordell's classes) with no `witOK` witness of either kind
   using any `e ∈ E` (`NoWitnessWith`). Corollary `prop3_no_cond`: no condition `C(T, e, a)` with
   `e ∈ E` holds for them.

   The algebra is unconditional (`noWitness_of_cofactors`): if `e ≡ 3 (mod 4)`, `e ∣ K`, `t ≥ 1`,
   `p = 1 + (e+1)K t` and both cofactors `1 + K t`, `1 + eK t` are prime, then
   `N_II = s·(1 + K t)`, `N_I = s·(1 + eK t)` with `s = (e+1)/4`, each cofactor is a prime `≡ 1 (mod e)`
   larger than `s`, so for `ab ∣ N_T` we get `a ≡ a'`, `b ≡ b' (mod e)` with `a'b' ∣ s`
   (`reduce`), and `0 < a' + b' ≤ s + 1 < e` (`not_dvd_add`). For `e ≢ 3 (mod 4)` there is no witness
   at all when `p ≡ 1 (mod 4)` (`noWitness_of_mod4`). The primality of `p` is not used by the
   algebra; Hypothesis H supplies it and the primality of the cofactors.

   `HypH cs` says that `1 + c·t` is prime for all `c ∈ cs` for arbitrarily large `t`. For our forms
   this is exactly the conclusion of Hypothesis H: each form `1 + c·t` has `c > 0` (irreducible, positive
   leading coefficient), and the product has no fixed prime divisor since every form is `1` at `t = 0`
   (`forms_admissible`).
-/

namespace ErdosStrausOptimality
namespace CondFamilies

/-! ### 1. The conditions and Lemma 1 -/

/-- `C(II, e, a)` for `n`: `4 ∣ n + e`, `a ∣ N = (n + e)/4`, and `N/a` has a divisor `d ≡ −a (mod e)`. -/
def CondII (e a n : ℕ) : Prop :=
  4 ∣ n + e ∧ a ∣ (n + e) / 4 ∧ ∃ d, d ∣ (n + e) / 4 / a ∧ e ∣ a + d

/-- `C(I, e, a)` for `n`: `4 ∣ e n + 1`, `a ∣ N = (e n + 1)/4`, and `N/a` has a divisor
`d ≡ −a (mod e)`. -/
def CondI (e a n : ℕ) : Prop :=
  4 ∣ e * n + 1 ∧ a ∣ (e * n + 1) / 4 ∧ ∃ d, d ∣ (e * n + 1) / 4 / a ∧ e ∣ a + d

/-- Unpack `a ∣ N`, `d ∣ N/a` with `4N = X > 0` into `X = 4·a·d·k` and `d > 0`. -/
private theorem unpack {X a d : ℕ} (hX : 0 < X) (ha : 0 < a) (h4 : 4 ∣ X) (haN : a ∣ X / 4)
    (hd : d ∣ X / 4 / a) : 0 < d ∧ ∃ k, 4 * a * d * k = X := by
  obtain ⟨N, hN⟩ := h4
  have hN' : X / 4 = N := by omega
  rw [hN'] at haN hd
  obtain ⟨m, hm⟩ := haN
  rw [hm, Nat.mul_div_cancel_left m ha] at hd
  obtain ⟨k, hk⟩ := hd
  refine ⟨?_, k, by rw [hN, hm, hk]; ring⟩
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h; simp at hk; subst hk; simp at hm; omega
  · exact h

/-- **Lemma 1, Type II.** `C(II, e, a)` with divisor `d` gives the kind-2 witness `(2, a, d, e)`
at modulus `4ad`. -/
theorem witOK_of_condII {n e a d : ℕ} (he : 0 < e) (ha : 0 < a) (h4 : 4 ∣ n + e)
    (haN : a ∣ (n + e) / 4) (hd : d ∣ (n + e) / 4 / a) (hed : e ∣ a + d) :
    witOK (n % (4 * a * d)) (4 * a * d) (2, a, d, e) = true := by
  obtain ⟨hd0, k, hk⟩ := unpack (by omega) ha h4 haN hd
  obtain ⟨c, hc⟩ := hed
  exact witOK_of_typeII (c := c) (d := k) ha hd0 he hk (by rw [hc]; ring)

/-- **Lemma 1, Type I.** `C(I, e, a)` with divisor `d` gives the kind-1 witness
`(1, a, d, (a + d)/e)` at modulus `4ad(a + d)/e`. -/
theorem witOK_of_condI {n e a d : ℕ} (ha : 0 < a) (h4 : 4 ∣ e * n + 1)
    (haN : a ∣ (e * n + 1) / 4) (hd : d ∣ (e * n + 1) / 4 / a) (hed : e ∣ a + d) :
    witOK (n % (4 * a * d * ((a + d) / e))) (4 * a * d * ((a + d) / e))
      (1, a, d, (a + d) / e) = true := by
  obtain ⟨hd0, k, hk⟩ := unpack (by omega) ha h4 haN hd
  have hce : (a + d) / e * e = a + d := Nat.div_mul_cancel hed
  have hc0 : 0 < (a + d) / e := by
    rcases Nat.eq_zero_or_pos ((a + d) / e) with h | h
    · rw [h] at hce; omega
    · exact h
  exact witOK_of_typeI (d := k) (e := e) ha hd0 hc0 (by rw [hk]; ring) hce

/-- Lemma 1 as an existence statement: `C(II, e, a)` gives a kind-2 witness using `e`. -/
theorem exists_witOK_of_condII {n e a : ℕ} (he : 0 < e) (ha : 0 < a) (h : CondII e a n) :
    ∃ M d, 0 < M ∧ witOK (n % M) M (2, a, d, e) = true := by
  obtain ⟨h4, haN, d, hd, hed⟩ := h
  obtain ⟨hd0, -⟩ := unpack (by omega) ha h4 haN hd
  exact ⟨_, d, by positivity, witOK_of_condII he ha h4 haN hd hed⟩

/-- Lemma 1 as an existence statement: `C(I, e, a)` gives a kind-1 witness `(1, a, d, c)` with
`c·e = a + d`. -/
theorem exists_witOK_of_condI {n e a : ℕ} (ha : 0 < a) (h : CondI e a n) :
    ∃ M d c, 0 < M ∧ c * e = a + d ∧ witOK (n % M) M (1, a, d, c) = true := by
  obtain ⟨h4, haN, d, hd, hed⟩ := h
  obtain ⟨hd0, -⟩ := unpack (by omega) ha h4 haN hd
  have hce : (a + d) / e * e = a + d := Nat.div_mul_cancel hed
  have hc0 : 0 < (a + d) / e := by
    rcases Nat.eq_zero_or_pos ((a + d) / e) with h | h
    · rw [h] at hce; omega
    · exact h
  exact ⟨_, d, _, by positivity, hce, witOK_of_condI ha h4 haN hd hed⟩

/-- **Lemma 1 ⇒ ES (Type II).** For every `n > 0`, `C(II, e, a)` gives `ES n`. -/
theorem ES_of_condII {n e a : ℕ} (hn : 0 < n) (he : 0 < e) (ha : 0 < a) (h : CondII e a n) :
    ES n := by
  obtain ⟨M, d, -, hw⟩ := exists_witOK_of_condII he ha h
  exact witOK_sound hn hw

/-- **Lemma 1 ⇒ ES (Type I).** For every `n > 0`, `C(I, e, a)` gives `ES n`. -/
theorem ES_of_condI {n e a : ℕ} (hn : 0 < n) (ha : 0 < a) (h : CondI e a n) :
    ES n := by
  obtain ⟨M, d, c, -, -, hw⟩ := exists_witOK_of_condI ha h
  exact witOK_sound hn hw

/-! ### 2. Witnesses using a given `e` -/

/-- `n` has no `witOK` witness using `e`: no kind-2 witness `(2, a, b, e)` and no kind-1 witness
`(1, a, b, c)` with `c·e = a + b`, at any modulus `M`. (`witOK` rejects every other kind.) -/
def NoWitnessWith (n e : ℕ) : Prop :=
  (∀ M a b, ¬ witOK (n % M) M (2, a, b, e) = true) ∧
  (∀ M a b c, c * e = a + b → ¬ witOK (n % M) M (1, a, b, c) = true)

/-- What a kind-2 witness says about `n` itself. -/
theorem typeII_of_witOK {n M a b e : ℕ} (h : witOK (n % M) M (2, a, b, e) = true) :
    0 < a ∧ 0 < b ∧ e ∣ a + b ∧ 4 * a * b ∣ n + e := by
  simp only [witOK, Wit.modulus, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    ite_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, -⟩, hM⟩, hdiv, hm⟩ := h
  refine ⟨ha, hb, Nat.dvd_of_mod_eq_zero hdiv, Nat.dvd_of_mod_eq_zero ?_⟩
  rw [Nat.add_mod, ← Nat.mod_mod_of_dvd n (Nat.dvd_of_mod_eq_zero hM), ← Nat.add_mod]
  exact hm

/-- What a kind-1 witness says about `n` itself. -/
theorem typeI_of_witOK {n M a b c : ℕ} (h : witOK (n % M) M (1, a, b, c) = true) :
    0 < a ∧ 0 < b ∧ 0 < c ∧ 4 * a * b * c ∣ n * (a + b) + c := by
  simp only [witOK, Wit.modulus, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hc⟩, hM⟩, h⟩ := h
  simp only [show ¬ (1 = 2) by decide, ite_false] at h hM
  have h' : (n % M * (a + b) + c) % (4 * a * b * c) = 0 := by simpa using h
  refine ⟨ha, hb, hc, Nat.dvd_of_mod_eq_zero ?_⟩
  rw [Nat.add_mod, Nat.mul_mod, ← Nat.mod_mod_of_dvd n (Nat.dvd_of_mod_eq_zero hM),
    ← Nat.mul_mod, ← Nat.add_mod]
  exact h'

/-- A kind-1 witness using `e` gives `4ab ∣ e n + 1`. -/
theorem typeI_dvd {n M a b c e : ℕ} (h : witOK (n % M) M (1, a, b, c) = true)
    (hce : c * e = a + b) : 0 < a ∧ 0 < b ∧ 4 * a * b ∣ e * n + 1 := by
  obtain ⟨ha, hb, hc, hd⟩ := typeI_of_witOK h
  refine ⟨ha, hb, ?_⟩
  have : 4 * a * b * c ∣ (e * n + 1) * c := by
    rw [show (e * n + 1) * c = n * (c * e) + c by ring, hce]; exact hd
  exact Nat.dvd_of_mul_dvd_mul_right hc this

/-- For `n ≡ 1 (mod 4)`, a witness using `e` forces `e ≡ 3 (mod 4)`. -/
theorem noWitness_of_mod4 {n e : ℕ} (hn : n % 4 = 1) (he : e % 4 ≠ 3) : NoWitnessWith n e := by
  refine ⟨fun M a b h => ?_, fun M a b c hce h => ?_⟩
  · obtain ⟨-, -, -, h4⟩ := typeII_of_witOK h
    have : 4 ∣ n + e := Nat.dvd_trans ⟨a * b, by ring⟩ h4
    omega
  · obtain ⟨-, -, h4⟩ := typeI_dvd h hce
    have h4' : (e * n + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ⟨a * b, by ring⟩ h4)
    have : e * n % 4 = e % 4 * (n % 4) % 4 := Nat.mul_mod _ _ _
    rw [hn, Nat.mul_one, Nat.mod_mod] at this
    omega

/-! ### 3. The divisor structure of the cofactors (unconditional) -/

/-- If `ab ∣ s·f` with `f` prime, `f ≡ 1 (mod e)`, then `a ≡ a'`, `b ≡ b' (mod e)` with `a'b' ∣ s`. -/
theorem reduce {s f e a b : ℕ} (hf : f.Prime) (hfe : f % e = 1) (ha : 0 < a) (hb : 0 < b)
    (hab : a * b ∣ s * f) :
    ∃ a' b', 0 < a' ∧ 0 < b' ∧ a' * b' ∣ s ∧ a % e = a' % e ∧ b % e = b' % e := by
  have hmod : ∀ x, (f * x) % e = x % e := fun x => by
    rw [Nat.mul_mod, hfe, Nat.one_mul, Nat.mod_mod]
  by_cases hfa : f ∣ a
  · obtain ⟨a', rfl⟩ := hfa
    refine ⟨a', b, Nat.pos_of_mul_pos_left ha, hb, ?_, hmod a', rfl⟩
    have : f * (a' * b) ∣ f * s := by
      rw [show f * (a' * b) = f * a' * b by ring, Nat.mul_comm f s]; exact hab
    exact Nat.dvd_of_mul_dvd_mul_left hf.pos this
  by_cases hfb : f ∣ b
  · obtain ⟨b', rfl⟩ := hfb
    refine ⟨a, b', ha, Nat.pos_of_mul_pos_left hb, ?_, rfl, hmod b'⟩
    have : f * (a * b') ∣ f * s := by
      rw [show f * (a * b') = a * (f * b') by ring, Nat.mul_comm f s]; exact hab
    exact Nat.dvd_of_mul_dvd_mul_left hf.pos this
  · have hcop : Nat.Coprime (a * b) f :=
      (Nat.Coprime.mul_right (hf.coprime_iff_not_dvd.mpr hfa)
        (hf.coprime_iff_not_dvd.mpr hfb)).symm
    exact ⟨a, b, ha, hb, hcop.dvd_of_dvd_mul_right hab, rfl, rfl⟩

/-- **The key step.** If `ab ∣ s·f` with `f` a prime `≡ 1 (mod e)`, `0 < s` and `s + 1 < e`, then
`e ∤ a + b`. -/
theorem not_dvd_add {s f e a b : ℕ} (hf : f.Prime) (hfe : f % e = 1) (hs : 0 < s)
    (hse : s + 1 < e) (ha : 0 < a) (hb : 0 < b) (hab : a * b ∣ s * f) : ¬ e ∣ a + b := by
  obtain ⟨a', b', ha', hb', hdvd, hae, hbe⟩ := reduce hf hfe ha hb hab
  have hle : a' * b' ≤ s := Nat.le_of_dvd hs hdvd
  have hsum : a' + b' ≤ a' * b' + 1 := by nlinarith
  intro h
  have h0 : (a + b) % e = 0 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod, hae, hbe, ← Nat.add_mod, Nat.mod_eq_of_lt (by omega)] at h0
  omega

/-- **Divisor structure of the cofactors.** Let `e ≡ 3 (mod 4)`, `e ∣ K`, `K > 0`, `t ≥ 1` and
`p = 1 + (e+1)·K·t`. If the cofactors `1 + K t` and `1 + e K t` are prime, then `p` has no `witOK`
witness using `e`. (The primality of `p` is not needed.) Indeed `(p + e)/4 = s(1 + Kt)` and
`(ep + 1)/4 = s(1 + eKt)` with `s = (e+1)/4`, and both cofactors are primes `≡ 1 (mod e)`, `> s`. -/
theorem noWitness_of_cofactors {e K t : ℕ} (he : e % 4 = 3) (heK : e ∣ K) (hK : 0 < K)
    (ht : 0 < t) (hf : (1 + K * t).Prime) (hg : (1 + e * K * t).Prime) :
    NoWitnessWith (1 + (e + 1) * K * t) e := by
  obtain ⟨s, hs⟩ : ∃ s, e + 1 = 4 * s := ⟨(e + 1) / 4, by omega⟩
  have hs0 : 0 < s := by omega
  have hse : s + 1 < e := by omega
  have heK' : e ≤ K := Nat.le_of_dvd hK heK
  have hKt : K ≤ K * t := Nat.le_mul_of_pos_right K ht
  have h1 : 1 % e = 1 := Nat.mod_eq_of_lt (by omega)
  have hfe : (1 + K * t) % e = 1 := by
    obtain ⟨j, rfl⟩ := heK
    rw [show 1 + e * j * t = 1 + e * (j * t) by ring, Nat.add_mul_mod_self_left, h1]
  have hge : (1 + e * K * t) % e = 1 := by
    rw [show 1 + e * K * t = 1 + e * (K * t) by ring, Nat.add_mul_mod_self_left, h1]
  refine ⟨fun M a b h => ?_, fun M a b c hce h => ?_⟩
  · obtain ⟨ha, hb, hdiv, h4⟩ := typeII_of_witOK h
    have hN : 1 + (e + 1) * K * t + e = 4 * (s * (1 + K * t)) := by
      rw [show 1 + (e + 1) * K * t + e = (e + 1) * (1 + K * t) by ring, hs]; ring
    rw [hN, show 4 * a * b = 4 * (a * b) by ring] at h4
    exact not_dvd_add hf hfe hs0 hse ha hb (Nat.dvd_of_mul_dvd_mul_left (by norm_num) h4) hdiv
  · obtain ⟨ha, hb, h4⟩ := typeI_dvd h hce
    have hN : e * (1 + (e + 1) * K * t) + 1 = 4 * (s * (1 + e * K * t)) := by
      rw [show e * (1 + (e + 1) * K * t) + 1 = (e + 1) * (1 + e * K * t) by ring, hs]; ring
    rw [hN, show 4 * a * b = 4 * (a * b) by ring] at h4
    exact not_dvd_add hg hge hs0 hse ha hb (Nat.dvd_of_mul_dvd_mul_left (by norm_num) h4)
      ⟨c, by rw [← hce, Nat.mul_comm]⟩

/-! ### 4. Proposition 3 under Hypothesis H -/

/-- The elements of `E` that are `≡ 3 (mod 4)` (the only `e` a witness for `p ≡ 1 mod 4` can use). -/
def E3 (E : Finset ℕ) : Finset ℕ := E.filter (fun e => e % 4 = 3)

/-- The modulus `Q = 840 · ∏_{e ∈ E, e ≡ 3 (4)} e(e+1)`. -/
def Qf (E : Finset ℕ) : ℕ := 840 * ∏ e ∈ E3 E, e * (e + 1)

/-- The leading coefficients of the linear forms `1 + c·t`: `Q`, and for each `e ∈ E3 E`,
`Q/(e+1)` and `e·Q/(e+1)`. -/
noncomputable def forms (E : Finset ℕ) : List ℕ :=
  Qf E :: (E3 E).toList.flatMap fun e => [Qf E / (e + 1), e * (Qf E / (e + 1))]

/-- **Hypothesis H for the forms `1 + c·t`, `c ∈ cs`**: for every `T` some `t ≥ T` makes all of
them prime. A hypothesis, not an axiom; `forms_admissible` checks that for `cs = forms E` this is the
conclusion Schinzel's Hypothesis H gives. -/
def HypH (cs : List ℕ) : Prop := ∀ T : ℕ, ∃ t, T ≤ t ∧ ∀ c ∈ cs, (1 + c * t).Prime

theorem Qf_pos (E : Finset ℕ) : 0 < Qf E := by
  unfold Qf
  refine Nat.mul_pos (by norm_num) (Finset.prod_pos fun e he => ?_)
  have : e % 4 = 3 := (Finset.mem_filter.mp he).2
  have : 0 < e := by omega
  positivity

/-- For `e ∈ E3 E`: `Q = (e+1)·K` with `e ∣ K` and `K > 0`. -/
theorem Qf_split {E : Finset ℕ} {e : ℕ} (he : e ∈ E3 E) :
    Qf E = (e + 1) * (Qf E / (e + 1)) ∧ e ∣ Qf E / (e + 1) ∧ 0 < Qf E / (e + 1) := by
  obtain ⟨R, hR⟩ := Finset.dvd_prod_of_mem (fun e => e * (e + 1)) he
  have hQ : Qf E = (e + 1) * (840 * e * R) := by unfold Qf; rw [hR]; ring
  have hK : Qf E / (e + 1) = 840 * e * R := by rw [hQ, Nat.mul_div_cancel_left _ (by omega)]
  have hpos := Qf_pos E
  refine ⟨by rw [hK, ← hQ], ⟨840 * R, by rw [hK]; ring⟩, ?_⟩
  rw [hK]; rw [hQ] at hpos; exact Nat.pos_of_mul_pos_left hpos

/-- The forms are admissible for Hypothesis H: positive leading coefficients (so each `1 + c·t` is
irreducible with positive leading coefficient), and no prime divides all values of the product
(at `t = 0` every form is `1`). -/
theorem forms_admissible (E : Finset ℕ) :
    (∀ c ∈ forms E, 0 < c) ∧ ∀ ℓ, ℓ.Prime → ∃ t, ∀ c ∈ forms E, ¬ ℓ ∣ 1 + c * t := by
  refine ⟨fun c hc => ?_, fun ℓ hℓ => ⟨0, fun c _ h => hℓ.one_lt.ne' (Nat.dvd_one.mp (by simpa using h))⟩⟩
  simp only [forms, List.mem_cons, List.mem_flatMap, Finset.mem_toList, 
    List.not_mem_nil, or_false] at hc
  rcases hc with rfl | ⟨e, he, rfl | rfl⟩
  · exact Qf_pos E
  · exact (Qf_split he).2.2
  · have : 0 < e := by have := (Finset.mem_filter.mp he).2; omega
    exact Nat.mul_pos this (Qf_split he).2.2

/-- **Proposition 3 (conditional on Hypothesis H for `forms E`).** For every finite `E ⊆ ℕ` there
are infinitely many primes `p ≡ 1 (mod 24)` in Mordell's classes mod 840 with no `witOK` witness of
either kind using any `e ∈ E`. -/
theorem prop3 (E : Finset ℕ) (hH : HypH (forms E)) :
    Set.Infinite {p : ℕ | p.Prime ∧ p % 24 = 1 ∧ p % 840 ∈ EXC ∧ ∀ e ∈ E, NoWitnessWith p e} := by
  refine Set.infinite_of_forall_exists_gt fun B => ?_
  obtain ⟨t, hBt, hprime⟩ := hH (B + 1)
  have hQ := Qf_pos E
  obtain ⟨P, hP⟩ : 840 ∣ Qf E := ⟨_, rfl⟩
  have hmod : (1 + Qf E * t) % 840 = 1 := by
    rw [hP, show 1 + 840 * P * t = 1 + 840 * (P * t) by ring, Nat.add_mul_mod_self_left]
  refine ⟨1 + Qf E * t, ⟨hprime _ (List.mem_cons_self ..), by omega, by rw [hmod]; decide,
    fun e he => ?_⟩, by nlinarith⟩
  by_cases h3 : e % 4 = 3
  · have he3 : e ∈ E3 E := Finset.mem_filter.mpr ⟨he, h3⟩
    obtain ⟨hsplit, heK, hK⟩ := Qf_split he3
    have hmem : ∀ c, c = Qf E / (e + 1) ∨ c = e * (Qf E / (e + 1)) → c ∈ forms E := by
      intro c hc
      simp only [forms, List.mem_cons, List.mem_flatMap, Finset.mem_toList,
        List.not_mem_nil, or_false]
      exact Or.inr ⟨e, he3, hc⟩
    have hf := hprime _ (hmem _ (Or.inl rfl))
    have hg := hprime _ (hmem _ (Or.inr rfl))
    have hp : 1 + Qf E * t = 1 + (e + 1) * (Qf E / (e + 1)) * t := by rw [← hsplit]
    rw [hp]
    exact noWitness_of_cofactors h3 heK hK (by omega) hf hg
  · exact noWitness_of_mod4 (by omega) h3

/-- **Corollary.** Under the same hypothesis, infinitely many such primes satisfy no condition
`C(II, e, a)` or `C(I, e, a)` with `e ∈ E` (`e, a > 0`): no finite list of these conditions covers
all primes in Mordell's classes. -/
theorem prop3_no_cond (E : Finset ℕ) (hH : HypH (forms E)) :
    Set.Infinite {p : ℕ | p.Prime ∧ p % 24 = 1 ∧ p % 840 ∈ EXC ∧
      ∀ e ∈ E, 0 < e → ∀ a, 0 < a → ¬ CondII e a p ∧ ¬ CondI e a p} := by
  refine (prop3 E hH).mono fun p hp => ?_
  obtain ⟨hp, h24, hexc, hno⟩ := hp
  refine ⟨hp, h24, hexc, fun e he he0 a ha => ?_⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨M, d, -, hw⟩ := exists_witOK_of_condII he0 ha h
    exact (hno e he).1 M a d hw
  · obtain ⟨M, d, c, -, hce, hw⟩ := exists_witOK_of_condI ha h
    exact (hno e he).2 M a d c hce hw

end CondFamilies
end ErdosStrausOptimality
