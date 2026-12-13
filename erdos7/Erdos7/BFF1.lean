import Erdos7.Shearer

/-!
# Berger–Felzenbaum–Fraenkel's condition I (Brief 106)

M. A. Berger, A. Felzenbaum, A. S. Fraenkel, *Necessary condition for the existence of an incongruent covering
system with odd moduli*, Acta Arith. 45 (1986) 375–379. Written out in `notes/e7/bff.md` §8 (branch
`research-notes`).

Let `S` be a covering system with distinct moduli `> 1` and lcm `L = ∏ p ^ s_p`. Put
`x̄_p = (p ^ s_p - 1) / ((p - 2) p ^ s_p + 1)` and `ψ(L) = ∏ (1 + x̄_p) - ∑ x̄_p - 1`. Then **`ψ(L) ≥ 1`**
(`bff1`). (Oddness is not needed for this inequality.)

Proof (our own write-up of BFF's argument, in the CRT picture). For each prime `p ∣ L` let `T_p` be the residues
mod `q_p = p ^ s_p` that avoid every class whose modulus divides `q_p`; at most one class per modulus `p ^ k`, so
`t_p = |T_p| ≥ q_p - (p ^ s_p - 1)/(p - 1) > 0`. The product set `𝒮 = {x < L : x mod q_p ∈ T_p ∀ p}` has `∏ t_p`
elements (CRT) and is covered by the classes whose modulus is not a prime power. A class with modulus `m` meets
`𝒮` in at most `∏ t_p · G(m)` points, `G(m) = ∏_{p ∣ m} p ^ (s_p - v_p m) / t_p`, `G` multiplicative, so with
distinct moduli `1 ≤ ∑_{d ∣ L, d not 1 or a prime power} G(d) = ∏ (1 + X_p) - 1 - ∑ X_p` with `X_p ≤ x̄_p`.
-/

namespace Erdos7

open Finset

set_option linter.unusedSectionVars false

/-! ## CRT for a family of periodic predicates -/

theorem Periodic.of_dvd {n M : ℕ} {P : ℕ → Prop} (h : Periodic n P) (hd : n ∣ M) : Periodic M P := by
  obtain ⟨k, rfl⟩ := hd; exact h.mul k

/-- **CRT count for a family.** For pairwise coprime periods `q i` and predicates `f i` of period `q i`, the number
of `x < ∏ q i` satisfying every `f i` is `∏ #{x < q i : f i x}`. -/
theorem card_filter_forall_crt {ι : Type*} [DecidableEq ι] (q : ι → ℕ) (f : ι → ℕ → Prop)
    [∀ i, DecidablePred (f i)] (P : Finset ι) (hq : ∀ i ∈ P, 0 < q i)
    (hpc : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Nat.Coprime (q i) (q j)) (hf : ∀ i ∈ P, Periodic (q i) (f i)) :
    ((range (∏ i ∈ P, q i)).filter (fun x => ∀ i ∈ P, f i x)).card =
      ∏ i ∈ P, ((range (q i)).filter (f i)).card := by
  induction P using Finset.induction_on with
  | empty =>
    rw [prod_empty, prod_empty, Finset.card_eq_one]
    exact ⟨0, by ext x; simp only [mem_filter, mem_range, mem_singleton, Finset.notMem_empty,
      IsEmpty.forall_iff, implies_true, and_true]; omega⟩
  | insert v T hvT ih =>
    have hqT : ∀ i ∈ T, 0 < q i := fun i hi => hq i (mem_insert_of_mem hi)
    have hpcT : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Nat.Coprime (q i) (q j) :=
      fun i hi j hj hij => hpc i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij
    have hfT : ∀ i ∈ T, Periodic (q i) (f i) := fun i hi => hf i (mem_insert_of_mem hi)
    have hco : Nat.Coprime (q v) (∏ i ∈ T, q i) := Nat.Coprime.prod_right fun u hu =>
      hpc v (mem_insert_self _ _) u (mem_insert_of_mem hu) (fun h => hvT (h ▸ hu))
    have pT : Periodic (∏ i ∈ T, q i) (fun x => ∀ i ∈ T, f i x) := by
      intro x
      exact forall₂_congr fun i hi => ((hfT i hi).of_dvd (Finset.dvd_prod_of_mem _ hi)) x
    have hfilt : (range (∏ i ∈ insert v T, q i)).filter (fun x => ∀ i ∈ insert v T, f i x) =
        (range (q v * ∏ i ∈ T, q i)).filter (fun x => f v x ∧ ∀ i ∈ T, f i x) := by
      rw [prod_insert hvT]
      apply Finset.filter_congr
      intro x _
      simp only [Finset.forall_mem_insert]
    rw [hfilt, card_filter_and_crt hco (hq v (mem_insert_self _ _)) (Finset.prod_pos hqT)
      (hf v (mem_insert_self _ _)) pT, ih hqT hpcT hfT, prod_insert hvT]

/-- A class mod `m` has `M / m` members in `[0, M)` when `m ∣ M`. -/
theorem card_inClass_range_dvd {m M : ℕ} (hm : 0 < m) (h : m ∣ M) (a : ℤ) :
    ((range M).filter (InClass m a)).card = M / m := by
  obtain ⟨k, rfl⟩ := h
  rw [card_filter_range_mul (inClass_periodic a (dvd_refl m)), card_inClass_range hm,
    Nat.mul_div_cancel_left _ hm, mul_one]

/-! ## Membership in a class, prime by prime -/

/-- For `m ∣ L`, `L ≠ 0`: `x ≡ a (mod m)` iff `x ≡ a (mod p ^ v_p(m))` for every prime `p ∣ L`. -/
theorem inClass_iff_forall_primeFactors {m L : ℕ} (hL : L ≠ 0) (hm : m ∣ L) (a : ℤ) (x : ℕ) :
    InClass m a x ↔ ∀ p ∈ L.primeFactors, InClass (p ^ m.factorization p) a x := by
  have hm0 : m ≠ 0 := fun h => hL (Nat.eq_zero_of_zero_dvd (h ▸ hm))
  constructor
  · intro h p _
    exact Int.ModEq.of_dvd (by exact_mod_cast Nat.ordProj_dvd m p) h
  · intro h
    unfold InClass at h ⊢
    rw [Int.modEq_iff_dvd]
    rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    rcases Nat.eq_zero_or_pos (a - x).natAbs with h0 | h0
    · rw [h0]; exact dvd_zero _
    rw [← Nat.factorization_prime_le_iff_dvd hm0 h0.ne']
    intro p hp
    by_cases hpm : p ∣ m
    · have hpL : p ∈ L.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm.trans hm, hL⟩
      have := Int.modEq_iff_dvd.mp (h p hpL)
      rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast] at this
      exact (hp.pow_dvd_iff_le_factorization h0.ne').mp this
    · rw [Nat.factorization_eq_zero_of_not_dvd hpm]; exact Nat.zero_le _


/-! ## The slab complement for one prime -/

namespace CongSys

variable (S : CongSys)

/-- `x` avoids every class of `S` whose modulus divides `Q`. -/
def AvoidDvd (Q x : ℕ) : Prop := ∀ j, S.m j ∣ Q → ¬ InClass (S.m j) (S.a j) x

instance (Q : ℕ) : DecidablePred (S.AvoidDvd Q) := fun x => by unfold AvoidDvd; infer_instance

/-- `t_Q`: residues mod `Q` avoiding every class whose modulus divides `Q`. -/
def tq (Q : ℕ) : ℕ := ((range Q).filter (S.AvoidDvd Q)).card

theorem avoidDvd_periodic (Q : ℕ) : Periodic Q (S.AvoidDvd Q) := by
  intro x
  exact forall_congr' fun j => imp_congr_right fun hj => not_congr ((inClass_periodic _ hj) x)

/-- With distinct moduli `> 1`, at most one class per modulus `p ^ k`, so `p ^ s ≤ t + ∑_{i<s} p ^ i`. -/
theorem pow_le_tq_add (hA : S.Admissible) {p : ℕ} (s : ℕ) (hp : p.Prime) :
    p ^ s ≤ S.tq (p ^ s) + ∑ i ∈ range s, p ^ i := by
  have hQ : 0 < p ^ s := pow_pos hp.pos s
  have h1 := Finset.card_filter_add_card_filter_not (s := range (p ^ s)) (S.AvoidDvd (p ^ s))
  rw [card_range] at h1
  have h2 : ((range (p ^ s)).filter (fun x => ¬ S.AvoidDvd (p ^ s) x)).card ≤
      ∑ j ∈ univ.filter (fun j => S.m j ∣ p ^ s), p ^ s / S.m j := by
    calc _ ≤ ((univ.filter (fun j => S.m j ∣ p ^ s)).biUnion
          (fun j => (range (p ^ s)).filter (InClass (S.m j) (S.a j)))).card := by
          apply card_le_card
          intro x hx
          simp only [mem_filter, mem_range, AvoidDvd, not_forall, not_not] at hx
          obtain ⟨hx, j, hj, hin⟩ := hx
          simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_range]
          exact ⟨j, hj, hx, hin⟩
      _ ≤ _ := card_biUnion_le.trans (le_of_eq (sum_congr rfl fun j hj =>
          card_inClass_range_dvd (by have := hA.2 j; omega) (mem_filter.mp hj).2 _))
  have h3 : ∑ j ∈ univ.filter (fun j => S.m j ∣ p ^ s), p ^ s / S.m j ≤ ∑ i ∈ range s, p ^ i := by
    calc _ = ∑ d ∈ (univ.filter (fun j => S.m j ∣ p ^ s)).image S.m, p ^ s / d :=
          (sum_image fun i _ j _ h => hA.1 h).symm
      _ ≤ ∑ d ∈ (p ^ s).divisors.erase 1, p ^ s / d := by
          apply sum_le_sum_of_subset
          intro d hd
          simp only [mem_image, mem_filter, mem_univ, true_and] at hd
          obtain ⟨j, hj, rfl⟩ := hd
          exact mem_erase.mpr ⟨(hA.2 j).ne', Nat.mem_divisors.mpr ⟨hj, hQ.ne'⟩⟩
      _ = ∑ i ∈ range s, p ^ i := by
          have e1 := add_sum_erase (p ^ s).divisors (fun d => p ^ s / d)
            (Nat.one_mem_divisors.mpr hQ.ne')
          have e2 : ∑ d ∈ (p ^ s).divisors, p ^ s / d = ∑ d ∈ (p ^ s).divisors, d :=
            Nat.sum_div_divisors (p ^ s) (fun d => d)
          have e3 : ∑ d ∈ (p ^ s).divisors, d = ∑ i ∈ range s, p ^ i + p ^ s := by
            rw [Nat.sum_divisors_prime_pow hp, sum_range_succ]
          simp only [Nat.div_one] at e1
          omega
  unfold tq
  omega

theorem tq_pos (hA : S.Admissible) {p : ℕ} (s : ℕ) (hp : p.Prime) : 0 < S.tq (p ^ s) := by
  have h1 := S.pow_le_tq_add hA s hp
  have h2 : ∑ i ∈ range s, p ^ i < p ^ s := Nat.geomSum_lt hp.two_le (fun k hk => mem_range.mp hk)
  omega

end CongSys

/-! ## A multiplicative weight on divisors -/

/-- `∏_{p ∣ d} w p (v_p d)`. -/
noncomputable def factProd (w : ℕ → ℕ → ℚ) (d : ℕ) : ℚ := d.factorization.prod w

theorem factProd_mul (w : ℕ → ℕ → ℚ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : Nat.Coprime a b) :
    factProd w (a * b) = factProd w a * factProd w b := by
  unfold factProd
  rw [Nat.factorization_mul ha hb, Finsupp.prod_add_index_of_disjoint]
  rw [Nat.support_factorization, Nat.support_factorization]
  exact hab.disjoint_primeFactors

theorem factProd_one (w : ℕ → ℕ → ℚ) : factProd w 1 = 1 := by simp [factProd]

theorem factProd_prime_pow (w : ℕ → ℕ → ℚ) (hw : ∀ p, w p 0 = 1) {p : ℕ} (hp : p.Prime) (i : ℕ) :
    factProd w (p ^ i) = w p i := by
  unfold factProd
  rw [hp.factorization_pow, Finsupp.prod_single_index (hw p)]

theorem factProd_eq_prod_of_subset (w : ℕ → ℕ → ℚ) (hw : ∀ p, w p 0 = 1) {d : ℕ} {P : Finset ℕ}
    (h : d.primeFactors ⊆ P) : factProd w d = ∏ p ∈ P, w p (d.factorization p) := by
  unfold factProd
  exact Finsupp.prod_of_support_subset _ (by rw [Nat.support_factorization]; exact h) w (fun p _ => hw p)

/-- `∑_{d ∣ L} G(d) = ∏_{p ∣ L} ∑_{i ≤ v_p L} w p i` (multiplicativity). -/
theorem sum_divisors_factProd (w : ℕ → ℕ → ℚ) (hw : ∀ p, w p 0 = 1) {L : ℕ} (hL : L ≠ 0) :
    ∑ d ∈ L.divisors, factProd w d =
      ∏ p ∈ L.primeFactors, ∑ i ∈ range (L.factorization p + 1), w p i := by
  let G : ArithmeticFunction ℚ := ⟨fun d => if d = 0 then 0 else factProd w d, by simp⟩
  have hGd : ∀ d, d ≠ 0 → G d = factProd w d := fun d hd => by simp [G, hd]
  have hG : G.IsMultiplicative := by
    refine ⟨?_, ?_⟩
    · rw [hGd 1 one_ne_zero, factProd_one]
    · intro a b hab
      by_cases ha : a = 0
      · subst ha; simp [G]
      by_cases hb : b = 0
      · subst hb; simp [G]
      rw [hGd _ (mul_ne_zero ha hb), hGd _ ha, hGd _ hb, factProd_mul w ha hb hab]
  have hGZ := hG.mul (ArithmeticFunction.isMultiplicative_zeta.natCast (R := ℚ))
  have e1 : (G * (ArithmeticFunction.zeta : ArithmeticFunction ℚ)) L = ∑ d ∈ L.divisors, factProd w d := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    exact sum_congr rfl fun d hd => hGd d (Nat.pos_of_mem_divisors hd).ne'
  rw [← e1, ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ hGZ hL, Finsupp.prod,
    Nat.support_factorization]
  refine prod_congr rfl fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hpp]
  exact sum_congr rfl fun i _ => by
    rw [hGd _ (pow_ne_zero _ hpp.ne_zero), factProd_prime_pow w hw hpp]


/-! ## `ψ` and its monotonicity -/

/-- `ψ_P(X) = ∏_{p∈P} (1 + X p) - ∑_{p∈P} X p - 1`. -/
def psiOf (P : Finset ℕ) (X : ℕ → ℚ) : ℚ := ∏ p ∈ P, (1 + X p) - ∑ p ∈ P, X p - 1

/-- `ψ` is monotone in each coordinate on `X ≥ 0`. -/
theorem psiOf_mono (P : Finset ℕ) {X Y : ℕ → ℚ} (h0 : ∀ p ∈ P, 0 ≤ X p) (h1 : ∀ p ∈ P, X p ≤ Y p) :
    psiOf P X ≤ psiOf P Y := by
  unfold psiOf
  suffices H : (∏ p ∈ P, (1 + X p) - ∑ p ∈ P, X p ≤ ∏ p ∈ P, (1 + Y p) - ∑ p ∈ P, Y p) ∧
      1 ≤ ∏ p ∈ P, (1 + X p) ∧ ∏ p ∈ P, (1 + X p) ≤ ∏ p ∈ P, (1 + Y p) by linarith [H.1]
  induction P using Finset.induction_on with
  | empty => simp
  | insert a T haT ih =>
    obtain ⟨i1, i2, i3⟩ :=
      ih (fun p hp => h0 p (mem_insert_of_mem hp)) (fun p hp => h1 p (mem_insert_of_mem hp))
    have ha0 := h0 a (mem_insert_self _ _)
    have ha1 := h1 a (mem_insert_self _ _)
    rw [prod_insert haT, prod_insert haT, sum_insert haT, sum_insert haT]
    have k1 : X a * (∏ p ∈ T, (1 + X p) - 1) ≤ Y a * (∏ p ∈ T, (1 + Y p) - 1) :=
      mul_le_mul ha1 (by linarith) (by linarith) (by linarith)
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- BFF's `x̄ = (p ^ s - 1) / ((p - 2) p ^ s + 1)`. -/
def xbar (p s : ℕ) : ℚ := ((p : ℚ) ^ s - 1) / (((p : ℚ) - 2) * (p : ℚ) ^ s + 1)

/-- `ψ(n)` (BFF 1986): `∏_{p ∣ n} (1 + x̄_p) - ∑ x̄_p - 1` with `s = v_p(n)`. -/
noncomputable def psiN (n : ℕ) : ℚ := psiOf n.primeFactors (fun p => xbar p (n.factorization p))

theorem xbar_nonneg {p : ℕ} (hp : 2 ≤ p) (s : ℕ) : 0 ≤ xbar p s := by
  have h2 : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have h1 : (1 : ℚ) ≤ (p : ℚ) ^ s := one_le_pow₀ (by linarith)
  unfold xbar
  apply div_nonneg (by linarith)
  nlinarith

/-- From `p ^ s ≤ t + ∑_{i<s} p ^ i`: `(∑_{i<s} p ^ i) / t ≤ x̄`. -/
theorem geom_div_le_xbar {p s t : ℕ} (hp : p.Prime) (ht : p ^ s ≤ t + ∑ i ∈ range s, p ^ i) :
    (∑ i ∈ range s, (p : ℚ) ^ i) / t ≤ xbar p s := by
  have hp1 : (p : ℚ) ≠ 1 := by exact_mod_cast hp.one_lt.ne'
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hps : (1 : ℚ) ≤ (p : ℚ) ^ s := one_le_pow₀ (by linarith)
  have htq : (p : ℚ) ^ s ≤ t + ∑ i ∈ range s, (p : ℚ) ^ i := by exact_mod_cast ht
  set α := ∑ i ∈ range s, (p : ℚ) ^ i with hαdef
  have hα : α * ((p : ℚ) - 1) = (p : ℚ) ^ s - 1 := by
    rw [hαdef, geom_sum_eq hp1 s]; field_simp
  have hα0 : 0 ≤ α := sum_nonneg fun i _ => by positivity
  have hden : 0 < ((p : ℚ) - 2) * (p : ℚ) ^ s + 1 := by nlinarith
  have key : ((p : ℚ) ^ s - α) * ((p : ℚ) - 1) = ((p : ℚ) - 2) * (p : ℚ) ^ s + 1 := by linear_combination -hα
  have hpos : 0 < (p : ℚ) ^ s - α := by
    by_contra hc
    push Not at hc
    nlinarith
  calc α / t ≤ α / ((p : ℚ) ^ s - α) := div_le_div_of_nonneg_left hα0 hpos (by linarith)
    _ = xbar p s := by
      unfold xbar
      rw [div_eq_div_iff hpos.ne' hden.ne']
      linear_combination ((p : ℚ) ^ s - α) * hα - α * key


/-! ## BFF condition I -/

/-- **BFF 1986, condition I** (Berger–Felzenbaum–Fraenkel, Acta Arith. 45 (1986) 375–379; our proof, in the CRT
picture of `notes/e7/bff.md` §1, §4, §5, §8). If `S` covers `ℤ` with distinct moduli `> 1`, then
`ψ(lcm) ≥ 1`. -/
theorem bff1 (S : CongSys) (hS : S.Covers) (hA : S.Admissible) : 1 ≤ psiN S.lcmModuli := by
  classical
  set L := S.lcmModuli with hLdef
  have hL : L ≠ 0 := (lcm_pos (m := S.m) (T := univ) fun i _ => by have := hA.2 i; omega).ne'
  set P := L.primeFactors with hPdef
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have htpos : ∀ p ∈ P, 0 < S.tq (p ^ L.factorization p) := fun p hp => S.tq_pos hA _ (hPp p hp)
  have hLq : ∏ p ∈ P, p ^ L.factorization p = L := by
    have := Nat.prod_factorization_pow_eq_self hL
    rw [Finsupp.prod, Nat.support_factorization] at this; exact this
  have hqpos : ∀ p ∈ P, 0 < p ^ L.factorization p := fun p hp => pow_pos (hPp p hp).pos _
  have hqcop : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Nat.Coprime (i ^ L.factorization i) (j ^ L.factorization j) :=
    fun i hi j hj hij => Nat.coprime_pow_primes _ _ (hPp i hi) (hPp j hj) hij
  set w : ℕ → ℕ → ℚ := fun p k =>
    if k = 0 then 1 else (p : ℚ) ^ (L.factorization p - k) / (S.tq (p ^ L.factorization p) : ℚ) with hwdef
  have hw : ∀ p, w p 0 = 1 := fun p => by simp [hwdef]
  set X : ℕ → ℚ := fun p => ∑ i ∈ range (L.factorization p), w p (i + 1) with hXdef
  set tP : ℚ := ∏ p ∈ P, (S.tq (p ^ L.factorization p) : ℚ) with htPdef
  have htP : 0 < tP := prod_pos fun p hp => by exact_mod_cast htpos p hp
  -- the slab complement `𝒮`
  have hcardS : (((range L).filter (fun x => ∀ p ∈ P, S.AvoidDvd (p ^ L.factorization p) x)).card : ℚ) = tP := by
    have := card_filter_forall_crt (fun p => p ^ L.factorization p)
      (fun p => S.AvoidDvd (p ^ L.factorization p)) P hqpos hqcop (fun p _ => S.avoidDvd_periodic _)
    rw [hLq] at this
    rw [this, htPdef]; push_cast; rfl
  -- one class meets `𝒮` in at most `tP · G(m)` points
  have hclass : ∀ j, (((range L).filter (fun x => InClass (S.m j) (S.a j) x ∧
      ∀ p ∈ P, S.AvoidDvd (p ^ L.factorization p) x)).card : ℚ) ≤ tP * factProd w (S.m j) := by
    intro j
    have hmL : S.m j ∣ L := S.dvd_lcmModuli j
    have hm0 : S.m j ≠ 0 := by have := hA.2 j; omega
    have hvle : ∀ p, (S.m j).factorization p ≤ L.factorization p :=
      fun p => (Nat.factorization_le_iff_dvd hm0 hL).mpr hmL p
    have hfilt : (range L).filter (fun x => InClass (S.m j) (S.a j) x ∧
        ∀ p ∈ P, S.AvoidDvd (p ^ L.factorization p) x) =
        (range (∏ p ∈ P, p ^ L.factorization p)).filter (fun x => ∀ p ∈ P,
          (InClass (p ^ (S.m j).factorization p) (S.a j) x ∧ S.AvoidDvd (p ^ L.factorization p) x)) := by
      rw [hLq]
      apply filter_congr
      intro x _
      rw [inClass_iff_forall_primeFactors hL hmL]
      exact ⟨fun ⟨h1, h2⟩ p hp => ⟨h1 p hp, h2 p hp⟩,
        fun h => ⟨fun p hp => (h p hp).1, fun p hp => (h p hp).2⟩⟩
    rw [hfilt, card_filter_forall_crt (fun p => p ^ L.factorization p) _ P hqpos hqcop
      (fun p _ => fun x => and_congr ((inClass_periodic _ (pow_dvd_pow p (hvle p))) x)
        ((S.avoidDvd_periodic _) x))]
    rw [factProd_eq_prod_of_subset w hw (Nat.primeFactors_mono hmL hL)]
    rw [htPdef, ← prod_mul_distrib]; push_cast
    apply prod_le_prod₀ (fun p _ => by positivity)
    intro p hp
    have htp : (0 : ℚ) < S.tq (p ^ L.factorization p) := by exact_mod_cast htpos p hp
    by_cases hv : (S.m j).factorization p = 0
    · rw [hv, hw, mul_one, pow_zero]
      unfold CongSys.tq
      exact_mod_cast card_le_card fun x hx => by
        simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.2⟩
    · simp only [hwdef, hv, ite_false]
      rw [mul_div_cancel₀ _ htp.ne']
      have hpp := hPp p hp
      calc (((range (p ^ L.factorization p)).filter (fun x => InClass (p ^ (S.m j).factorization p) (S.a j) x
            ∧ S.AvoidDvd (p ^ L.factorization p) x)).card : ℚ)
          ≤ (((range (p ^ L.factorization p)).filter (InClass (p ^ (S.m j).factorization p) (S.a j))).card : ℚ) := by
            exact_mod_cast card_le_card fun x hx => by
              simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩
        _ = (p : ℚ) ^ (L.factorization p - (S.m j).factorization p) := by
            rw [card_inClass_range_dvd (pow_pos hpp.pos _) (pow_dvd_pow p (hvle p)),
              Nat.pow_div (hvle p) hpp.pos]
            push_cast; rfl
  -- the classes whose modulus is not a prime power cover `𝒮`
  set bad := univ.filter (fun j : Fin S.n => ¬ ∃ p ∈ P, S.m j ∣ p ^ L.factorization p) with hbaddef
  have hcov : (range L).filter (fun x => ∀ p ∈ P, S.AvoidDvd (p ^ L.factorization p) x) ⊆
      bad.biUnion (fun j => (range L).filter (fun x => InClass (S.m j) (S.a j) x ∧
        ∀ p ∈ P, S.AvoidDvd (p ^ L.factorization p) x)) := by
    intro x hx
    have hx' := mem_filter.mp hx
    obtain ⟨j, hj⟩ := hS x
    simp only [mem_biUnion, mem_filter, hbaddef, mem_univ, true_and]
    refine ⟨j, ?_, hx'.1, hj, hx'.2⟩
    rintro ⟨p, hp, hd⟩
    exact hx'.2 p hp j hd hj
  have hmain : tP ≤ tP * ∑ j ∈ bad, factProd w (S.m j) := by
    rw [mul_sum]
    calc tP = _ := hcardS.symm
      _ ≤ ((bad.biUnion (fun j => (range L).filter (fun x => InClass (S.m j) (S.a j) x ∧
          ∀ p ∈ P, S.AvoidDvd (p ^ L.factorization p) x))).card : ℚ) := by
          exact_mod_cast card_le_card hcov
      _ ≤ ∑ j ∈ bad, (((range L).filter (fun x => InClass (S.m j) (S.a j) x ∧
          ∀ p ∈ P, S.AvoidDvd (p ^ L.factorization p) x)).card : ℚ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ _ := sum_le_sum fun j _ => hclass j
  have h1 : 1 ≤ ∑ j ∈ bad, factProd w (S.m j) := (le_mul_iff_one_le_right htP).mp (by simpa using hmain)
  -- the divisor sum
  have hfnn : ∀ d, 0 ≤ factProd w d := by
    intro d; unfold factProd Finsupp.prod; apply prod_nonneg; intro p _
    simp only [hwdef]; split_ifs <;> positivity
  set good : Finset ℕ := insert 1 (P.biUnion fun p => (p ^ L.factorization p).divisors.erase 1) with hgooddef
  have hgood : good ⊆ L.divisors := by
    intro d hd
    simp only [hgooddef, mem_insert, mem_biUnion, mem_erase, Nat.mem_divisors] at hd
    rcases hd with rfl | ⟨p, _, _, hd, _⟩
    · exact Nat.one_mem_divisors.mpr hL
    · exact Nat.mem_divisors.mpr ⟨hd.trans (Nat.ordProj_dvd L p), hL⟩
  have hbadsum : ∑ j ∈ bad, factProd w (S.m j) ≤ ∑ d ∈ L.divisors \ good, factProd w d := by
    rw [← sum_image (fun i _ j _ h => hA.1 h)]
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd
      simp only [mem_image] at hd
      obtain ⟨j, hj, rfl⟩ := hd
      have hj' := (mem_filter.mp hj).2
      refine mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨S.dvd_lcmModuli j, hL⟩, ?_⟩
      simp only [hgooddef, mem_insert, mem_biUnion, mem_erase, Nat.mem_divisors]
      rintro (h | ⟨p, hp, -, hd, -⟩)
      · exact (hA.2 j).ne' h
      · exact hj' ⟨p, hp, hd⟩
    · intros; exact hfnn _
  have hgoodsum : ∑ d ∈ good, factProd w d = 1 + ∑ p ∈ P, X p := by
    rw [hgooddef, sum_insert (by simp), factProd_one, sum_biUnion]
    · congr 1
      refine sum_congr rfl fun p hp => ?_
      have e := add_sum_erase (p ^ L.factorization p).divisors (factProd w)
        (Nat.one_mem_divisors.mpr (hqpos p hp).ne')
      rw [Nat.sum_divisors_prime_pow (hPp p hp), sum_range_succ', factProd_one] at e
      simp only [factProd_prime_pow w hw (hPp p hp), hw] at e
      rw [hXdef]; linarith
    · intro p hp p' hp' hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro d hd hd'
      simp only [mem_erase, Nat.mem_divisors] at hd hd'
      exact hd.1 (Nat.Coprime.eq_one_of_dvd
        (Nat.Coprime.coprime_dvd_left hd.2.1 (hqcop p hp p' hp' hne)) hd'.2.1)
  have hall : ∑ d ∈ L.divisors, factProd w d = ∏ p ∈ P, (1 + X p) := by
    rw [sum_divisors_factProd w hw hL]
    refine prod_congr rfl fun p _ => ?_
    rw [sum_range_succ', hw, hXdef]; ring
  have hpsiX : 1 ≤ psiOf P X := by
    unfold psiOf
    have := hbadsum
    rw [sum_sdiff_eq_sub hgood, hgoodsum, hall] at this
    linarith
  -- `X p ≤ x̄_p`
  refine hpsiX.trans (psiOf_mono P (fun p hp => ?_) (fun p hp => ?_))
  · exact sum_nonneg fun i _ => by simp only [hwdef, Nat.succ_ne_zero, ite_false]; positivity
  · have hpp := hPp p hp
    have hX : X p = (∑ i ∈ range (L.factorization p), (p : ℚ) ^ i) / (S.tq (p ^ L.factorization p) : ℚ) := by
      rw [hXdef]; beta_reduce
      rw [← sum_range_reflect (fun i => (p : ℚ) ^ i), sum_div]
      refine sum_congr rfl fun i hi => ?_
      simp only [hwdef, Nat.succ_ne_zero, ite_false]
      congr 2
      have := mem_range.mp hi
      omega
    rw [hX]
    exact geom_div_le_xbar hpp (S.pow_le_tq_add hA _ hpp)

/-- **BFF I, contrapositive.** If `ψ(L) < 1`, no covering with distinct moduli `> 1` has lcm `L`. -/
theorem not_covers_of_psiN_lt (S : CongSys) (hA : S.Admissible) {L : ℕ} (hL : S.lcmModuli = L)
    (h : psiN L < 1) : ¬ S.Covers := fun hS => by
  have := bff1 S hS hA
  rw [hL] at this
  linarith

end Erdos7
