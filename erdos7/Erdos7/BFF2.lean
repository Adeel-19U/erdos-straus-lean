import Erdos7.BFF1
import Erdos7.BFF2Core

/-!
# Berger–Felzenbaum–Fraenkel's condition II, assembled (Brief 117)

M. A. Berger, A. Felzenbaum, A. S. Fraenkel, *Necessary condition for the existence of an incongruent covering
system with odd moduli II*, Acta Arith. 48 (1987) 73–79; written out, with the gap G1 filled, in
`notes/e7/bff.md` (branch `research-notes`). The core lemmas are in `BFF2Core.lean` (Brief 107); the CRT counting
and the multiplicative weight `factProd` are in `BFF1.lean` (Brief 106).

We work in the CRT picture of note §1 directly, with the weights of `bff1`: no explicit blocks. For each prime
`p ∣ L` a residue set `T_p` mod `q_p = p ^ v_p(L)` (note §2, §4: for `p ≠ p₁` it also avoids the enlarged classes
`a mod d` of the moduli `p₁ d`, `1 < d ∣ q_p`); the slab complement `𝒮` is their CRT product. A class of modulus
`m` meets `𝒮` in at most `|𝒮| · G(m)` points, `G` multiplicative; the classes are grouped by the support of their
modulus, the 10 two-prime supports from `{p₁,…,p₅}` form the vertices of Figure 1, and the forest lemma, the exact
pair count (`card_pair_slab`, note §6) and G1 (`multilinear_le`) give `g(w̄, z̄) ≥ 2`.
-/

namespace Erdos7

open Finset

set_option linter.unusedSectionVars false

/-! ## 1. CRT: the exact pair count on a product set (note §6) -/

theorem Periodic.and {n : ℕ} {f g : ℕ → Prop} (hf : Periodic n f) (hg : Periodic n g) :
    Periodic n (fun x => f x ∧ g x) := fun x => and_congr (hf x) (hg x)

/-- Three coprime periods: `#(f₁ f₂ h) · #(g₁ g₂ h) = #(f₁ g₂ h) · #(g₁ f₂ h)`. -/
theorem crt_exchange {Q1 Q2 Q3 : ℕ} (h12 : Nat.Coprime Q1 Q2) (h13 : Nat.Coprime Q1 Q3)
    (h23 : Nat.Coprime Q2 Q3) (hQ1 : 0 < Q1) (hQ2 : 0 < Q2) (hQ3 : 0 < Q3) {f1 g1 f2 g2 h : ℕ → Prop}
    [DecidablePred f1] [DecidablePred g1] [DecidablePred f2] [DecidablePred g2] [DecidablePred h]
    (hf1 : Periodic Q1 f1) (hg1 : Periodic Q1 g1) (hf2 : Periodic Q2 f2) (hg2 : Periodic Q2 g2)
    (hh : Periodic Q3 h) :
    ((range (Q1 * (Q2 * Q3))).filter (fun x => f1 x ∧ f2 x ∧ h x)).card *
      ((range (Q1 * (Q2 * Q3))).filter (fun x => g1 x ∧ g2 x ∧ h x)).card =
    ((range (Q1 * (Q2 * Q3))).filter (fun x => f1 x ∧ g2 x ∧ h x)).card *
      ((range (Q1 * (Q2 * Q3))).filter (fun x => g1 x ∧ f2 x ∧ h x)).card := by
  have hc : Nat.Coprime Q1 (Q2 * Q3) := Nat.Coprime.mul_right h12 h13
  have hQ23 : 0 < Q2 * Q3 := Nat.mul_pos hQ2 hQ3
  have P23 : ∀ {a : ℕ → Prop}, Periodic Q2 a → Periodic (Q2 * Q3) (fun x => a x ∧ h x) := fun ha =>
    Periodic.and (ha.of_dvd (dvd_mul_right _ _)) (hh.of_dvd (dvd_mul_left _ _))
  rw [card_filter_and_crt hc hQ1 hQ23 hf1 (P23 hf2), card_filter_and_crt hc hQ1 hQ23 hg1 (P23 hg2),
    card_filter_and_crt hc hQ1 hQ23 hf1 (P23 hg2), card_filter_and_crt hc hQ1 hQ23 hg1 (P23 hf2),
    card_filter_and_crt h23 hQ2 hQ3 hf2 hh, card_filter_and_crt h23 hQ2 hQ3 hg2 hh]
  ring

section Slab

variable {L : ℕ} (Av : ℕ → ℕ → Prop) [∀ p, DecidablePred (Av p)]

/-- `q_p = p ^ v_p(L)`. -/
abbrev qL (L p : ℕ) : ℕ := p ^ L.factorization p

/-- `∏_{p ∈ t} q_p`. -/
abbrev Qt (L : ℕ) (t : Finset ℕ) : ℕ := ∏ p ∈ t, qL L p

/-- The slab complement: `x mod q_p ∈ T_p` for every `p ∣ L`. -/
def InSlab (L : ℕ) (x : ℕ) : Prop := ∀ p ∈ L.primeFactors, Av p x

instance : DecidablePred (InSlab Av L) := fun x => by unfold InSlab; infer_instance

/-- `σ_p = |T_p|`. -/
def sig (L p : ℕ) : ℕ := ((range (qL L p)).filter (Av p)).card

theorem Qt_pos (t : Finset ℕ) (ht : t ⊆ L.primeFactors) : 0 < Qt L t :=
  prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (ht hp)).pos _

theorem Qt_coprime {t1 t2 : Finset ℕ} (h1 : t1 ⊆ L.primeFactors) (h2 : t2 ⊆ L.primeFactors)
    (hd : Disjoint t1 t2) : Nat.Coprime (Qt L t1) (Qt L t2) :=
  Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq =>
    Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors (h1 hp))
      (Nat.prime_of_mem_primeFactors (h2 hq)) (fun h => Finset.disjoint_left.mp hd hp (h ▸ hq))

theorem Qt_primeFactors (hL : L ≠ 0) : Qt L L.primeFactors = L := by
  have := Nat.prod_factorization_pow_eq_self hL
  rw [Finsupp.prod, Nat.support_factorization] at this; exact this

/-- A predicate `∀ p ∈ t, Av p x` has period `Q_t`. -/
theorem slabOn_periodic (hAv : ∀ p ∈ L.primeFactors, Periodic (qL L p) (Av p)) {t : Finset ℕ}
    (ht : t ⊆ L.primeFactors) : Periodic (Qt L t) (fun x => ∀ p ∈ t, Av p x) := fun x =>
  forall₂_congr fun p hp => ((hAv p (ht hp)).of_dvd (Finset.dvd_prod_of_mem _ hp)) x

/-- **Exact pair count** (note §6). If `A` has period `Q_{t₁}`, `B` period `Q_{t₂}`, `t₁ ∩ t₂ = ∅`, then
`|A ∩ B ∩ 𝒮| · |𝒮| = |A ∩ 𝒮| · |B ∩ 𝒮|`. -/
theorem card_pair_slab (hL : L ≠ 0) (hAv : ∀ p ∈ L.primeFactors, Periodic (qL L p) (Av p))
    {t1 t2 : Finset ℕ} (ht1 : t1 ⊆ L.primeFactors) (ht2 : t2 ⊆ L.primeFactors) (hd : Disjoint t1 t2)
    {A B : ℕ → Prop} [DecidablePred A] [DecidablePred B]
    (hA : Periodic (Qt L t1) A) (hB : Periodic (Qt L t2) B) :
    ((range L).filter (fun x => A x ∧ B x ∧ InSlab Av L x)).card *
      ((range L).filter (InSlab Av L)).card =
    ((range L).filter (fun x => A x ∧ InSlab Av L x)).card *
      ((range L).filter (fun x => B x ∧ InSlab Av L x)).card := by
  classical
  set P := L.primeFactors
  set t3 := P \ (t1 ∪ t2) with ht3
  have h12 : t1 ∪ t2 ⊆ P := union_subset ht1 ht2
  have ht3P : t3 ⊆ P := sdiff_subset
  have hL3 : Qt L t1 * (Qt L t2 * Qt L t3) = L := by
    refine Eq.trans ?_ (Qt_primeFactors hL)
    unfold Qt
    rw [← mul_assoc, ← prod_union hd, ← prod_union disjoint_sdiff, union_sdiff_of_subset h12]
  have d13 : Disjoint t1 t3 := (disjoint_sdiff (s := t1 ∪ t2) (t := P)).mono_left subset_union_left
  have d23 : Disjoint t2 t3 := (disjoint_sdiff (s := t1 ∪ t2) (t := P)).mono_left subset_union_right
  have hS : ∀ x, InSlab Av L x ↔ (∀ p ∈ t1, Av p x) ∧ (∀ p ∈ t2, Av p x) ∧ (∀ p ∈ t3, Av p x) := by
    intro x
    unfold InSlab
    constructor
    · intro h; exact ⟨fun p hp => h p (ht1 hp), fun p hp => h p (ht2 hp), fun p hp => h p (ht3P hp)⟩
    · rintro ⟨h1, h2, h3⟩ p hp
      by_cases hp1 : p ∈ t1
      · exact h1 p hp1
      by_cases hp2 : p ∈ t2
      · exact h2 p hp2
      exact h3 p (mem_sdiff.mpr ⟨hp, by simp [hp1, hp2]⟩)
  have key := crt_exchange (Qt_coprime ht1 ht2 hd) (Qt_coprime ht1 ht3P d13) (Qt_coprime ht2 ht3P d23)
    (Qt_pos t1 ht1) (Qt_pos t2 ht2) (Qt_pos t3 ht3P)
    (f1 := fun x => A x ∧ ∀ p ∈ t1, Av p x) (g1 := fun x => ∀ p ∈ t1, Av p x)
    (f2 := fun x => B x ∧ ∀ p ∈ t2, Av p x) (g2 := fun x => ∀ p ∈ t2, Av p x)
    (h := fun x => ∀ p ∈ t3, Av p x)
    (hA.and (slabOn_periodic Av hAv ht1)) (slabOn_periodic Av hAv ht1)
    (hB.and (slabOn_periodic Av hAv ht2)) (slabOn_periodic Av hAv ht2) (slabOn_periodic Av hAv ht3P)
  rw [hL3] at key
  have e1 : (range L).filter (fun x => A x ∧ B x ∧ InSlab Av L x) =
      (range L).filter (fun x => (A x ∧ ∀ p ∈ t1, Av p x) ∧ (B x ∧ ∀ p ∈ t2, Av p x) ∧ ∀ p ∈ t3, Av p x) :=
    filter_congr fun x _ => by rw [hS]; tauto
  have e2 : (range L).filter (InSlab Av L) =
      (range L).filter (fun x => (∀ p ∈ t1, Av p x) ∧ (∀ p ∈ t2, Av p x) ∧ ∀ p ∈ t3, Av p x) :=
    filter_congr fun x _ => by rw [hS]
  have e3 : (range L).filter (fun x => A x ∧ InSlab Av L x) =
      (range L).filter (fun x => (A x ∧ ∀ p ∈ t1, Av p x) ∧ (∀ p ∈ t2, Av p x) ∧ ∀ p ∈ t3, Av p x) :=
    filter_congr fun x _ => by rw [hS]; tauto
  have e4 : (range L).filter (fun x => B x ∧ InSlab Av L x) =
      (range L).filter (fun x => (∀ p ∈ t1, Av p x) ∧ (B x ∧ ∀ p ∈ t2, Av p x) ∧ ∀ p ∈ t3, Av p x) :=
    filter_congr fun x _ => by rw [hS]; tauto
  rw [e1, e2, e3, e4]
  convert key using 2

/-- `|𝒮| = ∏ σ_p` (CRT). -/
theorem card_slab (hL : L ≠ 0) (hAv : ∀ p ∈ L.primeFactors, Periodic (qL L p) (Av p)) :
    ((range L).filter (InSlab Av L)).card = ∏ p ∈ L.primeFactors, sig Av L p := by
  have hqcop : ∀ i ∈ L.primeFactors, ∀ j ∈ L.primeFactors, i ≠ j → Nat.Coprime (qL L i) (qL L j) :=
    fun i hi j hj hij => Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hi)
      (Nat.prime_of_mem_primeFactors hj) hij
  have := card_filter_forall_crt (fun p => qL L p) Av L.primeFactors
    (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _) hqcop hAv
  have hq : ∏ p ∈ L.primeFactors, qL L p = L := Qt_primeFactors hL
  rw [hq] at this
  exact this

/-- The weight `w_p(k) = p^{s_p − k}/σ_p` (`k ≥ 1`), `w_p(0) = 1`. -/
noncomputable def wSlab (L : ℕ) (p k : ℕ) : ℚ :=
  if k = 0 then 1 else (p : ℚ) ^ (L.factorization p - k) / (sig Av L p : ℚ)

theorem wSlab_zero (p : ℕ) : wSlab Av L p 0 = 1 := by simp [wSlab]

theorem factProd_wSlab_nonneg (d : ℕ) : 0 ≤ factProd (wSlab Av L) d := by
  unfold factProd Finsupp.prod; apply prod_nonneg; intro p _
  unfold wSlab; split_ifs <;> positivity

/-- **One class on the slab complement** (as in `bff1`): `|class(m, a) ∩ 𝒮| ≤ |𝒮| · G(m)`, `G = ∏ w_p(v_p m)`. -/
theorem card_class_slab_le (hL : L ≠ 0) (hAv : ∀ p ∈ L.primeFactors, Periodic (qL L p) (Av p))
    (hσ : ∀ p ∈ L.primeFactors, 0 < sig Av L p) {m : ℕ} (hmL : m ∣ L) (a : ℤ) :
    (((range L).filter (fun x => InClass m a x ∧ InSlab Av L x)).card : ℚ) ≤
      (∏ p ∈ L.primeFactors, (sig Av L p : ℚ)) * factProd (wSlab Av L) m := by
  set P := L.primeFactors
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hqpos : ∀ p ∈ P, 0 < qL L p := fun p hp => pow_pos (hPp p hp).pos _
  have hqcop : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Nat.Coprime (qL L i) (qL L j) :=
    fun i hi j hj hij => Nat.coprime_pow_primes _ _ (hPp i hi) (hPp j hj) hij
  have hm0 : m ≠ 0 := fun h => hL (Nat.eq_zero_of_zero_dvd (h ▸ hmL))
  have hvle : ∀ p, m.factorization p ≤ L.factorization p :=
    fun p => (Nat.factorization_le_iff_dvd hm0 hL).mpr hmL p
  have hfilt : (range L).filter (fun x => InClass m a x ∧ InSlab Av L x) =
      (range (∏ p ∈ P, qL L p)).filter (fun x => ∀ p ∈ P,
        (InClass (p ^ m.factorization p) a x ∧ Av p x)) := by
    have hq : ∏ p ∈ L.primeFactors, qL L p = L := Qt_primeFactors hL
    rw [hq]
    apply filter_congr
    intro x _
    rw [inClass_iff_forall_primeFactors hL hmL]
    exact ⟨fun ⟨h1, h2⟩ p hp => ⟨h1 p hp, h2 p hp⟩,
      fun h => ⟨fun p hp => (h p hp).1, fun p hp => (h p hp).2⟩⟩
  rw [hfilt, card_filter_forall_crt (fun p => qL L p) _ P hqpos hqcop
    (fun p hp => fun x => and_congr ((inClass_periodic _ (pow_dvd_pow p (hvle p))) x) ((hAv p hp) x))]
  rw [factProd_eq_prod_of_subset _ (wSlab_zero Av) (Nat.primeFactors_mono hmL hL)]
  rw [← prod_mul_distrib]; push_cast
  apply prod_le_prod₀ (fun p _ => by positivity)
  intro p hp
  have htp : (0 : ℚ) < sig Av L p := by exact_mod_cast hσ p hp
  by_cases hv : m.factorization p = 0
  · rw [hv, wSlab_zero, mul_one, pow_zero]
    unfold sig
    exact_mod_cast card_le_card fun x hx => by
      simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.2⟩
  · simp only [wSlab, hv, ite_false]
    rw [mul_div_cancel₀ _ htp.ne']
    have hpp := hPp p hp
    calc (((range (qL L p)).filter (fun x => InClass (p ^ m.factorization p) a x ∧ Av p x)).card : ℚ)
        ≤ (((range (qL L p)).filter (InClass (p ^ m.factorization p) a)).card : ℚ) := by
          exact_mod_cast card_le_card fun x hx => by
            simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩
      _ = (p : ℚ) ^ (L.factorization p - m.factorization p) := by
          rw [card_inClass_range_dvd (pow_pos hpp.pos _) (pow_dvd_pow p (hvle p)),
            Nat.pow_div (hvle p) hpp.pos]
          push_cast; rfl

/-- Union bound over a family of classes on `𝒮`. -/
theorem card_union_class_slab_le (hL : L ≠ 0) (hAv : ∀ p ∈ L.primeFactors, Periodic (qL L p) (Av p))
    (hσ : ∀ p ∈ L.primeFactors, 0 < sig Av L p) {ι : Type*} (m : ι → ℕ) (a : ι → ℤ) (J : Finset ι)
    (hmL : ∀ j ∈ J, m j ∣ L) :
    (((range L).filter (fun x => (∃ j ∈ J, InClass (m j) (a j) x) ∧ InSlab Av L x)).card : ℚ) ≤
      (∏ p ∈ L.primeFactors, (sig Av L p : ℚ)) * ∑ j ∈ J, factProd (wSlab Av L) (m j) := by
  classical
  rw [mul_sum]
  calc _ ≤ ((J.biUnion fun j => (range L).filter (fun x => InClass (m j) (a j) x ∧ InSlab Av L x)).card : ℚ) := by
        exact_mod_cast card_le_card fun x hx => by
          simp only [mem_filter, mem_biUnion] at hx ⊢
          obtain ⟨hx, ⟨j, hj, hc⟩, hs⟩ := hx
          exact ⟨j, hj, hx, hc, hs⟩
    _ ≤ ∑ j ∈ J, (((range L).filter (fun x => InClass (m j) (a j) x ∧ InSlab Av L x)).card : ℚ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ _ := sum_le_sum fun j hj => card_class_slab_le Av hL hAv hσ (hmL j hj) (a j)

end Slab

/-! ## 2. The enlargement: two sets per modulus `p^k` (note §2, §4) -/

namespace CongSys

variable (S : CongSys)

/-- `x` avoids every class `a_j mod d` with `1 < d ∣ Q` and `m_j ∈ {d, r d}` (the enlargement Γ → Γ*). -/
def AvoidDvd2 (r Q x : ℕ) : Prop :=
  ∀ j, ∀ d ∈ Q.divisors.erase 1, (S.m j = d ∨ S.m j = r * d) → ¬ InClass d (S.a j) x

instance (r Q : ℕ) : DecidablePred (S.AvoidDvd2 r Q) := fun x => by unfold AvoidDvd2; infer_instance

theorem avoidDvd2_periodic (r Q : ℕ) : Periodic Q (S.AvoidDvd2 r Q) := by
  intro x
  exact forall_congr' fun j => forall₂_congr fun d hd => imp_congr_right fun _ =>
    not_congr ((inClass_periodic _ (Nat.dvd_of_mem_divisors (mem_erase.mp hd).2)) x)

theorem sum_divisors_erase_one_div {p : ℕ} (hp : p.Prime) (s : ℕ) :
    ∑ d ∈ (p ^ s).divisors.erase 1, p ^ s / d = ∑ i ∈ range s, p ^ i := by
  have hQ : 0 < p ^ s := pow_pos hp.pos s
  have e1 := add_sum_erase (p ^ s).divisors (fun d => p ^ s / d) (Nat.one_mem_divisors.mpr hQ.ne')
  have e2 : ∑ d ∈ (p ^ s).divisors, p ^ s / d = ∑ d ∈ (p ^ s).divisors, d :=
    Nat.sum_div_divisors (p ^ s) (fun d => d)
  have e3 : ∑ d ∈ (p ^ s).divisors, d = ∑ i ∈ range s, p ^ i + p ^ s := by
    rw [Nat.sum_divisors_prime_pow hp, sum_range_succ]
  simp only [Nat.div_one] at e1
  omega

/-- With distinct moduli, at most two classes per `d` have `m_j ∈ {d, r d}`, so
`p ^ s ≤ t + 2 ∑_{i<s} p ^ i` (note §2: "at most two sets per modulus `p_i^k`"). -/
theorem pow_le_tq2_add (hA : S.Admissible) (r : ℕ) {p : ℕ} (s : ℕ) (hp : p.Prime) :
    p ^ s ≤ ((range (p ^ s)).filter (S.AvoidDvd2 r (p ^ s))).card + 2 * ∑ i ∈ range s, p ^ i := by
  classical
  set D := (p ^ s).divisors.erase 1
  have h1 := Finset.card_filter_add_card_filter_not (s := range (p ^ s)) (S.AvoidDvd2 r (p ^ s))
  rw [card_range] at h1
  set K := (D ×ˢ (univ : Finset (Fin S.n))).filter (fun dj => S.m dj.2 = dj.1 ∨ S.m dj.2 = r * dj.1)
  have h2 : ((range (p ^ s)).filter (fun x => ¬ S.AvoidDvd2 r (p ^ s) x)).card ≤
      ∑ dj ∈ K, p ^ s / dj.1 := by
    calc _ ≤ (K.biUnion (fun dj => (range (p ^ s)).filter (InClass dj.1 (S.a dj.2)))).card := by
          apply card_le_card
          intro x hx
          simp only [mem_filter, mem_range, AvoidDvd2, not_forall, not_not] at hx
          obtain ⟨hx, j, d, hd, hm, hin⟩ := hx
          simp only [mem_biUnion, mem_filter, mem_range, K, mem_product, mem_univ, and_true]
          exact ⟨(d, j), ⟨hd, hm⟩, hx, hin⟩
      _ ≤ _ := card_biUnion_le.trans (le_of_eq (sum_congr rfl fun dj hdj => by
          have hdj' := (mem_product.mp (mem_filter.mp hdj).1).1
          have hd := mem_erase.mp hdj'
          exact card_inClass_range_dvd (Nat.pos_of_mem_divisors hd.2) (Nat.dvd_of_mem_divisors hd.2) _))
  have hcnt : ∀ d, ((univ : Finset (Fin S.n)).filter (fun j => S.m j = d ∨ S.m j = r * d)).card ≤ 2 := by
    intro d
    rw [filter_or]
    refine (card_union_le _ _).trans ?_
    have c1 : ∀ e, ((univ : Finset (Fin S.n)).filter (fun j => S.m j = e)).card ≤ 1 := fun e =>
      card_le_one.mpr fun i hi j hj => hA.1 ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    have := c1 d; have := c1 (r * d); omega
  have h3 : ∑ dj ∈ K, p ^ s / dj.1 ≤ 2 * ∑ d ∈ D, p ^ s / d := by
    rw [sum_filter, sum_product, mul_sum]
    apply sum_le_sum; intro d _
    rw [← sum_filter]
    simp only [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hcnt d)
  rw [sum_divisors_erase_one_div hp] at h3
  omega

end CongSys

end Erdos7
