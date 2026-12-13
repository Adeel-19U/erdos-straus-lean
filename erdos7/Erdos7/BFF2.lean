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

/-! ## 3. Grouping by support: `Σ_{supp m_j = t} G(m_j) ≤ ∏_{p ∈ t} Σ_{k ≥ a_p} w_p(k)` (note §3, eq. II.2.9) -/

/-- A divisor of `L` whose prime factors lie in `t ⊆ P` divides `Q_t`. -/
theorem dvd_Qt {L m : ℕ} (hL : L ≠ 0) (hmL : m ∣ L) {t : Finset ℕ} (ht : t ⊆ L.primeFactors)
    (hmt : m.primeFactors ⊆ t) : m ∣ Qt L t := by
  have hm0 : m ≠ 0 := fun h => hL (Nat.eq_zero_of_zero_dvd (h ▸ hmL))
  have hsplit : Qt L (L.primeFactors \ t) * Qt L t = L := by
    rw [prod_sdiff ht]; exact Qt_primeFactors hL
  have hcop : Nat.Coprime m (Qt L (L.primeFactors \ t)) := Nat.Coprime.prod_right fun q hq => by
    have hqp := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, hqp.coprime_iff_not_dvd]
    intro hd
    exact (mem_sdiff.mp hq).2 (hmt (Nat.mem_primeFactors.mpr ⟨hqp, hd, hm0⟩))
  rw [← hsplit] at hmL
  exact hcop.dvd_of_dvd_mul_left hmL

/-- **Block count by support** (note §3; α(I) of eq. II.2.9 in weighted form). For injective moduli `m_j`
(`j ∈ J`) dividing `L`, all with prime support `t`, and exponent lower bounds `a_p ≥ 1`,
`Σ_j G(m_j) ≤ ∏_{p ∈ t} Σ_{k = a_p}^{v_p L} w_p(k)`. -/
theorem sum_support_le {ι : Type*} {L : ℕ} (hL : L ≠ 0) (w : ℕ → ℕ → ℚ) (hw : ∀ p, w p 0 = 1)
    (hw0 : ∀ p k, 0 ≤ w p k) (m : ι → ℕ) (J : Finset ι) (hinj : Set.InjOn m J)
    (hmL : ∀ j ∈ J, m j ∣ L) (t : Finset ℕ) (hsupp : ∀ j ∈ J, (m j).primeFactors = t) (a : ℕ → ℕ)
    (ha : ∀ j ∈ J, ∀ p ∈ t, a p ≤ (m j).factorization p) :
    ∑ j ∈ J, factProd w (m j) ≤ ∏ p ∈ t, ∑ k ∈ Icc (a p) (L.factorization p), w p k := by
  classical
  have hm0 : ∀ j ∈ J, m j ≠ 0 := fun j hj h => hL (Nat.eq_zero_of_zero_dvd (h ▸ hmL j hj))
  set φ : ι → ((p : ℕ) → p ∈ t → ℕ) := fun j p _ => (m j).factorization p with hφ
  set f : ((p : ℕ) → p ∈ t → ℕ) → ℚ := fun e => ∏ x ∈ t.attach, w x.1 (e x.1 x.2) with hf
  have e1 : ∀ j ∈ J, factProd w (m j) = f (φ j) := by
    intro j hj
    rw [factProd_eq_prod_of_subset w hw (hsupp j hj).le, hf, hφ]
    exact (prod_attach t (fun p => w p ((m j).factorization p))).symm
  have hφinj : Set.InjOn φ J := by
    intro j hj j' hj' h
    apply hinj hj hj'
    apply Nat.eq_of_factorization_eq (hm0 j hj) (hm0 j' hj')
    intro p
    by_cases hp : p ∈ t
    · exact congrFun (congrFun h p) hp
    · have h1 : p ∉ (m j).primeFactors := by rw [hsupp j hj]; exact hp
      have h2 : p ∉ (m j').primeFactors := by rw [hsupp j' hj']; exact hp
      rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at h1 h2
      rw [h1, h2]
  rw [sum_congr rfl e1, ← sum_image (f := f) hφinj, prod_sum]
  apply sum_le_sum_of_subset_of_nonneg
  · intro e he
    obtain ⟨j, hj, rfl⟩ := mem_image.mp he
    rw [mem_pi]
    intro p hp
    have hmj0 := hm0 j hj
    exact mem_Icc.mpr ⟨ha j hj p hp, (Nat.factorization_le_iff_dvd hmj0 hL).mpr (hmL j hj) p⟩
  · intro e _ _
    exact prod_nonneg fun x _ => hw0 _ _

/-- `Σ_{k=a}^{s} w_p(k) = ((p^{s+1−a} − 1)/(p − 1))/σ_p` for `a ≥ 1`. -/
theorem sum_Icc_wSlab {L : ℕ} (Av : ℕ → ℕ → Prop) [∀ p, DecidablePred (Av p)] {p : ℕ} (hp : p.Prime)
    (a : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Icc a (L.factorization p), wSlab Av L p k =
      (((p : ℚ) ^ (L.factorization p + 1 - a) - 1) / ((p : ℚ) - 1)) / (sig Av L p : ℚ) := by
  have hp1 : (p : ℚ) ≠ 1 := by exact_mod_cast hp.one_lt.ne'
  rw [← sum_Icc_pow (p : ℚ) hp1 a _ ha, sum_div]
  refine sum_congr rfl fun k hk => ?_
  have : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
  simp [wSlab, this]

/-! ## 4. The algebra `Σ_{|I| ≥ 2} ū_I = g₁ − 1` (note §5) -/

/-- `z̄ = (p^s − 1)/((p − 3)p^s + 2)` (prime `i ≥ 2`, eq. II.1.9). -/
def zbarQ (p s : ℕ) : ℚ := ((p : ℚ) ^ s - 1) / (((p : ℚ) - 3) * (p : ℚ) ^ s + 2)

/-- `z̄₁ = (p^{s−1} − 1)/((p − 2)p^s + 1)` (eq. II.1.9). -/
def z1barQ (p s : ℕ) : ℚ := ((p : ℚ) ^ (s - 1) - 1) / (((p : ℚ) - 2) * (p : ℚ) ^ s + 1)

/-- The per-prime bound: `w̄ = x̄` at `p₁`, `z̄` elsewhere. -/
noncomputable def Xbar (L p₁ p : ℕ) : ℚ :=
  if p = p₁ then xbar p (L.factorization p) else zbarQ p (L.factorization p)

/-- `ū_t`: `0` for `|t| ≤ 1`, `z̄₁ z̄_b` for `t = {p₁, b}`, `∏_{p∈t} X̄_p` otherwise. -/
noncomputable def Ubar (L p₁ : ℕ) (t : Finset ℕ) : ℚ :=
  if t.card ≤ 1 then 0 else ∏ p ∈ t, Xbar L p₁ p -
    if p₁ ∈ t ∧ t.card = 2 then
      (xbar p₁ (L.factorization p₁) - z1barQ p₁ (L.factorization p₁)) * ∏ p ∈ t.erase p₁, Xbar L p₁ p
    else 0

/-- `g₁(w̄, z̄) = (1 + w̄)∏_{i≥2}(1 + z̄_i) − w̄ − (1 + w̄ − z̄₁)Σ_{i≥2} z̄_i` (eq. II.1.10), primes of `n`, `p₁` given. -/
noncomputable def g1N (n p₁ : ℕ) : ℚ :=
  (1 + xbar p₁ (n.factorization p₁)) * ∏ q ∈ n.primeFactors.erase p₁, (1 + zbarQ q (n.factorization q)) -
    xbar p₁ (n.factorization p₁) -
    (1 + xbar p₁ (n.factorization p₁) - z1barQ p₁ (n.factorization p₁)) *
      ∑ q ∈ n.primeFactors.erase p₁, zbarQ q (n.factorization q)

theorem sum_Ubar (L p₁ : ℕ) (h1 : p₁ ∈ L.primeFactors) :
    ∑ t ∈ L.primeFactors.powerset, Ubar L p₁ t = g1N L p₁ - 1 := by
  classical
  set P := L.primeFactors
  set X := Xbar L p₁
  set c := xbar p₁ (L.factorization p₁) - z1barQ p₁ (L.factorization p₁)
  have hU : ∀ t, Ubar L p₁ t = ∏ p ∈ t, X p - (if t.card ≤ 1 then ∏ p ∈ t, X p else 0) -
      (if p₁ ∈ t ∧ t.card = 2 then c * ∏ p ∈ t.erase p₁, X p else 0) := by
    intro t
    unfold Ubar
    by_cases h : t.card ≤ 1
    · have : ¬ (p₁ ∈ t ∧ t.card = 2) := fun h' => by omega
      simp [h, this]
    · simp [h]; rfl
  have hA : ∑ t ∈ P.powerset, ∏ p ∈ t, X p = ∏ p ∈ P, (1 + X p) := by
    rw [show ∏ p ∈ P, (1 + X p) = ∏ p ∈ P, (X p + 1) from prod_congr rfl fun _ _ => add_comm _ _,
      prod_add]
    simp
  have hB : ∑ t ∈ P.powerset, (if t.card ≤ 1 then ∏ p ∈ t, X p else 0) = 1 + ∑ p ∈ P, X p := by
    rw [← sum_filter]
    have hf : P.powerset.filter (fun t => t.card ≤ 1) = P.powersetCard 0 ∪ P.powersetCard 1 := by
      ext t
      simp only [mem_filter, mem_powerset, mem_union, mem_powersetCard]
      constructor
      · rintro ⟨hs, hc⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h | h
        exacts [Or.inl ⟨hs, h⟩, Or.inr ⟨hs, h⟩]
      · rintro (⟨hs, h⟩ | ⟨hs, h⟩) <;> exact ⟨hs, by omega⟩
    rw [hf, sum_union, powersetCard_zero, powersetCard_one, sum_singleton, sum_map]
    · simp
    · rw [disjoint_left]
      intro t h0 h1'
      rw [mem_powersetCard] at h0 h1'
      omega
  have hC : ∑ t ∈ P.powerset, (if p₁ ∈ t ∧ t.card = 2 then c * ∏ p ∈ t.erase p₁, X p else 0) =
      c * ∑ b ∈ P.erase p₁, X b := by
    rw [← sum_filter]
    have hf : P.powerset.filter (fun t => p₁ ∈ t ∧ t.card = 2) = (P.erase p₁).image (fun b => {p₁, b}) := by
      ext t
      simp only [mem_filter, mem_powerset, mem_image, mem_erase]
      constructor
      · rintro ⟨htP, hp1, hc⟩
        have hc1 : (t.erase p₁).card = 1 := by rw [card_erase_of_mem hp1, hc]
        obtain ⟨b, hb⟩ := card_eq_one.mp hc1
        have hbt : b ∈ t.erase p₁ := by rw [hb]; exact mem_singleton_self b
        refine ⟨b, ⟨(mem_erase.mp hbt).1, htP (mem_erase.mp hbt).2⟩, ?_⟩
        rw [← insert_erase hp1, hb]
      · rintro ⟨b, ⟨hb1, hbP⟩, rfl⟩
        refine ⟨?_, mem_insert_self _ _, card_pair (Ne.symm hb1)⟩
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact h1
        · rw [mem_singleton.mp hx]; exact hbP
    rw [hf, sum_image, mul_sum]
    · refine sum_congr rfl fun b hb => ?_
      rw [erase_insert (by simpa using (Ne.symm (mem_erase.mp hb).1)), prod_singleton]
    · intro b hb b' hb' h
      have := congrArg (fun s : Finset ℕ => b ∈ s) h
      simp only [mem_insert, mem_singleton, true_or, or_true, eq_iff_iff, true_iff] at this
      rcases this with h' | h'
      · exact absurd h' (mem_erase.mp (mem_coe.mp hb)).1
      · exact h'
  rw [sum_congr rfl fun t _ => hU t, sum_sub_distrib, sum_sub_distrib, hA, hB, hC]
  rw [← mul_prod_erase P (fun p => 1 + X p) h1, ← add_sum_erase P X h1]
  have hX1 : X p₁ = xbar p₁ (L.factorization p₁) := by simp [X, Xbar]
  have hXe : ∀ q ∈ P.erase p₁, X q = zbarQ q (L.factorization q) := fun q hq => by
    simp [X, Xbar, (mem_erase.mp hq).1]
  rw [prod_congr rfl fun q hq => congrArg (1 + ·) (hXe q hq), sum_congr rfl hXe, hX1]
  unfold g1N
  ring

/-! ## 5. BFF condition II -/

/-- `z̄` of the prime with label `i` (labels `1..5` as in Figure 1; `z̄₁` at label 1, `0` off `1..5`). -/
noncomputable def zLab (n : ℕ) (lab : ℕ → ℕ) (i : ℕ) : ℚ :=
  if i = 1 then z1barQ (lab 1) (n.factorization (lab 1))
  else if i ∈ Icc 2 5 then zbarQ (lab i) (n.factorization (lab i)) else 0

/-- **BFF's `g(w̄, z̄)`** (eq. II.1.11): `g₁(w̄, z̄) − z̄₁(3z̄₂z̄₃z̄₄ + 3z̄₂z̄₃z̄₅ + 2z̄₂z̄₄z̄₅ + z̄₃z̄₄z̄₅)`, i.e.
`g₁ − z̄₁z̄₂z̄₃z̄₄z̄₅(z̄₂⁻¹ + 2z̄₃⁻¹ + 3z̄₄⁻¹ + 3z̄₅⁻¹)`, for the labelling `p_i = lab i`. -/
noncomputable def gN (n : ℕ) (lab : ℕ → ℕ) : ℚ :=
  g1N n (lab 1) - zLab n lab 1 * (3 * zLab n lab 2 * zLab n lab 3 * zLab n lab 4 +
    3 * zLab n lab 2 * zLab n lab 3 * zLab n lab 5 + 2 * zLab n lab 2 * zLab n lab 4 * zLab n lab 5 +
    zLab n lab 3 * zLab n lab 4 * zLab n lab 5)

theorem fig1_lab_facts : ∀ v < 10, fig1A v ∈ Icc 1 5 ∧ fig1B v ∈ Icc 1 5 ∧ fig1A v < fig1B v ∧ fig1B v ≠ 1 := by
  decide

theorem fig1_vert_inj : ∀ v < 10, ∀ v' < 10,
    ({fig1A v, fig1B v} : Finset ℕ) = {fig1A v', fig1B v'} → v = v' := by decide

theorem fig1E_disj : ∀ e ∈ fig1E, Disjoint ({fig1A e.1, fig1B e.1} : Finset ℕ) {fig1A e.2, fig1B e.2} := by
  decide

theorem image_eq_of_injOn {f : ℕ → ℕ} {D s s' : Finset ℕ} (hf : Set.InjOn f D) (hs : s ⊆ D) (hs' : s' ⊆ D)
    (h : s.image f = s'.image f) : s = s' := by
  have key : ∀ {s s' : Finset ℕ}, s ⊆ D → s' ⊆ D → s.image f = s'.image f → s ⊆ s' := by
    intro s s' hs hs' h x hx
    obtain ⟨y, hy, hfy⟩ := mem_image.mp (h ▸ mem_image_of_mem f hx)
    rw [hf (hs' hy) (hs hx) hfy] at hy; exact hy
  exact Subset.antisymm (key hs hs' h) (key hs' hs h.symm)

theorem disjoint_image_of_injOn {f : ℕ → ℕ} {D s s' : Finset ℕ} (hf : Set.InjOn f D) (hs : s ⊆ D)
    (hs' : s' ⊆ D) (h : Disjoint s s') : Disjoint (s.image f) (s'.image f) := by
  rw [disjoint_left]
  intro y hy hy'
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  obtain ⟨x', hx', hxx⟩ := mem_image.mp hy'
  rw [hf (hs' hx') (hs hx) hxx] at hx'
  exact disjoint_left.mp h hx hx'

theorem card_filter_inst {p : ℕ → Prop} (s : Finset ℕ) (i1 i2 : DecidablePred p) :
    (@filter _ p i1 s).card = (@filter _ p i2 s).card := by congr

set_option maxHeartbeats 1000000 in
/-- **BFF 1987, condition II** (Berger–Felzenbaum–Fraenkel, Acta Arith. 48 (1987) 73–79; our proof in the CRT
picture, `notes/e7/bff.md` §1–§8, with the gap G1 filled for `3 ∉ {p₂,…,p₅}`). Let `S` cover `ℤ` with distinct odd
moduli `> 1`, `L` its lcm, and `p₁ = lab 1, …, p₅ = lab 5` distinct primes of `L` with `p₂, …, p₅ ≠ 3`. Then
`g(w̄, z̄) ≥ 2`. -/
theorem bff2 (S : CongSys) (hS : S.Covers) (hA : S.Admissible) (hodd : S.OddModuli) (lab : ℕ → ℕ)
    (hlab : ∀ i ∈ Icc 1 5, lab i ∈ S.lcmModuli.primeFactors) (hinj : Set.InjOn lab (Icc 1 5 : Finset ℕ))
    (h3 : ∀ i ∈ Icc 2 5, lab i ≠ 3) : 2 ≤ gN S.lcmModuli lab := by
  classical
  set L := S.lcmModuli with hLdef
  have hL : L ≠ 0 := (lcm_pos (m := S.m) (T := univ) fun i _ => by have := hA.2 i; omega).ne'
  set P := L.primeFactors with hPdef
  set p₁ := lab 1 with hp₁
  have hp₁P : p₁ ∈ P := hlab 1 (by decide)
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  -- `L` is odd, so every prime of `L` is `≥ 3`
  have hLodd : ¬ 2 ∣ L := by
    intro h2
    have : L ∣ ∏ j, S.m j := Finset.lcm_dvd fun j _ => dvd_prod_of_mem _ (mem_univ j)
    obtain ⟨j, -, hj⟩ := Nat.prime_two.prime.exists_mem_finset_dvd (h2.trans this)
    exact (Nat.not_even_iff_odd.mpr (hodd j)) (even_iff_two_dvd.mpr hj)
  have hP3 : ∀ p ∈ P, 3 ≤ p := by
    intro p hp
    have h2 := (hPp p hp).two_le
    have : p ≠ 2 := fun h => hLodd (h ▸ Nat.dvd_of_mem_primeFactors hp)
    omega
  have hs1 : ∀ p ∈ P, 1 ≤ L.factorization p := fun p hp =>
    (hPp p hp).factorization_pos_of_dvd hL (Nat.dvd_of_mem_primeFactors hp)
  -- the residue sets `T_p` (note §2, §4)
  set Av : ℕ → ℕ → Prop := fun p x =>
    if p = p₁ then S.AvoidDvd (qL L p) x else S.AvoidDvd2 p₁ (qL L p) x with hAvdef
  have hAv : ∀ p ∈ P, Periodic (qL L p) (Av p) := by
    intro p _ x
    simp only [hAvdef]
    split_ifs
    · exact S.avoidDvd_periodic _ x
    · exact S.avoidDvd2_periodic _ _ x
  -- `σ_p ≥ y_p > 0`
  set y : ℕ → ℚ := fun p => if p = p₁ then (((p : ℚ) - 2) * (p : ℚ) ^ L.factorization p + 1) / ((p : ℚ) - 1)
    else (((p : ℚ) - 3) * (p : ℚ) ^ L.factorization p + 2) / ((p : ℚ) - 1) with hydef
  have hy0 : ∀ p ∈ P, 0 < y p := by
    intro p hp
    have : (3 : ℚ) ≤ p := by exact_mod_cast hP3 p hp
    simp only [hydef]; split_ifs
    · exact y_one_pos _ this _
    · exact y_pos _ this _
  have hσy : ∀ p ∈ P, y p ≤ sig Av L p := by
    intro p hp
    have hpp := hPp p hp
    have hp1 : (p : ℚ) ≠ 1 := by exact_mod_cast hpp.one_lt.ne'
    have hg : ∑ i ∈ range (L.factorization p), (p : ℚ) ^ i = ((p : ℚ) ^ L.factorization p - 1) / ((p : ℚ) - 1) :=
      geom_sum_eq hp1 _
    by_cases hpe : p = p₁
    · have hc := S.pow_le_tq_add hA (L.factorization p) hpp
      have hsig : sig Av L p = S.tq (p ^ L.factorization p) := by
        unfold sig CongSys.tq; congr 1; apply filter_congr; intro x _; simp [hAvdef, hpe]
      rw [hsig]
      have hq : ((p : ℚ) ^ L.factorization p) ≤ S.tq (p ^ L.factorization p) +
          ∑ i ∈ range (L.factorization p), (p : ℚ) ^ i := by exact_mod_cast hc
      simp only [hydef, hpe, ite_true]
      rw [hpe] at hq hg hp1
      rw [← y_one_eq _ hp1, ← hg]; linarith
    · have hc := S.pow_le_tq2_add hA p₁ (L.factorization p) hpp
      have hsig : sig Av L p = ((range (p ^ L.factorization p)).filter
          (S.AvoidDvd2 p₁ (p ^ L.factorization p))).card := by
        unfold sig; congr 1; apply filter_congr; intro x _; simp [hAvdef, hpe]
      rw [hsig]
      have hq : ((p : ℚ) ^ L.factorization p) ≤ (((range (p ^ L.factorization p)).filter
          (S.AvoidDvd2 p₁ (p ^ L.factorization p))).card : ℚ) +
          2 * ∑ i ∈ range (L.factorization p), (p : ℚ) ^ i := by exact_mod_cast hc
      simp only [hydef, hpe, ite_false]
      rw [← y_eq _ hp1, ← hg]; linarith
  have hσ : ∀ p ∈ P, 0 < sig Av L p := fun p hp => by
    have := (hy0 p hp).trans_le (hσy p hp); exact_mod_cast this
  set tP : ℚ := ∏ p ∈ P, (sig Av L p : ℚ) with htPdef
  have htP : 0 < tP := prod_pos fun p hp => by exact_mod_cast hσ p hp
  have hcardS : (((range L).filter (InSlab Av L)).card : ℚ) = tP := by
    rw [card_slab Av hL hAv, htPdef]; push_cast; rfl
  -- killed classes miss `𝒮` (note §2, §4)
  set Killed : Fin S.n → Prop := fun j => (∃ p ∈ P, S.m j ∣ qL L p) ∨
    (∃ p ∈ P, p ≠ p₁ ∧ ∃ d ∈ (qL L p).divisors.erase 1, S.m j = p₁ * d) with hKdef
  have hmiss : ∀ j, Killed j → ∀ x, InClass (S.m j) (S.a j) x → ¬ InSlab Av L x := by
    intro j hk x hx hsl
    rcases hk with ⟨p, hp, hd⟩ | ⟨p, hp, hne, d, hd, hm⟩
    · have := hsl p hp
      by_cases hpe : p = p₁
      · simp only [hAvdef, hpe, ite_true] at this
        exact this j (hpe ▸ hd) hx
      · simp only [hAvdef, hpe, ite_false] at this
        refine this j (S.m j) (mem_erase.mpr ⟨(hA.2 j).ne', Nat.mem_divisors.mpr
          ⟨hd, (pow_pos (hPp p hp).pos _).ne'⟩⟩) (Or.inl rfl) hx
    · have := hsl p hp
      simp only [hAvdef, hne, ite_false] at this
      exact this j d hd (Or.inr hm) (Int.ModEq.of_dvd (by rw [hm]; exact_mod_cast dvd_mul_left d p₁) hx)
  have hmL : ∀ j, S.m j ∣ L := fun j => S.dvd_lcmModuli j
  have hm0 : ∀ j, S.m j ≠ 0 := fun j => by have := hA.2 j; omega
  have hsuppP : ∀ j, (S.m j).primeFactors ⊆ P := fun j => Nat.primeFactors_mono (hmL j) hL
  -- a good class has at least two primes, and `v_{p₁} ≥ 2` if its support is `{p₁, b}`
  have hgood2 : ∀ j, ¬ Killed j → 2 ≤ (S.m j).primeFactors.card := by
    intro j hk
    by_contra hc
    push Not at hc
    rcases Nat.lt_succ_iff.mp hc |> Nat.le_one_iff_eq_zero_or_eq_one.mp with h0 | h1
    · rw [card_eq_zero, Nat.primeFactors_eq_empty] at h0
      rcases h0 with h | h
      · exact hm0 j h
      · have := hA.2 j; omega
    · obtain ⟨p, hp⟩ := card_eq_one.mp h1
      have hpP : p ∈ P := hsuppP j (by rw [hp]; exact mem_singleton_self p)
      apply hk; left
      refine ⟨p, hpP, ?_⟩
      have := dvd_Qt hL (hmL j) (singleton_subset_iff.mpr hpP) hp.le
      simpa using this
  have hgoodv : ∀ j, ¬ Killed j → p₁ ∈ (S.m j).primeFactors → (S.m j).primeFactors.card = 2 →
      2 ≤ (S.m j).factorization p₁ := by
    intro j hk h1 hc
    have hv1 : 1 ≤ (S.m j).factorization p₁ :=
      (Nat.prime_of_mem_primeFactors h1).factorization_pos_of_dvd (hm0 j) (Nat.dvd_of_mem_primeFactors h1)
    by_contra hv
    have hv' : (S.m j).factorization p₁ = 1 := by omega
    have hc1 : ((S.m j).primeFactors.erase p₁).card = 1 := by rw [card_erase_of_mem h1, hc]
    obtain ⟨b, hb⟩ := card_eq_one.mp hc1
    have hbt : b ∈ (S.m j).primeFactors.erase p₁ := by rw [hb]; exact mem_singleton_self b
    have hbne : b ≠ p₁ := (mem_erase.mp hbt).1
    have hbP : b ∈ P := hsuppP j (mem_erase.mp hbt).2
    have hpf : (S.m j).primeFactors = {p₁, b} := by rw [← insert_erase h1, hb]
    have hprod : S.m j = p₁ * b ^ (S.m j).factorization b := by
      have := Nat.prod_factorization_pow_eq_self (hm0 j)
      rw [Finsupp.prod, Nat.support_factorization, hpf, prod_pair (Ne.symm hbne), hv', pow_one] at this
      exact this.symm
    have hvb : 1 ≤ (S.m j).factorization b :=
      (hPp b hbP).factorization_pos_of_dvd (hm0 j) (Nat.dvd_of_mem_primeFactors (mem_erase.mp hbt).2)
    apply hk; right
    refine ⟨b, hbP, hbne, b ^ (S.m j).factorization b, ?_, hprod⟩
    refine mem_erase.mpr ⟨(Nat.one_lt_pow (by omega) (hPp b hbP).one_lt).ne', Nat.mem_divisors.mpr ⟨?_, ?_⟩⟩
    · exact pow_dvd_pow b ((Nat.factorization_le_iff_dvd (hm0 j) hL).mpr (hmL j) b)
    · exact (pow_pos (hPp b hbP).pos _).ne'
  -- per-prime factor bounds
  set Xb := Xbar L p₁ with hXb
  have hXb0 : ∀ p ∈ P, 0 ≤ Xb p := by
    intro p hp
    have h3p : (3 : ℚ) ≤ p := by exact_mod_cast hP3 p hp
    have h1 : (1 : ℚ) ≤ (p : ℚ) ^ L.factorization p := one_le_pow₀ (by linarith)
    simp only [hXb, Xbar]; split_ifs
    · exact xbar_nonneg (by have := hP3 p hp; omega) _
    · unfold zbarQ; apply div_nonneg (by linarith); nlinarith
  have hz10 : 0 ≤ z1barQ p₁ (L.factorization p₁) := by
    have h3p : (3 : ℚ) ≤ p₁ := by exact_mod_cast hP3 p₁ hp₁P
    have h1 : (1 : ℚ) ≤ (p₁ : ℚ) ^ (L.factorization p₁ - 1) := one_le_pow₀ (by linarith)
    have h2 : (1 : ℚ) ≤ (p₁ : ℚ) ^ L.factorization p₁ := one_le_pow₀ (by linarith)
    unfold z1barQ; apply div_nonneg (by linarith); nlinarith
  have hfac1 : ∀ p ∈ P, ∑ k ∈ Icc 1 (L.factorization p), wSlab Av L p k ≤ Xb p := by
    intro p hp
    have hpp := hPp p hp
    have h3p : (3 : ℚ) ≤ p := by exact_mod_cast hP3 p hp
    rw [sum_Icc_wSlab Av hpp 1 le_rfl, Nat.add_sub_cancel]
    have hone : (1 : ℚ) ≤ (p : ℚ) ^ L.factorization p := one_le_pow₀ (by linarith)
    have hn : 0 ≤ ((p : ℚ) ^ L.factorization p - 1) / ((p : ℚ) - 1) :=
      div_nonneg (by linarith) (by linarith)
    calc _ ≤ ((p : ℚ) ^ L.factorization p - 1) / ((p : ℚ) - 1) / y p :=
          div_le_div_of_nonneg_left hn (hy0 p hp) (hσy p hp)
      _ = Xb p := by
          simp only [hydef, hXb, Xbar]; split_ifs
          · rw [wbar_eq _ h3p]; rfl
          · rw [zbar_eq _ h3p]; rfl
  have hfac2 : ∑ k ∈ Icc 2 (L.factorization p₁), wSlab Av L p₁ k ≤ z1barQ p₁ (L.factorization p₁) := by
    have hpp := hPp p₁ hp₁P
    have h3p : (3 : ℚ) ≤ p₁ := by exact_mod_cast hP3 p₁ hp₁P
    rw [sum_Icc_wSlab Av hpp 2 (by norm_num)]
    have he : L.factorization p₁ + 1 - 2 = L.factorization p₁ - 1 := by omega
    rw [he]
    have hone : (1 : ℚ) ≤ (p₁ : ℚ) ^ (L.factorization p₁ - 1) := one_le_pow₀ (by linarith)
    have hn : 0 ≤ ((p₁ : ℚ) ^ (L.factorization p₁ - 1) - 1) / ((p₁ : ℚ) - 1) :=
      div_nonneg (by linarith) (by linarith)
    calc _ ≤ ((p₁ : ℚ) ^ (L.factorization p₁ - 1) - 1) / ((p₁ : ℚ) - 1) / y p₁ :=
          div_le_div_of_nonneg_left hn (hy0 p₁ hp₁P) (hσy p₁ hp₁P)
      _ = _ := by simp only [hydef, ite_true]; rw [zbar_one_eq _ h3p]; rfl
  -- **per-support bound** (note §3, §5: `Σ_{supp = t} G ≤ ū_t`)
  have hsupp : ∀ t ⊆ P, ∀ J : Finset (Fin S.n), (∀ j ∈ J, ¬ Killed j ∧ (S.m j).primeFactors = t) →
      ∑ j ∈ J, factProd (wSlab Av L) (S.m j) ≤ Ubar L p₁ t := by
    intro t htP J hJ
    by_cases hc : t.card ≤ 1
    · have hJe : J = ∅ := eq_empty_of_forall_notMem fun j hj => by
        have := hgood2 j (hJ j hj).1; rw [(hJ j hj).2] at this; omega
      rw [hJe, sum_empty]; simp [Ubar, hc]
    set a : ℕ → ℕ := fun p => if p = p₁ ∧ t.card = 2 then 2 else 1 with hadef
    have hle := sum_support_le hL (wSlab Av L) (wSlab_zero Av) (fun p k => by
        unfold wSlab; split_ifs <;> positivity) S.m J (fun i _ j _ h => hA.1 h) (fun j _ => hmL j) t
      (fun j hj => (hJ j hj).2) a (by
        intro j hj p hp
        simp only [hadef]
        have hpj : p ∈ (S.m j).primeFactors := by rw [(hJ j hj).2]; exact hp
        split_ifs with h
        · rw [h.1]; exact hgoodv j (hJ j hj).1 (h.1 ▸ hpj) (by rw [(hJ j hj).2]; exact h.2)
        · exact (Nat.prime_of_mem_primeFactors hpj).factorization_pos_of_dvd (hm0 j)
            (Nat.dvd_of_mem_primeFactors hpj))
    refine hle.trans ?_
    set B : ℕ → ℚ := fun p => if p = p₁ ∧ t.card = 2 then z1barQ p₁ (L.factorization p₁) else Xb p with hBdef
    have hB : ∀ p ∈ t, ∑ k ∈ Icc (a p) (L.factorization p), wSlab Av L p k ≤ B p := by
      intro p hp
      simp only [hadef, hBdef]
      split_ifs with h
      · rw [h.1]; exact hfac2
      · exact hfac1 p (htP hp)
    refine (prod_le_prod₀ (fun p _ => sum_nonneg fun k _ => by unfold wSlab; split_ifs <;> positivity) hB).trans
      (le_of_eq ?_)
    unfold Ubar
    rw [if_neg hc]
    by_cases h2 : p₁ ∈ t ∧ t.card = 2
    · rw [if_pos h2, ← mul_prod_erase t B h2.1, ← mul_prod_erase t (Xbar L p₁) h2.1]
      have e1 : B p₁ = z1barQ p₁ (L.factorization p₁) := by simp [hBdef, h2.2]
      have e2 : ∏ p ∈ t.erase p₁, B p = ∏ p ∈ t.erase p₁, Xbar L p₁ p :=
        prod_congr rfl fun p hp => by simp [hBdef, (mem_erase.mp hp).1, hXb]
      have e3 : Xbar L p₁ p₁ = xbar p₁ (L.factorization p₁) := by simp [Xbar]
      rw [e1, e2, e3]; ring
    · rw [if_neg h2, sub_zero]
      exact prod_congr rfl fun p hp => by
        simp only [hBdef, hXb]
        rw [if_neg]; rintro ⟨rfl, h⟩; exact h2 ⟨hp, h⟩
  -- the 10 pair-vertices of Figure 1
  have hAB := fig1_lab_facts
  set I : ℕ → Finset ℕ := fun v => {lab (fig1A v), lab (fig1B v)} with hIdef
  have hIimg : ∀ v, I v = ({fig1A v, fig1B v} : Finset ℕ).image lab := fun v => by
    simp [hIdef, image_insert, image_singleton]
  have hVsub : ∀ v < 10, ({fig1A v, fig1B v} : Finset ℕ) ⊆ Icc 1 5 := fun v hv => by
    intro i hi; rcases mem_insert.mp hi with rfl | hi
    · exact (hAB v hv).1
    · rw [mem_singleton.mp hi]; exact (hAB v hv).2.1
  have hIP : ∀ v < 10, I v ⊆ P := fun v hv => by
    rw [hIimg]; intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact hlab i (hVsub v hv hi)
  have hIinj : Set.InjOn I (range 10 : Finset ℕ) := by
    intro v hv v' hv' h
    have hv := mem_range.mp hv; have hv' := mem_range.mp hv'
    apply fig1_vert_inj v hv v' hv'
    rw [hIimg, hIimg] at h
    exact image_eq_of_injOn hinj (hVsub v hv) (hVsub v' hv') h
  have hIdisj : ∀ e ∈ fig1E, Disjoint (I e.1) (I e.2) := fun e he => by
    rw [hIimg, hIimg]
    exact disjoint_image_of_injOn hinj (hVsub _ (mem_range.mp (fig1E_mem e he).1))
      (hVsub _ (mem_range.mp (fig1E_mem e he).2)) (fig1E_disj e he)
  set zz : ℕ → ℚ := zLab L lab with hzz
  have hUI : ∀ v < 10, Ubar L p₁ (I v) = zz (fig1A v) * zz (fig1B v) := by
    intro v hv
    obtain ⟨hA1, hB1, hlt, hB2⟩ := hAB v hv
    have hne : lab (fig1A v) ≠ lab (fig1B v) := fun h => by
      have := hinj (mem_coe.mpr hA1) (mem_coe.mpr hB1) h; omega
    have hBp : lab (fig1B v) ≠ p₁ := fun h => hB2 (hinj (mem_coe.mpr hB1) (by simp) h)
    have hcard : (I v).card = 2 := card_pair hne
    have hBin : fig1B v ∈ Icc 2 5 := by simp only [mem_Icc] at hB1 ⊢; omega
    have zB : zz (fig1B v) = zbarQ (lab (fig1B v)) (L.factorization (lab (fig1B v))) := by
      simp [hzz, zLab, hB2, hBin]
    have XB : Xbar L p₁ (lab (fig1B v)) = zbarQ (lab (fig1B v)) (L.factorization (lab (fig1B v))) := by
      simp [Xbar, hBp]
    unfold Ubar
    rw [if_neg (by omega), zB]
    by_cases ha : fig1A v = 1
    · have hp1I : p₁ ∈ I v ∧ (I v).card = 2 := ⟨by simp [hIdef, ha, hp₁], hcard⟩
      rw [if_pos hp1I]
      have hIv : I v = {p₁, lab (fig1B v)} := by simp [hIdef, ha, hp₁]
      rw [hIv, prod_pair (Ne.symm hBp), erase_insert (by simpa using Ne.symm hBp), prod_singleton, XB]
      have : zz (fig1A v) = z1barQ p₁ (L.factorization p₁) := by simp [hzz, zLab, ha, hp₁]
      rw [this]
      have e3 : Xbar L p₁ p₁ = xbar p₁ (L.factorization p₁) := by simp [Xbar]
      rw [e3]; ring
    · have hAp : lab (fig1A v) ≠ p₁ := fun h => ha (hinj (mem_coe.mpr hA1) (by simp) h)
      have hAin : fig1A v ∈ Icc 2 5 := by simp only [mem_Icc] at hA1 ⊢; omega
      have hp1I : ¬ (p₁ ∈ I v ∧ (I v).card = 2) := by
        rintro ⟨h, -⟩
        simp only [hIdef, mem_insert, mem_singleton] at h
        rcases h with h | h
        · exact hAp h.symm
        · exact hBp h.symm
      rw [if_neg hp1I, sub_zero, prod_pair hne, XB]
      have : zz (fig1A v) = zbarQ (lab (fig1A v)) (L.factorization (lab (fig1A v))) := by
        simp [hzz, zLab, ha, hAin]
      rw [this]; simp [Xbar, hAp]
  -- the sets `R(I) ∩ 𝒮` and the rest
  set Good : Fin S.n → Prop := fun j => ¬ Killed j with hGood
  set Jv : ℕ → Finset (Fin S.n) := fun v => univ.filter (fun j => Good j ∧ (S.m j).primeFactors = I v)
  set img := (range 10).image I with himg
  set Jr : Finset (Fin S.n) := univ.filter (fun j => Good j ∧ (S.m j).primeFactors ∉ img)
  obtain ⟨Rv, hRv⟩ : ∃ Rv : ℕ → Finset ℕ, ∀ v,
      Rv v = (range L).filter (fun x => (∃ j ∈ Jv v, InClass (S.m j) (S.a j) x) ∧ InSlab Av L x) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Rest, hRest⟩ : ∃ Rest : Finset ℕ,
      Rest = (range L).filter (fun x => (∃ j ∈ Jr, InClass (S.m j) (S.a j) x) ∧ InSlab Av L x) :=
    ⟨_, rfl⟩
  have hcov : (range L).filter (InSlab Av L) ⊆ (range 10).biUnion Rv ∪ Rest := by
    intro x hx
    have hx' := mem_filter.mp hx
    obtain ⟨j, hj⟩ := hS x
    have hin : InClass (S.m j) (S.a j) x := hj
    have hg : Good j := fun hk => hmiss j hk x hin hx'.2
    rw [mem_union]
    by_cases hi : (S.m j).primeFactors ∈ img
    · left
      obtain ⟨v, hv, hve⟩ := mem_image.mp hi
      rw [mem_biUnion]
      refine ⟨v, hv, ?_⟩
      rw [hRv]
      exact mem_filter.mpr ⟨hx'.1, ⟨j, mem_filter.mpr ⟨mem_univ _, hg, hve.symm⟩, hin⟩, hx'.2⟩
    · right
      rw [hRest]
      exact mem_filter.mpr ⟨hx'.1, ⟨j, mem_filter.mpr ⟨mem_univ _, hg, hi⟩, hin⟩, hx'.2⟩
  -- `|R_v| = tP · u_v`, `u_v ≤ ū_v`
  set u : ℕ → ℚ := fun v => ((Rv v).card : ℚ) / tP with hudef
  have hRvu : ∀ v, ((Rv v).card : ℚ) = tP * u v := fun v => (mul_div_cancel₀ _ htP.ne').symm
  have hu0 : ∀ v ∈ range 10, 0 ≤ u v := fun v _ => div_nonneg (Nat.cast_nonneg _) htP.le
  have hule : ∀ v ∈ range 10, u v ≤ zz (fig1A v) * zz (fig1B v) := by
    intro v hv
    have hv' := mem_range.mp hv
    have h1 := card_union_class_slab_le Av hL hAv hσ S.m S.a (Jv v) (fun j _ => hmL j)
    have h2 := hsupp (I v) (hIP v hv') (Jv v) (fun j hj => (mem_filter.mp hj).2)
    rw [← hUI v hv']
    simp only [hudef]
    rw [div_le_iff₀ htP]
    rw [hRv]
    convert (h1.trans (mul_le_mul_of_nonneg_left h2 htP.le)).trans_eq (mul_comm _ _) using 2
    exact card_filter_inst _ _ _
  -- exact pair count on the edges
  have hpair : ∀ e ∈ fig1E, (((Rv e.1 ∩ Rv e.2).card : ℚ)) = tP * (u e.1 * u e.2) := by
    intro e he
    have hper : ∀ v < 10, Periodic (Qt L (I v)) (fun x => ∃ j ∈ Jv v, InClass (S.m j) (S.a j) x) := by
      intro v hv x
      refine exists_congr fun j => and_congr_right fun hj => (inClass_periodic _ ?_) x
      exact dvd_Qt hL (hmL j) (hIP v hv) (mem_filter.mp hj).2.2.le
    have h1 := mem_range.mp (fig1E_mem e he).1
    have h2 := mem_range.mp (fig1E_mem e he).2
    have key := card_pair_slab Av hL hAv (hIP _ h1) (hIP _ h2) (hIdisj e he) (hper _ h1) (hper _ h2)
    have hint : Rv e.1 ∩ Rv e.2 = (range L).filter (fun x => (∃ j ∈ Jv e.1, InClass (S.m j) (S.a j) x) ∧
        (∃ j ∈ Jv e.2, InClass (S.m j) (S.a j) x) ∧ InSlab Av L x) := by
      ext x; simp only [hRv, mem_inter, mem_filter]; tauto
    rw [hint]
    have kq : (((range L).filter (fun x => (∃ j ∈ Jv e.1, InClass (S.m j) (S.a j) x) ∧
        (∃ j ∈ Jv e.2, InClass (S.m j) (S.a j) x) ∧ InSlab Av L x)).card : ℚ) * tP =
        ((Rv e.1).card : ℚ) * (Rv e.2).card := by
      rw [← hcardS, hRv, hRv]
      have := congrArg (fun n : ℕ => (n : ℚ)) key
      push_cast at this
      convert this using 2
      all_goals exact card_filter_inst _ _ _
    rw [hRvu, hRvu] at kq
    refine mul_right_cancel₀ htP.ne' (kq.trans ?_)
    ring
  -- the forest lemma on Figure 1
  have hforest := fig1_union_card Rv
  have hpi : ∑ v ∈ range 10, parentInter Rv fig1Par v = ∑ e ∈ fig1E, (Rv e.1 ∩ Rv e.2).card := by
    simp [sum_range_succ, parentInter, fig1Par, fig1E]
    ring
  -- the rest
  have hrest : ((Rest.card : ℚ)) ≤ tP * ∑ t ∈ P.powerset \ img, Ubar L p₁ t := by
    have hr := card_union_class_slab_le Av hL hAv hσ S.m S.a Jr (fun j _ => hmL j)
    rw [hRest]
    refine (le_of_eq ?_).trans (hr.trans ?_)
    · exact congrArg _ (card_filter_inst _ _ _)
    apply mul_le_mul_of_nonneg_left _ htP.le
    rw [← sum_fiberwise_of_maps_to (g := fun j => (S.m j).primeFactors) (t := P.powerset \ img)]
    · apply sum_le_sum
      intro t ht
      exact hsupp t (mem_powerset.mp (mem_sdiff.mp ht).1) _ fun j hj =>
        ⟨(mem_filter.mp (mem_filter.mp hj).1).2.1, (mem_filter.mp hj).2⟩
    · intro j hj
      exact mem_sdiff.mpr ⟨mem_powerset.mpr (hsuppP j), (mem_filter.mp hj).2.2⟩
  -- 1 ≤ F(u) + rest
  have hmain : 1 ≤ Fml (range 10) fig1E u + ∑ t ∈ P.powerset \ img, Ubar L p₁ t := by
    have c1 : tP ≤ (((range 10).biUnion Rv).card : ℚ) + Rest.card := by
      rw [← hcardS]; exact_mod_cast (card_le_card hcov).trans (card_union_le _ _)
    have c2 : (((range 10).biUnion Rv).card : ℚ) + ∑ e ∈ fig1E, ((Rv e.1 ∩ Rv e.2).card : ℚ) ≤
        ∑ v ∈ range 10, ((Rv v).card : ℚ) := by
      rw [hpi] at hforest; exact_mod_cast hforest
    rw [sum_congr rfl hpair, sum_congr rfl fun v _ => hRvu v, ← mul_sum, ← mul_sum] at c2
    have c3 : tP ≤ tP * (Fml (range 10) fig1E u + ∑ t ∈ P.powerset \ img, Ubar L p₁ t) := by
      unfold Fml; nlinarith
    exact (le_mul_iff_one_le_right htP).mp (by simpa using c3)
  -- G1 (note §7)
  have hz : ∀ i, 0 ≤ zz i := by
    intro i; simp only [hzz, zLab]; split_ifs with h1 h2
    · exact hz10
    · have hi5 : i ∈ Icc 1 5 := by simp only [mem_Icc] at h2 ⊢; omega
      have hne : lab i ≠ p₁ := fun h => h1 (hinj (mem_coe.mpr hi5) (mem_coe.mpr (by decide : (1 : ℕ) ∈ Icc 1 5)) h)
      have := hXb0 (lab i) (hlab i hi5)
      simp only [hXb, Xbar, hne, ite_false] at this; exact this
    · exact le_refl 0
  have hz1 : zz 1 ≤ 1 / 3 := by
    simp only [hzz, zLab, ite_true]
    exact zbar_one_le_third _ (by exact_mod_cast hP3 p₁ hp₁P) _ (hs1 p₁ hp₁P)
  have hzi : ∀ i ∈ Icc 2 5, zz i ≤ 1 / 2 := by
    intro i hi
    have h1 : i ≠ 1 := by simp only [mem_Icc] at hi; omega
    have hP := hlab i (by simp only [mem_Icc] at hi ⊢; omega)
    have h5 : 5 ≤ lab i := by
      have := hP3 _ hP; have := h3 i hi
      have hodd' : lab i ≠ 4 := fun h => by
        have := (hPp _ hP); rw [h] at this; exact absurd this (by decide)
      omega
    simp only [hzz, zLab, h1, hi, ite_false, ite_true]
    exact zbar_le_half _ (by exact_mod_cast h5) _
  have hG1 := fig1_F_le zz hz hz1 (hzi 2 (by decide)) (hzi 3 (by decide)) (hzi 4 (by decide))
    (hzi 5 (by decide)) u hu0 hule
  -- the algebra (note §5, §8)
  have hsumv : ∑ v ∈ range 10, zz (fig1A v) * zz (fig1B v) + ∑ t ∈ P.powerset \ img, Ubar L p₁ t =
      g1N L p₁ - 1 := by
    rw [← sum_Ubar L p₁ hp₁P]
    have himgP : img ⊆ P.powerset := fun t ht => by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp ht; exact mem_powerset.mpr (hIP v (mem_range.mp hv))
    rw [← sum_sdiff himgP, himg, sum_image hIinj, add_comm]
    congr 1
    exact sum_congr rfl fun v hv => (hUI v (mem_range.mp hv)).symm
  have hedge : ∑ e ∈ fig1E, zz (fig1A e.1) * zz (fig1B e.1) * (zz (fig1A e.2) * zz (fig1B e.2)) =
      zz 1 * (3 * zz 2 * zz 3 * zz 4 + 3 * zz 2 * zz 3 * zz 5 + 2 * zz 2 * zz 4 * zz 5 + zz 3 * zz 4 * zz 5) := by
    simp [fig1E, fig1A, fig1B]; ring
  unfold Fml at hG1
  have hgoal : gN L lab = g1N L p₁ - zz 1 * (3 * zz 2 * zz 3 * zz 4 + 3 * zz 2 * zz 3 * zz 5 +
      2 * zz 2 * zz 4 * zz 5 + zz 3 * zz 4 * zz 5) := rfl
  rw [hgoal]
  have hm := hmain
  unfold Fml at hm
  linarith

end Erdos7
