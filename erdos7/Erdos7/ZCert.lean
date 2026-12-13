import Erdos7.Shearer
import Erdos7.Density

/-!
# Kernel-checkable positivity certificates for `Z_{D(n)}` (Brief 104)

`CongSys.not_covers_of_divisors` (Brief 102) reduces "no covering with distinct moduli `> 1` and lcm `n`" to
`∀ t ∈ [0, 1], 0 < Z id (divisorsGtOne n) t`. Here `Z` (a sum over all subsets) is made evaluable and certified:

* `zpF`, `zpF_spec`: an integer coefficient list computed by the recurrence `Z_{v ∪ W} = Z_W − (t/v) Z_{W ∩ cop(v)}`
  (`Z_insert`); `Z id W t = ∑_k c_k (t/n)^k` whenever every element of `W` divides `n`. The recursion enumerates
  the pairwise-coprime subsets once (a few hundred for `n < 10⁵`).
* `hom`, `hom_spec`, `evalL_pos_of_hom`: a Bernstein-type certificate. For `q` of degree `≤ K`,
  `∑ q_i y^i (1+y)^{K−i} = (1+y)^K q(y/(1+y))`; if the left side has positive constant term and nonnegative
  coefficients and `q(1) > 0`, then `q > 0` on `[0, 1]`. (Its coefficients are the Bernstein coefficients of `q`
  times binomials; a larger `K` is degree elevation.)
* `divList`: the divisors `> 1` of `n`, found by `√`-pairing; `divisorsGtOne_subset_divList`.
* `zcheck`, `Z_pos_of_zcheck`: the per-`n` certificate; `CongSys.not_covers_of_zcheck`.
* `sigma_le_psig`: `σ(n) ≤ ∑_{e ≤ r, e ∣ n} (e + n/e)` for `n < (r+1)²` (`√`-pairing), used to dispose of
  deficient `n` quickly.
* `odd_covering_lcm_gt_100000`: **every odd covering (distinct moduli `> 1`) has lcm `> 100000`.** Each odd
  `n ∈ [945, 100000]` is deficient (Brief 98's density bound) or has a `zcheck` certificate (210 such `n`).

The method (Shearer's bound for the coprimality graph, and the use of `Z_{D(n)}` to exclude an lcm) is
Simpson–Zeilberger 1991 (Thm 3) and Hough–Nielsen 2019 (Thm 2); the `{3,5,7,11}`-smooth case is
Berger–Felzenbaum–Fraenkel 1986 (after Churchhouse 1968), and BFF 1987 excludes far more (`ω(lcm) ≥ 6`). Our
contribution is only the kernel-checked certificate. No `native_decide`; each `decide +kernel` is small.
-/

namespace Erdos7

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-! ## Integer coefficient lists -/

/-- Horner evaluation `∑ c_k x^k` of an integer coefficient list. -/
noncomputable def evalL : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => c + x * evalL cs x

/-- Coefficientwise sum. -/
def addL : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: addL p q

theorem evalL_nil (x : ℝ) : evalL [] x = 0 := rfl

theorem evalL_cons (c : ℤ) (cs : List ℤ) (x : ℝ) : evalL (c :: cs) x = c + x * evalL cs x := rfl

theorem evalL_addL (p q : List ℤ) (x : ℝ) : evalL (addL p q) x = evalL p x + evalL q x := by
  induction p generalizing q with
  | nil => simp [addL, evalL]
  | cons a p ih =>
    cases q with
    | nil => simp [addL, evalL]
    | cons b q => simp only [addL, evalL_cons, ih]; push_cast; ring

theorem evalL_map_mul (k : ℤ) (p : List ℤ) (x : ℝ) : evalL (p.map (k * ·)) x = k * evalL p x := by
  induction p with
  | nil => simp [evalL]
  | cons a p ih => simp only [List.map_cons, evalL_cons, ih]; push_cast; ring

theorem evalL_one (p : List ℤ) : evalL p 1 = (p.sum : ℝ) := by
  induction p with
  | nil => simp [evalL]
  | cons a p ih => simp [evalL_cons, ih]

/-! ## The coefficients of `Z` -/

/-- `zpF n f W`: coefficients `c_k` with `Z id W t = ∑ c_k (t/n)^k` (fuel `f ≥ |W|`). -/
def zpF (n : ℕ) : ℕ → List ℕ → List ℤ
  | 0, _ => [1]
  | _ + 1, [] => [1]
  | f + 1, v :: W =>
    addL (zpF n f W) (0 :: (zpF n f (W.filter fun u => Nat.gcd u v == 1)).map ((-((n / v : ℕ) : ℤ)) * ·))

theorem toFinset_filter_gcd (W : List ℕ) (v : ℕ) :
    (W.filter fun u => Nat.gcd u v == 1).toFinset = copSet id v W.toFinset := by
  ext u
  simp [copSet, Nat.Coprime]

theorem zpF_spec (n : ℕ) (hn : 0 < n) : ∀ (f : ℕ) (W : List ℕ), W.length ≤ f → W.Nodup → (∀ v ∈ W, v ∣ n) →
    ∀ t : ℝ, Z id W.toFinset t = evalL (zpF n f W) (t / n) := by
  intro f
  induction f with
  | zero =>
    intro W hW _ _ t
    have : W = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hW)
    subst this
    simp [zpF, evalL, Z_empty]
  | succ f ih =>
    intro W hW hnd hdv t
    cases W with
    | nil => simp [zpF, evalL, Z_empty]
    | cons v W =>
      have hvW : v ∉ W.toFinset := by simpa using (List.nodup_cons.mp hnd).1
      have hnd' := (List.nodup_cons.mp hnd).2
      have hlen : W.length ≤ f := by simp at hW; omega
      rw [List.toFinset_cons, Z_insert (m := id) hvW, ← toFinset_filter_gcd,
        ih W hlen hnd' (fun u hu => hdv u (List.mem_cons_of_mem _ hu)) t,
        ih _ ((List.length_filter_le _ _).trans hlen) (hnd'.filter _)
          (fun u hu => hdv u (List.mem_cons_of_mem _ (List.mem_of_mem_filter hu))) t]
      simp only [zpF, evalL_addL, evalL_cons, evalL_map_mul]
      have hv : v ∣ n := hdv v (List.mem_cons_self ..)
      have hv0 : (v : ℝ) ≠ 0 := by
        have : v ≠ 0 := fun h => by subst h; simp at hv; omega
        exact_mod_cast this
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      simp only [Int.cast_neg, Int.cast_natCast, Int.cast_zero, id]
      rw [Nat.cast_div hv hv0]
      field_simp
      ring

/-! ## Positivity on `[0, 1]` -/

/-- `(1 + y) · p`. -/
def mul1py (p : List ℤ) : List ℤ := addL p (0 :: p)

/-- `(1 + y)^K`. -/
def pow1py : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => mul1py (pow1py k)

/-- `hom q K = ∑_i q_i y^i (1 + y)^{K - i}`. -/
def hom : List ℤ → ℕ → List ℤ
  | [], _ => []
  | c :: cs, K => addL ((pow1py K).map (c * ·)) (0 :: hom cs (K - 1))

theorem evalL_pow1py (k : ℕ) (y : ℝ) : evalL (pow1py k) y = (1 + y) ^ k := by
  induction k with
  | zero => simp [pow1py, evalL]
  | succ k ih => simp only [pow1py, mul1py, evalL_addL, evalL_cons, ih]; push_cast; ring

theorem hom_spec (y : ℝ) (hy : 1 + y ≠ 0) :
    ∀ (q : List ℤ) (K : ℕ), q.length ≤ K + 1 → evalL (hom q K) y = (1 + y) ^ K * evalL q (y / (1 + y)) := by
  intro q
  induction q with
  | nil => intro K _; simp [hom, evalL]
  | cons c cs ih =>
    intro K hK
    cases K with
    | zero =>
      have : cs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hK; omega)
      subst this
      simp [hom, evalL, pow1py, addL]
    | succ K =>
      simp only [hom, evalL_addL, evalL_map_mul, evalL_pow1py, evalL_cons, Nat.add_sub_cancel]
      rw [ih K (by simp only [List.length_cons] at hK; omega)]
      field_simp
      ring

/-- Positive head, nonnegative tail. -/
def posL : List ℤ → Bool
  | [] => false
  | c :: cs => decide (0 < c) && cs.all (fun d => decide (0 ≤ d))

theorem evalL_nonneg (p : List ℤ) (hp : p.all (fun d => decide (0 ≤ d)) = true) (y : ℝ) (hy : 0 ≤ y) :
    0 ≤ evalL p y := by
  induction p with
  | nil => simp [evalL]
  | cons a p ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    rw [evalL_cons]
    have : (0 : ℝ) ≤ a := by exact_mod_cast hp.1
    have := ih hp.2
    positivity

theorem evalL_pos_of_posL (p : List ℤ) (hp : posL p = true) (y : ℝ) (hy : 0 ≤ y) : 0 < evalL p y := by
  cases p with
  | nil => simp [posL] at hp
  | cons a p =>
    simp only [posL, Bool.and_eq_true, decide_eq_true_eq] at hp
    rw [evalL_cons]
    have : (0 : ℝ) < a := by exact_mod_cast hp.1
    have := evalL_nonneg p hp.2 y hy
    positivity

/-- **Certificate ⇒ positivity on `[0, 1]`.** -/
theorem evalL_pos_of_hom (q : List ℤ) (K : ℕ) (hK : q.length ≤ K + 1) (hpos : posL (hom q K) = true)
    (h1 : 0 < q.sum) : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < evalL q t := by
  rintro t ⟨ht0, ht1⟩
  rcases ht1.lt_or_eq with ht1 | rfl
  · set y := t / (1 - t) with hy
    have h1t : 0 < 1 - t := by linarith
    have hy0 : 0 ≤ y := div_nonneg ht0 h1t.le
    have hy1 : 1 + y ≠ 0 := by positivity
    have hyt : y / (1 + y) = t := by rw [hy]; field_simp; ring
    have := hom_spec y hy1 q K hK
    rw [hyt] at this
    have hpos' := evalL_pos_of_posL _ hpos y hy0
    rw [this] at hpos'
    exact pos_of_mul_pos_right hpos' (by positivity)
  · rw [evalL_one]; exact_mod_cast h1

/-- `resc n c`: `c_k ↦ c_k n^{deg − k}`, so that `n · resc(c)(t) = n^{|c|} · c(t / n)`. -/
def resc (n : ℕ) : List ℤ → List ℤ
  | [] => []
  | c :: cs => (c * (n : ℤ) ^ cs.length) :: resc n cs

theorem evalL_resc (n : ℕ) (hn : 0 < n) (c : List ℤ) (t : ℝ) :
    n * evalL (resc n c) t = (n : ℝ) ^ c.length * evalL c (t / n) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  induction c with
  | nil => simp [resc, evalL]
  | cons a cs ih =>
    simp only [resc, evalL_cons, List.length_cons]
    have : (n : ℝ) * (t * evalL (resc n cs) t) = t * (n ^ cs.length * evalL cs (t / n)) := by
      rw [← ih]; ring
    push_cast
    rw [mul_add, this]
    field_simp
    ring

/-! ## The divisors `> 1`, by `√`-pairing -/

/-- `e ≤ r` with `e ∣ n`, `e > 0`. -/
def smallDivs (n r : ℕ) : List ℕ := (List.range (r + 1)).filter fun e => 0 < e && n % e == 0

/-- Candidate list of the divisors `> 1` of `n` (`r` with `n < (r+1)²`). -/
def divList (n r : ℕ) : List ℕ := (smallDivs n r ++ (smallDivs n r).map (n / ·)).dedup.erase 1

theorem mem_smallDivs {n r e : ℕ} : e ∈ smallDivs n r ↔ e ≤ r ∧ 0 < e ∧ e ∣ n := by
  simp [smallDivs, Nat.dvd_iff_mod_eq_zero]

theorem divList_nodup (n r : ℕ) : (divList n r).Nodup := (List.nodup_dedup _).erase _

theorem dvd_of_mem_divList {n r d : ℕ} (hd : d ∈ divList n r) : d ∣ n := by
  have := List.mem_of_mem_erase hd
  rw [List.mem_dedup, List.mem_append, List.mem_map] at this
  rcases this with h | ⟨e, he, rfl⟩
  · exact (mem_smallDivs.mp h).2.2
  · exact Nat.div_dvd_of_dvd (mem_smallDivs.mp he).2.2

theorem divisorsGtOne_subset_divList (n r : ℕ) (hn : 0 < n) (hr : n < (r + 1) * (r + 1)) :
    divisorsGtOne n ⊆ (divList n r).toFinset := by
  intro d hd
  simp only [divisorsGtOne, Finset.mem_erase, Nat.mem_divisors] at hd
  obtain ⟨hd1, hdn, -⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
  rw [List.mem_toFinset, divList, (List.nodup_dedup _).mem_erase_iff, List.mem_dedup, List.mem_append]
  refine ⟨hd1, ?_⟩
  by_cases hdr : d ≤ r
  · exact Or.inl (mem_smallDivs.mpr ⟨hdr, hd0, hdn⟩)
  · right
    obtain ⟨e, rfl⟩ := hdn
    have he0 : 0 < e := Nat.pos_of_mul_pos_left hn
    refine List.mem_map.mpr ⟨e, mem_smallDivs.mpr ⟨?_, he0, Dvd.intro_left d rfl⟩, Nat.mul_div_cancel _ he0⟩
    by_contra her
    push Not at hdr her
    exact (not_lt.mpr (Nat.mul_le_mul (Nat.succ_le_of_lt hdr) (Nat.succ_le_of_lt her))) hr

/-! ## The per-`n` certificate -/

/-- The certificate for `n` with divisor list `W`: rescaled coefficients, then the Bernstein-type test. -/
def zcheckL (n : ℕ) (W : List ℕ) : Bool :=
  let q := resc n (zpF n W.length W)
  posL (hom q (q.length - 1)) && decide (0 < q.sum)

/-- The certificate for `n`, with `r` a bound with `n < (r+1)²`. -/
def zcheck (n r : ℕ) : Bool := decide (0 < n) && decide (n < (r + 1) * (r + 1)) && zcheckL n (divList n r)

theorem Z_pos_of_zcheckL (n : ℕ) (hn : 0 < n) (W : List ℕ) (hnd : W.Nodup) (hdv : ∀ v ∈ W, v ∣ n)
    (h : zcheckL n W = true) : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < Z id W.toFinset t := by
  intro t ht
  simp only [zcheckL, Bool.and_eq_true, decide_eq_true_eq] at h
  set c := zpF n W.length W
  have hq := evalL_pos_of_hom (resc n c) _ (by omega) h.1 h.2 t ht
  rw [zpF_spec n hn W.length W le_rfl hnd hdv t]
  have hres := evalL_resc n hn c t
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have : 0 < (n : ℝ) ^ c.length * evalL c (t / n) := by rw [← hres]; positivity
  exact pos_of_mul_pos_right this (by positivity)

/-- **A `zcheck` certificate gives `Z_{D(n)} > 0` on `[0, 1]`.** -/
theorem Z_pos_of_zcheck (n r : ℕ) (h : zcheck n r = true) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < Z id (divisorsGtOne n) t := by
  simp only [zcheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hn, hr⟩, h⟩ := h
  exact Z_pos_of_path (m := id) (Z_pos_of_zcheckL n hn _ (divList_nodup n r) (fun v hv => dvd_of_mem_divList hv) h)
    _ (divisorsGtOne_subset_divList n r hn hr)

/-- **No covering with distinct moduli `> 1` has lcm `n` when `zcheck n r` holds.** -/
theorem CongSys.not_covers_of_zcheck (S : CongSys) (hA : S.Admissible) (n r : ℕ) (hn : S.lcmModuli = n)
    (h : zcheck n r = true) : ¬ S.Covers :=
  S.not_covers_of_divisors hA n hn (Z_pos_of_zcheck n r h)

/-- Cross-check (Brief 102's target): no covering with distinct moduli `> 1` has lcm `10395 = 3³·5·7·11` (also
`no_covering_dvd_10395`, by the fibre lemma). -/
theorem zcheck_10395 : zcheck 10395 101 = true := by decide +kernel

theorem not_covers_lcm_10395_shearer (S : CongSys) (hA : S.Admissible) (hn : S.lcmModuli = 10395) :
    ¬ S.Covers :=
  S.not_covers_of_zcheck hA 10395 101 hn zcheck_10395

/-! ## Deficient `n`, by `√`-pairing -/

/-- `psig n k = ∑_{e ≤ k, e ∣ n} (e + n / e)`, by plain recursion. -/
def psig (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => psig n k + if n % (k + 1) = 0 then (k + 1) + n / (k + 1) else 0

theorem psig_eq (n : ℕ) (hn : n ≠ 0) (k : ℕ) :
    psig n k = ∑ a ∈ n.divisors.filter (· ≤ k), (a + n / a) := by
  induction k with
  | zero =>
    rw [psig, Finset.sum_eq_zero]
    intro a ha
    simp only [Finset.mem_filter, Nat.mem_divisors] at ha
    obtain ⟨⟨hd, -⟩, ha0⟩ := ha
    have : a = 0 := by omega
    subst this
    exact absurd (Nat.eq_zero_of_zero_dvd hd) hn
  | succ k ih =>
    rw [psig, ih]
    by_cases h : n % (k + 1) = 0
    · have hmem : k + 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h, hn⟩
      have : n.divisors.filter (· ≤ k + 1) = insert (k + 1) (n.divisors.filter (· ≤ k)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨ha, hak⟩
          rcases Nat.lt_or_ge a (k + 1) with h' | h'
          · exact Or.inr ⟨ha, by omega⟩
          · exact Or.inl (by omega)
        · rintro (rfl | ⟨ha, hak⟩)
          · exact ⟨hmem, le_rfl⟩
          · exact ⟨ha, by omega⟩
      rw [this, Finset.sum_insert (by simp), ite_eq_left_iff.mpr (fun h' => absurd h h'), Nat.add_comm]
    · have : n.divisors.filter (· ≤ k + 1) = n.divisors.filter (· ≤ k) := by
        ext a
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨ha, hn'⟩, hak⟩
          refine ⟨⟨ha, hn'⟩, ?_⟩
          rcases Nat.lt_or_ge a (k + 1) with h' | h'
          · omega
          · have : a = k + 1 := by omega
            subst this
            exact absurd (Nat.mod_eq_zero_of_dvd ha) h
        · rintro ⟨ha, hak⟩
          exact ⟨ha, by omega⟩
      simp only [this, h, ↓reduceIte, Nat.add_zero]

/-- **`√`-pairing bound:** `σ(n) ≤ ∑_{e ≤ r, e ∣ n} (e + n/e)` whenever `n < (r+1)²`. -/
theorem sigma_le_psig (n r : ℕ) (hn : n ≠ 0) (hr : n < (r + 1) * (r + 1)) : σ 1 n ≤ psig n r := by
  rw [psig_eq n hn, sigma_one_apply, Finset.sum_add_distrib]
  set A := n.divisors.filter (· ≤ r)
  have hsub : n.divisors ⊆ A ∪ A.image (n / ·) := by
    intro d hd
    have hd' := Nat.mem_divisors.mp hd
    by_cases hdr : d ≤ r
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd, hdr⟩)
    · apply Finset.mem_union_right
      obtain ⟨e, he⟩ := hd'.1
      have he0 : 0 < e := by
        rcases Nat.eq_zero_or_pos e with h0 | h0
        · rw [h0, Nat.mul_zero] at he; exact absurd he hn
        · exact h0
      refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨Dvd.intro_left d he.symm, hn⟩, ?_⟩, ?_⟩
      · by_contra her
        push Not at hdr her
        rw [he] at hr
        exact (not_lt.mpr (Nat.mul_le_mul (Nat.succ_le_of_lt hdr) (Nat.succ_le_of_lt her))) hr
      · show n / e = d
        rw [he, Nat.mul_div_cancel _ he0]
  have h1 := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
  have h2 := Finset.sum_union_inter (s₁ := A) (s₂ := A.image (n / ·)) (f := fun d => d)
  have h3 : ∑ d ∈ A.image (n / ·), d ≤ ∑ a ∈ A, n / a :=
    Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
  omega

/-- `psO n k = ∑_{i < k, (2i+1) ∣ n} ((2i+1) + n/(2i+1))`: `psig` over odd `e` only (`Bool` test, for speed). -/
def psO (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => psO n k + bif (n % (2 * k + 1)).beq 0 then (2 * k + 1) + n / (2 * k + 1) else 0

theorem psO_eq (n : ℕ) (hn : n % 2 = 1) (k : ℕ) : psO n k = psig n (2 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h2 : ¬ n % (2 * k + 1 + 1) = 0 := by
      intro h
      have : 2 ∣ n := (Dvd.intro (k + 1) (by ring)).trans (Nat.dvd_of_mod_eq_zero h)
      have := Nat.mod_eq_zero_of_dvd this
      omega
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, psig, psig, ← ih]
    simp only [h2, ↓reduceIte, Nat.add_zero]
    show psO n k + (bif (n % (2 * k + 1)).beq 0 then (2 * k + 1) + n / (2 * k + 1) else 0) = _
    congr 1
    cases h : (n % (2 * k + 1)).beq 0
    · simp [Nat.ne_of_beq_eq_false h]
    · simp [Nat.eq_of_beq_eq_true h]

/-! ## The range `[945, 100000]` -/

/-- For odd `n` and `n < (2k+1)²`: `n` is deficient by `√`-pairing, or `zcheck n (2k)` holds. -/
def okN (n k : ℕ) : Bool :=
  n % 2 == 0 || (n.blt ((2 * k + 1) * (2 * k + 1)) && ((psO n k).blt (2 * n) || zcheck n (2 * k)))

/-- `okN` for the odd numbers `lo, lo + 2, …, lo + 2(c - 1)`, carrying the `√` bound `k` along (tail-recursive,
so the kernel's stack stays flat). -/
def chkOddR : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | lo, k, c + 1 =>
    okN lo (bif ((2 * k + 1) * (2 * k + 1)).ble lo then k + 1 else k) &&
      chkOddR (lo + 2) (bif ((2 * k + 1) * (2 * k + 1)).ble lo then k + 1 else k) c

theorem chkOddR_spec : ∀ (c lo k : ℕ), chkOddR lo k c = true → ∀ n, lo ≤ n → n < lo + 2 * c →
    n % 2 = lo % 2 → ∃ k', okN n k' = true := by
  intro c
  induction c with
  | zero => intro lo k _ n h1 h2; omega
  | succ c ih =>
    intro lo k h n h1 h2 h3
    simp only [chkOddR, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge n (lo + 2) with h' | h'
    · have : n = lo := by omega
      subst this; exact ⟨_, h.1⟩
    · exact ih (lo + 2) _ h.2 n h' (by omega) (by omega)

/-- **`okN n k` excludes `n` as the lcm of a covering with distinct moduli `> 1`.** -/
theorem not_covers_of_okN (S : CongSys) (hS : S.Covers) (hA : S.Admissible) (n k : ℕ) (hn : S.lcmModuli = n)
    (hodd : n % 2 = 1) (h : okN n k = true) : False := by
  have hn0 : n ≠ 0 := by omega
  simp only [okN, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at h
  rcases h with h | ⟨hr, h | h⟩
  · omega
  · have := two_mul_lcm_le_sigma S hS hA
    rw [hn] at this
    have := sigma_le_psig n (2 * k) hn0 hr
    rw [psO_eq n hodd] at h
    omega
  · exact S.not_covers_of_zcheck hA n (2 * k) hn h hS

end Erdos7
