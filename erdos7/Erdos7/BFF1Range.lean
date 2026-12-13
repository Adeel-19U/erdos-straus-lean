import Erdos7.BFF1Cert

/-!
# BFF condition I over a range: the pruned factorisation tree (Brief 116)

`bffRange N = true` certifies, by one kernel computation, that every odd `n < N` has `ψ(n) < 1` (`ψ` as in
`BFF1.lean`), so by `bff1` (Berger–Felzenbaum–Fraenkel 1986) no covering with distinct odd moduli `> 1` has lcm
`n`. The computation is a depth-first search over factorisations `n = m · r` in which `m = ∏ pᵢ ^ sᵢ` collects the
primes `< p` and every prime factor of `r` is `≥ p` (`p` odd). A node is closed by:

* **the range prune** (`gOK`, `psiN_lt_of_gOK`): if `m · p ^ (t + 1) ≥ N`, then `r` has at most `t` distinct
  prime factors, each `≥ p`, and each has `x̄ ≤ 1 / (q - 2) ≤ 1 / (p - 2)` (`xbar_le_inv`). `ψ` is monotone in the
  coordinates (`psiOf_mono`) and in adding coordinates (`mono_k`, using `∏ (1 + x̄) ≥ 1`), so
  `ψ(m r) ≤ A (1 + y) ^ t - S - t y - 1` with `y = 1 / (p - 2)`, `A = ∏ (1 + x̄)`, `S = ∑ x̄` over the primes of
  `m`; `gOK` checks that this is `< 1`, in `ℕ`;
* or `m · p ≥ N` (no `r > 1` left);
* otherwise it branches on `v_p(r)` (if `p` is prime) and moves to `p + 2`. The leaf `r = 1` (that is, `n = m p^s`)
  is checked exactly (`C < 2B + D`, as in `psiCheck`).

The search is run entirely by the kernel (`decide +kernel`); the Python generator `scripts/e7_bff1range.py` only
mirrors it, to count nodes and to find the first odd `n` it cannot close. Deficiency (`σ`) is not needed: every odd
`n < 6,891,885` already has `ψ(n) < 1` (computed by the script; certified here). `6,891,885 = 3⁴·5·7·11·13·17` is the
first odd `n` with `ψ(n) ≥ 1` (BFF I's frontier).
-/

namespace Erdos7

open Finset

/-! ## Completeness of trial division -/

theorem noDivFrom_of_prime {p : ℕ} (hp : p.Prime) : ∀ f d, 2 ≤ d → p < (d + f) * (d + f) →
    noDivFrom p (f + 1) d = true := by
  intro f
  induction f with
  | zero => intro d _ h; simp only [Nat.add_zero] at h; simp [noDivFrom, h]
  | succ f ih =>
    intro d hd h
    unfold noDivFrom
    split_ifs with hlt
    · rfl
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨fun hmod => ?_, ih (d + 1) (by omega) (by rw [show d + 1 + f = d + (f + 1) by ring]; exact h)⟩
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1
      · omega
      · subst h1; push Not at hlt; nlinarith

theorem primeB_of_prime {p : ℕ} (hp : p.Prime) : primeB p = true := by
  have h2 := hp.two_le
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨h2, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  exact noDivFrom_of_prime hp k 2 le_rfl (by nlinarith)

/-! ## Prefix states -/

/-- `fs` is the factorisation of `m` and all its primes are `< p`. -/
def PrefixOK (fs : List (ℕ × ℕ)) (m p : ℕ) : Prop :=
  (∀ x ∈ fs, x.1.Prime ∧ 1 ≤ x.2 ∧ x.1 < p) ∧ (fs.map Prod.fst).Nodup ∧ lprod fs = m

theorem PrefixOK.mono {fs : List (ℕ × ℕ)} {m p p' : ℕ} (h : PrefixOK fs m p) (hp : p ≤ p') : PrefixOK fs m p' :=
  ⟨fun x hx => ⟨(h.1 x hx).1, (h.1 x hx).2.1, by have := (h.1 x hx).2.2; omega⟩, h.2.1, h.2.2⟩

theorem PrefixOK.cons {fs : List (ℕ × ℕ)} {m p s : ℕ} (h : PrefixOK fs m p) (hp : p.Prime) (hs : 1 ≤ s) :
    PrefixOK ((p, s) :: fs) (m * p ^ s) (p + 2) := by
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hp, hs, by simp⟩
    · have := h.1 x hx; exact ⟨this.1, this.2.1, by omega⟩
  · simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun x hx he => by have := (h.1 x hx).2.2; omega, h.2.1⟩
  · rw [← h.2.2]; simp only [lprod, List.map_cons, List.prod_cons]; ring

theorem PrefixOK.ne_zero {fs : List (ℕ × ℕ)} {m p : ℕ} (h : PrefixOK fs m p) : m ≠ 0 :=
  h.2.2 ▸ lprod_ne_zero fs (fun x hx => (h.1 x hx).1)

/-! ## `x̄ ≤ 1 / (q - 2)` and monotonicity in the number of primes -/

theorem xbar_le_inv {q : ℕ} (hq : 3 ≤ q) (s : ℕ) : xbar q s ≤ 1 / ((q : ℚ) - 2) := by
  have h3 : (3 : ℚ) ≤ q := by exact_mod_cast hq
  have hs : (1 : ℚ) ≤ (q : ℚ) ^ s := one_le_pow₀ (by linarith)
  unfold xbar
  rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith

theorem mono_k {A y : ℚ} (hA : 1 ≤ A) (hy : 0 ≤ y) {k t : ℕ} (h : k ≤ t) :
    A * (1 + y) ^ k - k * y ≤ A * (1 + y) ^ t - t * y := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    have h1 : 1 ≤ A * (1 + y) ^ n := by
      have : (1 : ℚ) ≤ (1 + y) ^ n := one_le_pow₀ (by linarith)
      nlinarith
    push_cast
    rw [pow_succ]
    nlinarith

/-! ## `tcnt`: how many factors `p` fit -/

/-- `tcnt N x p f`: the largest `t ≤ f` with `x · p ^ t < N` (when `x < N`). -/
def tcnt (N x p : ℕ) : ℕ → ℕ
  | 0 => 0
  | f + 1 => if x * p < N then tcnt N (x * p) p f + 1 else 0

theorem le_tcnt (N p : ℕ) (hp : 1 ≤ p) : ∀ f k x, x * p ^ k < N → k ≤ f → k ≤ tcnt N x p f := by
  intro f
  induction f with
  | zero => intro k x _ hk; omega
  | succ f ih =>
    intro k x hx hk
    rcases k with _ | k
    · exact Nat.zero_le _
    have h1 : x * p ≤ x * p ^ (k + 1) := Nat.mul_le_mul_left _ (by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (k + 1) := Nat.pow_le_pow_right hp (by omega))
    simp only [tcnt, show x * p < N by omega, ite_true]
    have := ih k (x * p) (by rw [mul_assoc, ← pow_succ']; exact hx) (by omega)
    omega

/-! ## The bound for `ψ(m r)` -/

/-- **Range prune, analytic part.** If `fs` lists `m` with primes `< p` and every prime factor of `r` is `≥ p ≥ 3`,
then `ψ(m r) ≤ A (1 + y) ^ k - S - k y - 1` with `k = ω(r)`, `y = 1/(p - 2)`, `A = ∏ (1 + x̄)` and `S = ∑ x̄` over
the primes of `m`. -/
theorem psiN_mul_le {fs : List (ℕ × ℕ)} {m p r : ℕ} (hfs : PrefixOK fs m p) (hp : 3 ≤ p) (hr : r ≠ 0)
    (hrp : ∀ q, q.Prime → q ∣ r → p ≤ q) :
    psiN (m * r) ≤ (∏ q ∈ (fs.map Prod.fst).toFinset, (1 + xbar q ((m * r).factorization q))) *
        (1 + 1 / ((p : ℚ) - 2)) ^ r.primeFactors.card -
      ∑ q ∈ (fs.map Prod.fst).toFinset, xbar q ((m * r).factorization q) -
      r.primeFactors.card * (1 / ((p : ℚ) - 2)) - 1 := by
  have hm := hfs.ne_zero
  have hp' : ∀ x ∈ fs, x.1.Prime := fun x hx => (hfs.1 x hx).1
  have hfac := factorization_lprod fs hp'
  rw [hfs.2.2] at hfac
  set Pm := (fs.map Prod.fst).toFinset with hPm
  have hPF : m.primeFactors = Pm := by
    ext q
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hPm, List.mem_toFinset, List.mem_map]
    constructor
    · intro hq
      by_contra hc
      apply hq
      rw [hfac, List.filter_eq_nil_iff.mpr (fun z hz h => hc ⟨z, hz, by simpa using h⟩)]
      rfl
    · rintro ⟨x, hx, rfl⟩
      rw [hfac, sum_filter_key fs hfs.2.1 x hx]; have := (hfs.1 x hx).2.1; omega
  have hdisj : Disjoint Pm r.primeFactors := by
    rw [Finset.disjoint_left]
    intro q hq hqr
    rw [hPm, List.mem_toFinset, List.mem_map] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    have := hrp x.1 (Nat.prime_of_mem_primeFactors hqr) (Nat.dvd_of_mem_primeFactors hqr)
    have := (hfs.1 x hx).2.2
    omega
  set X : ℕ → ℚ := fun q => xbar q ((m * r).factorization q) with hX
  set y : ℚ := 1 / ((p : ℚ) - 2) with hy
  set Y : ℕ → ℚ := fun q => if q ∈ Pm then X q else y with hY
  have hpsi : psiN (m * r) = psiOf (Pm ∪ r.primeFactors) X := by
    unfold psiN; rw [Nat.primeFactors_mul hm hr, hPF]
  rw [hpsi]
  refine (psiOf_mono _ (Y := Y) (fun q hq => ?_) (fun q hq => ?_)).trans (le_of_eq ?_)
  · have : q.Prime := by
      rcases mem_union.mp hq with h | h
      · rw [← hPF] at h; exact Nat.prime_of_mem_primeFactors h
      · exact Nat.prime_of_mem_primeFactors h
    exact xbar_nonneg this.two_le _
  · by_cases hq' : q ∈ Pm
    · simp [hY, hq']
    · have hqr : q ∈ r.primeFactors := by
        rcases mem_union.mp hq with h | h
        · exact absurd h hq'
        · exact h
      have hqp := hrp q (Nat.prime_of_mem_primeFactors hqr) (Nat.dvd_of_mem_primeFactors hqr)
      simp only [hY, hq', ite_false, hX, hy]
      refine (xbar_le_inv (by omega) _).trans ?_
      have : (3 : ℚ) ≤ p := by exact_mod_cast hp
      have : (p : ℚ) ≤ q := by exact_mod_cast hqp
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · unfold psiOf
    rw [prod_union hdisj, sum_union hdisj]
    have e1 : ∏ q ∈ Pm, (1 + Y q) = ∏ q ∈ Pm, (1 + X q) := prod_congr rfl fun q hq => by simp [hY, hq]
    have e2 : ∑ q ∈ Pm, Y q = ∑ q ∈ Pm, X q := sum_congr rfl fun q hq => by simp [hY, hq]
    have hnot : ∀ q ∈ r.primeFactors, q ∉ Pm := fun q hq h => Finset.disjoint_left.mp hdisj h hq
    have e3 : ∏ q ∈ r.primeFactors, (1 + Y q) = (1 + y) ^ r.primeFactors.card := by
      rw [prod_congr rfl (g := fun _ => 1 + y) fun q hq => by simp [hY, hnot q hq]]; exact prod_const _
    have e4 : ∑ q ∈ r.primeFactors, Y q = r.primeFactors.card * y := by
      rw [sum_congr rfl (g := fun _ => y) fun q hq => by simp [hY, hnot q hq]]; simp
    rw [e1, e2, e3, e4]; ring

/-! ## The certified checks -/

/-- **Range prune**, in `ℕ`: with `t = tcnt N m p N`, `d = p - 2`, `C (d + 1) ^ t d < (2B + D) d ^ (t + 1) + t B d ^ t`,
i.e. `(C/B)(1 + 1/d) ^ t - D/B - t/d - 1 < 1`. -/
def gOK (N B C D m p : ℕ) : Bool :=
  decide (C * (p - 2 + 1) ^ tcnt N m p N * (p - 2) <
    (2 * B + D) * (p - 2) ^ (tcnt N m p N + 1) + tcnt N m p N * B * (p - 2) ^ tcnt N m p N)

theorem bcd_facts {fs : List (ℕ × ℕ)} {m p r : ℕ} (hfs : PrefixOK fs m p) (hr : r ≠ 0)
    (hrp : ∀ q, q.Prime → q ∣ r → p ≤ q) :
    let A := ∏ q ∈ (fs.map Prod.fst).toFinset, (1 + xbar q ((m * r).factorization q))
    let S := ∑ q ∈ (fs.map Prod.fst).toFinset, xbar q ((m * r).factorization q)
    0 < ((bcd fs).1 : ℚ) ∧ A * (bcd fs).1 = (bcd fs).2.1 ∧ S * (bcd fs).1 = (bcd fs).2.2 ∧ 1 ≤ A := by
  intro A S
  have hm := hfs.ne_zero
  have hp' : ∀ x ∈ fs, x.1.Prime := fun x hx => (hfs.1 x hx).1
  have hX : ∀ x ∈ fs, xbar x.1 ((m * r).factorization x.1) = xbar x.1 x.2 := by
    intro x hx
    have hfac := factorization_lprod fs hp' x.1
    rw [hfs.2.2, sum_filter_key fs hfs.2.1 x hx] at hfac
    have hr0 : r.factorization x.1 = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd => by
      have := hrp x.1 (hp' x hx) hd; have := (hfs.1 x hx).2.2; omega
    rw [Nat.factorization_mul hm hr, Finsupp.add_apply, hfac, hr0, Nat.add_zero]
  obtain ⟨h1, h2, h3⟩ := bcd_spec (fun q => xbar q ((m * r).factorization q)) fs hfs.2.1
    (fun x hx => (hp' x hx).two_le) hX
  refine ⟨h1, h2, h3, ?_⟩
  refine Finset.one_le_prod₀ fun q hq => ?_
  have : q.Prime := by
    rw [List.mem_toFinset, List.mem_map] at hq; obtain ⟨x, hx, rfl⟩ := hq; exact hp' x hx
  have := xbar_nonneg this.two_le ((m * r).factorization q)
  linarith

theorem psiN_lt_of_gOK {fs : List (ℕ × ℕ)} {N B C D m p : ℕ} (hfs : PrefixOK fs m p) (hbcd : bcd fs = (B, C, D))
    (hp : 3 ≤ p) (hg : gOK N B C D m p = true) {r : ℕ} (hr : r ≠ 0) (hrp : ∀ q, q.Prime → q ∣ r → p ≤ q)
    (hN : m * r < N) : psiN (m * r) < 1 := by
  have hm := hfs.ne_zero
  set k := r.primeFactors.card
  set t := tcnt N m p N
  -- `k ≤ t`
  have hpk : p ^ k ≤ r := by
    calc p ^ k ≤ ∏ q ∈ r.primeFactors, q :=
          Finset.pow_card_le_prod _ _ _ fun q hq => hrp q (Nat.prime_of_mem_primeFactors hq)
            (Nat.dvd_of_mem_primeFactors hq)
      _ ≤ r := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd r)
  have hmpk : m * p ^ k < N := lt_of_le_of_lt (Nat.mul_le_mul_left _ hpk) hN
  have hkN : k ≤ N := by
    have : k < 2 ^ k := Nat.lt_two_pow_self
    have : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left (by omega) k
    have : p ^ k ≤ m * p ^ k := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm)
    omega
  have hkt : k ≤ t := le_tcnt N p (by omega) N k m hmpk hkN
  -- the analytic bound
  have hle := psiN_mul_le hfs hp hr hrp
  obtain ⟨hB, hC, hD, hA⟩ := bcd_facts hfs hr hrp
  rw [hbcd] at hB hC hD
  simp only at hB hC hD
  set A := ∏ q ∈ (fs.map Prod.fst).toFinset, (1 + xbar q ((m * r).factorization q))
  set S := ∑ q ∈ (fs.map Prod.fst).toFinset, xbar q ((m * r).factorization q)
  set dq : ℚ := (p : ℚ) - 2 with hdq
  have hd1 : (1 : ℚ) ≤ dq := by
    have : (3 : ℚ) ≤ p := by exact_mod_cast hp
    rw [hdq]; linarith
  set y : ℚ := 1 / dq with hy
  have hy0 : 0 ≤ y := by positivity
  have hmono := mono_k hA hy0 hkt
  -- the check, in `ℚ`
  simp only [gOK, decide_eq_true_eq] at hg
  have hg' : (C : ℚ) * (dq + 1) ^ t * dq < (2 * B + D) * dq ^ (t + 1) + t * B * dq ^ t := by
    have e : ((p - 2 : ℕ) : ℚ) = dq := by rw [hdq, Nat.cast_sub (by omega)]; push_cast; ring
    have := (Nat.cast_lt (α := ℚ)).mpr hg
    push_cast [e] at this
    exact this
  have hE : (1 + y) ^ t * dq ^ t = (dq + 1) ^ t := by
    rw [← mul_pow]; congr 1; rw [hy]; field_simp
  rw [← hC, ← hD, ← hE] at hg'
  have hdt : 0 < dq ^ t := by positivity
  have key : A * (1 + y) ^ t * dq < (2 + S) * dq + t := by
    have h2 : (A * (1 + y) ^ t * dq) * (B * dq ^ t) < ((2 + S) * dq + t) * (B * dq ^ t) := by
      have : (A * B) * ((1 + y) ^ t * dq ^ t) * dq = (A * (1 + y) ^ t * dq) * (B * dq ^ t) := by ring
      rw [pow_succ] at hg'
      nlinarith
    exact lt_of_mul_lt_mul_right h2 (by positivity)
  have hyd : y * dq = 1 := by rw [hy]; field_simp
  have : A * (1 + y) ^ t - S - t * y - 1 < 1 := by
    by_contra hc
    push Not at hc
    have : (2 + S) * dq + t ≤ A * (1 + y) ^ t * dq := by nlinarith
    linarith
  linarith

/-- The leaf `r = 1`: `C < 2B + D` gives `ψ(m) < 1`. -/
theorem psiN_lt_of_leaf {fs : List (ℕ × ℕ)} {m p B C D : ℕ} (hfs : PrefixOK fs m p) (hp : 3 ≤ p)
    (hbcd : bcd fs = (B, C, D)) (h : C < 2 * B + D) : psiN m < 1 := by
  have hrp : ∀ q, q.Prime → q ∣ 1 → p ≤ q := fun q hq h => absurd (Nat.eq_one_of_dvd_one h) hq.ne_one
  have hle := psiN_mul_le hfs hp one_ne_zero hrp
  obtain ⟨hB, hC, hD, -⟩ := bcd_facts hfs one_ne_zero hrp
  rw [hbcd] at hB hC hD
  simp only [Nat.primeFactors_one, card_empty, pow_zero, mul_one, Nat.cast_zero, zero_mul, sub_zero] at hle hB hC hD
  have h' : (C : ℚ) < 2 * B + D := by exact_mod_cast h
  rw [← hC, ← hD] at h'
  have : (∏ q ∈ (fs.map Prod.fst).toFinset, (1 + xbar q (m.factorization q))) -
      ∑ q ∈ (fs.map Prod.fst).toFinset, xbar q (m.factorization q) < 2 := by
    by_contra hc; push Not at hc; nlinarith
  linarith

/-! ## The search -/

/-- The pruned depth-first search. State: `(B, C, D) = bcd fs` for the prefix `m`, the next candidate prime `p`
(odd), and `pk = p ^ s` (`s ≥ 1`): the node covers `n = m r` with `r > 1`, all prime factors of `r` `≥ p`, and
`p ∣ r → pk ∣ r`. -/
def go : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, N, B, C, D, m, p, pk =>
    gOK N B C D m p || decide (N ≤ m * p) ||
      (if primeB p then
        (if N ≤ m * pk then go f N B C D m (p + 2) (p + 2)
         else
          decide (C * (pk - 1 + ((p - 2) * pk + 1)) <
              2 * (B * ((p - 2) * pk + 1)) + (D * ((p - 2) * pk + 1) + (pk - 1) * B)) &&
            go f N (B * ((p - 2) * pk + 1)) (C * (pk - 1 + ((p - 2) * pk + 1)))
              (D * ((p - 2) * pk + 1) + (pk - 1) * B) (m * pk) (p + 2) (p + 2) &&
            go f N B C D m p (pk * p))
       else go f N B C D m (p + 2) (p + 2))

theorem primes_ge_add_two {p r : ℕ} (hp3 : 3 ≤ p) (hpo : p % 2 = 1) (hrp : ∀ q, q.Prime → q ∣ r → p ≤ q)
    (hne : ∀ q, q.Prime → q ∣ r → q ≠ p) : ∀ q, q.Prime → q ∣ r → p + 2 ≤ q := by
  intro q hq hd
  have h1 := hrp q hq hd
  have h2 := hne q hq hd
  rcases hq.eq_two_or_odd with h | h
  · omega
  · omega

theorem go_sound (N : ℕ) : ∀ f B C D m p pk (fs : List (ℕ × ℕ)), go f N B C D m p pk = true →
    PrefixOK fs m p → bcd fs = (B, C, D) → 3 ≤ p → p % 2 = 1 → (∃ s, 1 ≤ s ∧ pk = p ^ s) →
    ∀ r, 1 < r → (∀ q, q.Prime → q ∣ r → p ≤ q) → m * r < N → (p ∣ r → pk ∣ r) → psiN (m * r) < 1 := by
  intro f
  induction f with
  | zero => intro B C D m p pk fs h; simp [go] at h
  | succ f ih =>
    intro B C D m p pk fs h hfs hbcd hp3 hpo hpk r hr hrp hN hpr
    have hm0 := hfs.ne_zero
    have moveOn : (∀ q, q.Prime → q ∣ r → q ≠ p) → go f N B C D m (p + 2) (p + 2) = true →
        psiN (m * r) < 1 := fun hne hgo =>
      ih B C D m (p + 2) (p + 2) fs hgo (hfs.mono (by omega)) hbcd (by omega) (by omega) ⟨1, le_rfl, (pow_one _).symm⟩
        r hr (primes_ge_add_two hp3 hpo hrp hne) hN id
    simp only [go, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (hg | hNp) | h
    · exact psiN_lt_of_gOK hfs hbcd hp3 hg (by omega) hrp hN
    · exfalso
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show r ≠ 1 by omega)
      have := hrp q hq hqd
      have := Nat.le_of_dvd (by omega) hqd
      have : m * p ≤ m * r := Nat.mul_le_mul_left _ (by omega)
      omega
    · split_ifs at h with hpB hNk
      · -- `p` prime and `m · pk ≥ N`: `p ∤ r`
        refine moveOn (fun q _ hqd hqp => ?_) h
        subst hqp
        have := Nat.le_of_dvd (by omega) (hpr hqd)
        have : m * pk ≤ m * r := Nat.mul_le_mul_left _ this
        omega
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hleaf, hchild⟩, hnext⟩ := h
        obtain ⟨s, hs1, rfl⟩ := hpk
        have hpp := prime_of_primeB hpB
        by_cases hdiv : p ∣ r ∧ ¬ p ^ s * p ∣ r
        · -- `v_p(r) = s`
          obtain ⟨r', hr'⟩ := hpr hdiv.1
          have hpr' : ¬ p ∣ r' := fun h' => hdiv.2 (hr' ▸ mul_dvd_mul_left _ h')
          have hfs' := hfs.cons hpp hs1
          have hbcd' : bcd ((p, s) :: fs) = (B * ((p - 2) * p ^ s + 1), C * (p ^ s - 1 + ((p - 2) * p ^ s + 1)),
              D * ((p - 2) * p ^ s + 1) + (p ^ s - 1) * B) := by simp [bcd, hbcd]
          have e : m * r = m * p ^ s * r' := by rw [hr']; ring
          rw [e]
          rcases Nat.lt_or_ge 1 r' with h1 | h1
          · refine ih _ _ _ _ _ _ _ hchild hfs' hbcd' (by omega) (by omega) ⟨1, le_rfl, (pow_one _).symm⟩ r' h1
              (primes_ge_add_two hp3 hpo (fun q hq hqd => hrp q hq (hr' ▸ Dvd.dvd.mul_left hqd _))
                (fun q _ hqd hqp => hpr' (hqp ▸ hqd))) (by rw [← e]; exact hN) id
          · have : r' = 1 := by
              rcases Nat.lt_or_ge r' 1 with h0 | h0
              · have : r' = 0 := by omega
                subst this; simp at hr'; omega
              · omega
            subst this
            rw [mul_one]
            exact psiN_lt_of_leaf hfs' (by omega) hbcd' hleaf
        · exact ih B C D m p (p ^ s * p) fs hnext hfs hbcd hp3 hpo ⟨s + 1, by omega, by ring⟩ r hr hrp hN
            (fun h => by by_contra hc; exact hdiv ⟨h, hc⟩)
      · exact moveOn (fun q hq _ hqp => hpB (hqp ▸ primeB_of_prime hq)) h

/-- The whole range: every odd `n < N` (`go` started at `m = 1`, `p = 3`, with fuel `N`). -/
def bffRange (N : ℕ) : Bool := go N N 1 1 0 1 3 3

/-- **If `bffRange N` passes, every odd `n < N` has `ψ(n) < 1`.** -/
theorem psiN_lt_one_of_bffRange {N : ℕ} (h : bffRange N = true) {n : ℕ} (hn : n < N) (hodd : n % 2 = 1) :
    psiN n < 1 := by
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · have := go_sound N N 1 1 0 1 3 3 [] h ⟨by simp, by simp, by simp [lprod]⟩ (by simp [bcd]) le_rfl rfl
      ⟨1, le_rfl, rfl⟩ n h1 (fun q hq hqd => by
        rcases hq.eq_two_or_odd with h2 | h2
        · subst h2; omega
        · have := hq.two_le; omega) (by omega) id
    simpa using this
  · have : n = 1 := by omega
    subst this
    simp [psiN, psiOf]

/-- **BFF I over a range.** If `bffRange N` passes, no covering with distinct odd moduli `> 1` has lcm `< N`. -/
theorem odd_covering_lcm_ge_of_bffRange {N : ℕ} (h : bffRange N = true) (S : CongSys) (hS : S.Covers)
    (hA : S.Admissible) (hO : S.OddModuli) : N ≤ S.lcmModuli := by
  by_contra hlt
  push Not at hlt
  exact not_covers_of_psiN_lt S hA rfl
    (psiN_lt_one_of_bffRange h hlt (Nat.odd_iff.mp (S.odd_lcmModuli hO))) hS

end Erdos7
