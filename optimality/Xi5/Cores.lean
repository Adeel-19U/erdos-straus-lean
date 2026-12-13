import Xi5.Check

/-!
# The three cores

Each family class containing ξ(u) at level j (P = 17^j) gives a solution of one of three
"cores" (`Xi5/Families.lean`). This file defines the checker for each core and proves that a
passing check rules the core out. The cores, with τ the target residue mod P:

* **ab**: a, t, c, e ≥ 1, 4at ≤ 3P, 4atce = 4a²t + Pe + P, P ∣ e + τ;
* **B**: a, d, w, g ≥ 1, 4adw = Pg + 1, g ∣ a + w, P ∣ τ + 4a²d;
* **ad**: x, y, a₁, d₁ ≥ 1, a₁(4d₁xy) = x + y + a₁K with K = 17^k (j ≤ k ≤ 2j), P ∣ y + μx.
-/

namespace Xi5

/-! ## Type ab -/

/-- No ab-core solution at (a, t) for the target τ, where τ' is an inverse of τ mod P. (The
earlier checker; since Brief 53 the generated files use `abTwo` below.) The
candidates A = 4atc − P are the A ≡ −4a²tτ' (mod P) with A ≤ (4a²t + P)/(P − τ). -/
def abOne (P a t τ τ' : ℕ) : Bool :=
  allBelow ((4 * a * a * t + P) / (P - τ) / P + 1) fun i =>
    !(Nat.beq ((4 * a * a * t + P) % ((P - τ' * (4 * a * a * t) % P) % P + i * P)) 0 &&
      !Nat.beq ((P - τ' * (4 * a * a * t) % P) % P + i * P) 0 &&
      Nat.beq (((P - τ' * (4 * a * a * t) % P) % P + i * P + P) % (4 * a * t)) 0 &&
      Nat.beq (((4 * a * a * t + P) / ((P - τ' * (4 * a * a * t) % P) % P + i * P) + τ) % P) 0)

theorem abOne_sound {P a t τ τ' c e : ℕ} (hP : 0 < P) (hτ : τ < P) (hinv : τ * τ' % P = 1 % P)
    (hchk : abOne P a t τ τ' = true) (he : 0 < e)
    (heq : 4 * a * t * c * e = 4 * a * a * t + P * e + P) (hd : P ∣ e + τ) : False := by
  unfold abOne at hchk
  have h4 : P < 4 * a * t * c := by
    have : P * e < 4 * a * t * c * e := by rw [heq]; omega
    exact Nat.lt_of_mul_lt_mul_right this
  set N := 4 * a * a * t + P with hN
  set A := 4 * a * t * c - P with hAdef
  have hAe : A * e = N := by
    rw [hAdef, Nat.sub_mul, heq]; omega
  have hA0 : 0 < A := by omega
  have heτ : P ≤ e + τ := Nat.le_of_dvd (by omega) hd
  have hAle : A ≤ N / (P - τ) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc A * (P - τ) ≤ A * e := Nat.mul_le_mul_left _ (by omega)
      _ = N := hAe
  -- A ≡ −4a²tτ' (mod P)
  have hdA : P ∣ 4 * a * a * t + τ * A := by
    have h1 : P ∣ A * (e + τ) := Dvd.dvd.mul_left hd _
    have h2 : A * (e + τ) = (4 * a * a * t + τ * A) + P := by rw [Nat.mul_add, hAe, hN]; ring
    rw [h2] at h1
    exact (Nat.dvd_add_left (dvd_refl P)).mp h1
  have hmod : A % P = (P - τ' * (4 * a * a * t) % P) % P :=
    mod_of_dvd_add hP (dvd_swap_inv hinv hdA)
  have hspec := allBelow_spec hchk (A / P) (by
    have := Nat.div_le_div_right (c := P) hAle; omega)
  have hAeq : (P - τ' * (4 * a * a * t) % P) % P + A / P * P = A := by
    rw [← hmod]; exact Nat.mod_add_div' A P
  simp only [hAeq] at hspec
  have hc3 : N / A = e := by rw [← hAe]; exact Nat.mul_div_cancel_left e hA0
  have k1 : Nat.beq (N % A) 0 = true := by rw [Nat.beq_eq, ← hAe]; simp
  have k2 : (!Nat.beq A 0) = true := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]; omega
  have k3 : Nat.beq ((A + P) % (4 * a * t)) 0 = true := by
    rw [Nat.beq_eq, show A + P = 4 * a * t * c by omega]; simp
  have k4 : Nat.beq ((N / A + τ) % P) 0 = true := by
    rw [Nat.beq_eq, hc3]; exact Nat.mod_eq_zero_of_dvd hd
  rw [k1, k2, k3, k4] at hspec
  exact absurd hspec (by decide)

/-- The range of t searched at a: t ≤ 3P/(4a), and 4at(P − τ − a) ≤ P(P − τ + 1) when a < P − τ
(from c ≥ 1 and e ≥ P − τ; see `ab_tight`). -/
def limAB (P τ a : ℕ) : ℕ :=
  min (3 * P / (4 * a)) (if a < P - τ then P * (P - τ + 1) / (4 * a * (P - τ - a)) else 3 * P) + 1

/-! ### The faster ab check (Brief 53)

`abTwo` enumerates c directly: A = 4atc − P must be positive, so c ≥ P/(4at) + 1, and
A ≤ (4a²t + P)/(P − τ). Usually one or two values of c remain, where `abOne` walked the
residue class of A mod P (dozens of values). `abTwoF` is the same function in the kernel's
primitive `Nat` operations (`abTwoF_eq`), and `limABF` is `limAB` written the same way. -/

/-- The ab check at c = c₀ + j, with N = 4a²t + P and q = 4at: A = qc − P does not divide N, or
N/A + τ ≢ 0 (mod P). -/
def abTwoStep (P τ N q c₀ j : ℕ) : Bool :=
  cond (Nat.beq (N % (q * (c₀ + j) - P)) 0)
    (!Nat.beq ((N / (q * (c₀ + j) - P) + τ) % P) 0) true

/-- No ab-core solution at (a, t) for the target τ: every c with
P < 4atc ≤ (4a²t + P)/(P − τ) + P is ruled out by `abTwoStep`. -/
def abTwo (P a t τ : ℕ) : Bool :=
  allBelow (((4 * a * a * t + P) / (P - τ) + P) / (4 * a * t) + 1 - (P / (4 * a * t) + 1))
    (abTwoStep P τ (4 * a * a * t + P) (4 * a * t) (P / (4 * a * t) + 1))

/-- `abTwoStep` in primitive operations. -/
def abTwoStepF (P τ N q c₀ j : ℕ) : Bool :=
  cond (Nat.beq (Nat.mod N (Nat.sub (Nat.mul q (Nat.add c₀ j)) P)) 0)
    (!Nat.beq (Nat.mod (Nat.add (Nat.div N (Nat.sub (Nat.mul q (Nat.add c₀ j)) P)) τ) P) 0) true

/-- `abTwo` in primitive operations. -/
def abTwoF (P a t τ : ℕ) : Bool :=
  allBelow (Nat.sub (Nat.add (Nat.div (Nat.add (Nat.div (Nat.add (Nat.mul (Nat.mul (Nat.mul 4 a) a) t) P)
      (Nat.sub P τ)) P) (Nat.mul (Nat.mul 4 a) t)) 1) (Nat.add (Nat.div P (Nat.mul (Nat.mul 4 a) t)) 1))
    (abTwoStepF P τ (Nat.add (Nat.mul (Nat.mul (Nat.mul 4 a) a) t) P) (Nat.mul (Nat.mul 4 a) t)
      (Nat.add (Nat.div P (Nat.mul (Nat.mul 4 a) t)) 1))

theorem abTwoF_eq (P a t τ : ℕ) : abTwoF P a t τ = abTwo P a t τ := rfl

theorem abTwo_sound {P a t τ c e : ℕ} (hP : 0 < P) (hτ : τ < P)
    (hchk : abTwo P a t τ = true) (he : 0 < e)
    (heq : 4 * a * t * c * e = 4 * a * a * t + P * e + P) (hd : P ∣ e + τ) : False := by
  unfold abTwo abTwoStep at hchk
  have h4 : P < 4 * a * t * c := by
    have : P * e < 4 * a * t * c * e := by rw [heq]; omega
    exact Nat.lt_of_mul_lt_mul_right this
  set N := 4 * a * a * t + P with hN
  set q := 4 * a * t with hq
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, Nat.zero_mul] at h4; omega
    · exact h
  set A := q * c - P with hAdef
  have hAe : A * e = N := by
    rw [hAdef, Nat.sub_mul, heq]; omega
  have hA0 : 0 < A := by omega
  have heτ : P ≤ e + τ := Nat.le_of_dvd (by omega) hd
  have hAle : A ≤ N / (P - τ) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc A * (P - τ) ≤ A * e := Nat.mul_le_mul_left _ (by omega)
      _ = N := hAe
  -- c₀ ≤ c ≤ (N/(P − τ) + P)/q
  have hc0 : P / q + 1 ≤ c := by
    have : P / q < c := (Nat.div_lt_iff_lt_mul hq0).mpr (by rw [Nat.mul_comm]; exact h4)
    omega
  have hc1 : c ≤ (N / (P - τ) + P) / q :=
    (Nat.le_div_iff_mul_le hq0).mpr (by rw [Nat.mul_comm]; omega)
  have hs := allBelow_spec hchk (c - (P / q + 1)) (by omega)
  rw [show P / q + 1 + (c - (P / q + 1)) = c by omega, ← hAdef] at hs
  have k1 : Nat.beq (N % A) 0 = true := by
    rw [Nat.beq_eq, ← hAe]; simp
  have hNA : N / A = e := by rw [← hAe, Nat.mul_div_cancel_left _ hA0]
  have k2 : Nat.beq ((N / A + τ) % P) 0 = true := by
    rw [Nat.beq_eq, hNA]; exact Nat.mod_eq_zero_of_dvd hd
  rw [k1, k2] at hs
  exact absurd hs (by decide)

/-- `limAB` in primitive operations. -/
def limABF (P τ a : ℕ) : ℕ :=
  Nat.add (cond (Nat.blt a (Nat.sub P τ))
    (cond (Nat.ble (Nat.div (Nat.mul 3 P) (Nat.mul 4 a))
        (Nat.div (Nat.mul P (Nat.add (Nat.sub P τ) 1)) (Nat.mul (Nat.mul 4 a) (Nat.sub (Nat.sub P τ) a))))
      (Nat.div (Nat.mul 3 P) (Nat.mul 4 a))
      (Nat.div (Nat.mul P (Nat.add (Nat.sub P τ) 1)) (Nat.mul (Nat.mul 4 a) (Nat.sub (Nat.sub P τ) a))))
    (Nat.div (Nat.mul 3 P) (Nat.mul 4 a))) 1

theorem limABF_eq (P τ a : ℕ) : limABF P τ a = limAB P τ a := by
  have hb : ∀ x y : ℕ, Nat.blt x y = decide (x < y) := fun x y =>
    Bool.eq_iff_iff.mpr (by rw [Nat.blt_eq, decide_eq_true_iff])
  have hl : ∀ x y : ℕ, Nat.ble x y = decide (x ≤ y) := fun x y =>
    Bool.eq_iff_iff.mpr (by rw [Nat.ble_eq, decide_eq_true_iff])
  show (cond (Nat.blt a (P - τ)) (cond (Nat.ble (3 * P / (4 * a)) (P * (P - τ + 1) / (4 * a * (P - τ - a))))
      (3 * P / (4 * a)) (P * (P - τ + 1) / (4 * a * (P - τ - a)))) (3 * P / (4 * a))) + 1 = limAB P τ a
  unfold limAB
  rw [hb, hl]
  by_cases h : a < P - τ
  · simp only [h, decide_true, Bool.cond_true, ite_true]
    by_cases h' : 3 * P / (4 * a) ≤ P * (P - τ + 1) / (4 * a * (P - τ - a))
    · simp [h']
    · simp [h']; omega
  · simp only [h, decide_false, Bool.cond_false, ite_false]
    have : 3 * P / (4 * a) ≤ 3 * P := Nat.div_le_self _ _
    simp [this]

/-- The ab check passes for the target (τ, τ') on the whole searched range. -/
def ABOK (P τ _τ' : ℕ) : Prop :=
  ∀ a t, 1 ≤ a → 1 ≤ t → t < limAB P τ a → abTwo P a t τ = true

theorem ABOK.of_box {P τ τ' A : ℕ} (hA : 3 * P < 4 * A)
    (hb : Box (fun a t => t < limAB P τ a → abTwo P a t τ = true) 1 A 1 (3 * P + 1)) :
    ABOK P τ τ' := by
  intro a t ha ht hl
  have h3 : t ≤ 3 * P / (4 * a) := by
    have := Nat.min_le_left (3 * P / (4 * a))
      (if a < P - τ then P * (P - τ + 1) / (4 * a * (P - τ - a)) else 3 * P)
    unfold limAB at hl; omega
  have h4 : 4 * a * t ≤ 3 * P := by
    have := (Nat.le_div_iff_mul_le (by omega)).mp h3; linarith
  have haA : a < A := by
    by_contra hc
    have : 4 * A * 1 ≤ 4 * a * t := Nat.mul_le_mul (by omega) ht
    omega
  have : t ≤ 3 * P := le_trans h3 (Nat.div_le_self _ _)
  exact hb a t ha haA ht (by omega) hl

/-- The extra bound of `limAB`: from c ≥ 1 and e ≥ P − τ. -/
theorem ab_tight {P a t c e τ : ℕ} (hc : 1 ≤ c) (heτ : P ≤ e + τ)
    (heq : 4 * a * t * c * e = 4 * a * a * t + P * e + P) (ha : a < P - τ) :
    4 * a * t * (P - τ - a) ≤ P * (P - τ + 1) := by
  -- A = 4atc − P satisfies A·e = 4a²t + P, A + P ≥ 4at and A(P − τ) ≤ A·e
  zify [show τ ≤ P by omega, show a ≤ P - τ by omega, show τ + a ≤ P by omega] at *
  have he : (P : ℤ) - τ ≤ e := by linarith
  have hA : ((4 * a * t * c : ℤ) - P) * e = 4 * a * a * t + P := by linarith
  have h4 : (4 * a * t : ℤ) ≤ 4 * a * t * c := by
    have : (0 : ℤ) ≤ 4 * a * t := by positivity
    nlinarith
  by_cases hpos : (P : ℤ) ≤ 4 * a * t
  · have hA0 : (0 : ℤ) ≤ 4 * a * t * c - P := by linarith
    have : ((4 * a * t : ℤ) - P) * (P - τ) ≤ ((4 * a * t * c : ℤ) - P) * e := by
      apply mul_le_mul (by linarith) he (by linarith) hA0
    nlinarith
  · replace hpos := Int.lt_of_not_ge hpos
    have : (0 : ℤ) ≤ P - τ - a := by linarith
    have h0 : (0:ℤ) ≤ a := by positivity
    nlinarith

/-- The ab core: no a, t, c, e ≥ 1 with 4at ≤ 3P, 4atce = 4a²t + Pe + P and P ∣ e + τ, once
`ABOK P τ τ'` holds. -/
theorem ab_core {P τ τ' : ℕ} (hP : 0 < P) (hok : ABOK P τ τ') (hτ : τ < P)
    (_hinv : τ * τ' % P = 1 % P)
    {a t c e : ℕ} (ha : 1 ≤ a) (ht : 1 ≤ t) (he : 0 < e) (hat : 4 * a * t ≤ 3 * P)
    (heq : 4 * a * t * c * e = 4 * a * a * t + P * e + P) (hd : P ∣ e + τ) : False := by
  have hc : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h] at heq; simp at heq; omega
    · exact h
  have heτ : P ≤ e + τ := Nat.le_of_dvd (by omega) hd
  have hl : t < limAB P τ a := by
    unfold limAB
    have h3 : t ≤ 3 * P / (4 * a) := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    split_ifs with h
    · have h5 := ab_tight hc heτ heq h
      have h6 : t ≤ P * (P - τ + 1) / (4 * a * (P - τ - a)) :=
        (Nat.le_div_iff_mul_le (by
          have : 0 < P - τ - a := by omega
          positivity)).mpr (by linarith)
      omega
    · have : t ≤ 3 * P := le_trans h3 (Nat.div_le_self _ _)
      omega
  exact abTwo_sound hP hτ (hok a t ha ht hl) he heq hd

/-! ## Type B -/

/-- No k with (4mdk − P) ∣ 4m²d + 1 (and 4mdk > P), among k ≤ 2P/(4md − 1). The bound comes
from m = min(a, w) (`deepB_sound`). -/
def deepB (P m d : ℕ) : Bool :=
  allBelow (2 * P / (4 * m * d - 1) + 1) fun k =>
    !(Nat.blt P (4 * m * d * k) && Nat.beq ((4 * m * m * d + 1) % (4 * m * d * k - P)) 0)

theorem deepB_sound {P m d g k : ℕ} (hchk : deepB P m d = true) (_hg : 0 < g)
    (hk : g * (4 * m * d * k) = P * g + 4 * m * m * d + 1)
    (hk2 : k * (4 * m * d - 1) ≤ 2 * P) : False := by
  dsimp only [deepB] at hchk
  have hlt : P < 4 * m * d * k := by
    have : g * P < g * (4 * m * d * k) := by rw [hk, Nat.mul_comm g P]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  set D := 4 * m * d * k - P
  have hgD : g * D = 4 * m * m * d + 1 := by
    simp only [D]; rw [Nat.mul_sub, hk, Nat.mul_comm g P]; omega
  have hmd : 0 < 4 * m * d := by
    rcases Nat.eq_zero_or_pos (4 * m * d) with h | h
    · rw [h] at hlt; omega
    · exact h
  have hmd1 : 0 < 4 * m * d - 1 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hmd
    rcases Nat.eq_zero_or_pos d with h' | h'
    · subst h'; simp at hmd
    have : 4 ≤ 4 * m * d := by nlinarith
    omega
  have hkb : k ≤ 2 * P / (4 * m * d - 1) := (Nat.le_div_iff_mul_le hmd1).mpr hk2
  have hspec := allBelow_spec hchk k (by omega)
  have k1 : Nat.blt P (4 * m * d * k) = true := by rw [Nat.blt_eq]; exact hlt
  have k2 : Nat.beq ((4 * m * m * d + 1) % (4 * m * d * k - P)) 0 = true := by
    rw [Nat.beq_eq]; show (4 * m * m * d + 1) % D = 0; rw [← hgD]; simp
  rw [k1, k2] at hspec
  exact absurd hspec (by decide)

/-- From g·k = m + w, 4mdw = Pg + 1 and m ≤ w: k(4md − 1) ≤ 2P. -/
theorem k_bound {P m d w g k : ℕ} (hw : 1 ≤ w) (hmw : m ≤ w) (hk : m + w = g * k)
    (heq : 4 * m * d * w = P * g + 1) : k * (4 * m * d - 1) ≤ 2 * P := by
  -- (4mdw − 1)k = Pgk = P(m + w) ≤ 2Pw, and k(4md − 1)w ≤ (4mdw − 1)k
  have h1 : (4 * m * d * w - 1) * k = P * (m + w) := by
    rw [heq, Nat.add_sub_cancel, hk]; ring
  have h2 : k * (4 * m * d - 1) * w ≤ (4 * m * d * w - 1) * k := by
    rcases Nat.eq_zero_or_pos (4 * m * d) with h0 | h0
    · rw [h0]; simp
    · zify [show 1 ≤ 4 * m * d by omega, show 1 ≤ 4 * m * d * w by nlinarith]
      have : (0 : ℤ) ≤ k := by positivity
      nlinarith
  have h3 : k * (4 * m * d - 1) * w ≤ 2 * P * w := by
    calc k * (4 * m * d - 1) * w ≤ (4 * m * d * w - 1) * k := h2
      _ = P * (m + w) := h1
      _ ≤ 2 * P * w := by nlinarith
  exact Nat.le_of_mul_le_mul_right h3 hw

/-- The B check at the pair (m, d), m = min(a, w): the residue v = 4m²d mod P passes `ok`
(the generated `ok` rejects the residues −τ and −τ⁻¹ of the targets), or no k exists. -/
def bOne (P : ℕ) (ok : ℕ → Bool) (m d : ℕ) : Bool := ok (4 * m * m * d % P) || deepB P m d

/-- The B check passes at every (m, d) with 4md ≤ 2P + 1. -/
def BOK (P : ℕ) (ok : ℕ → Bool) : Prop :=
  ∀ m d, 1 ≤ m → 1 ≤ d → 4 * m * d ≤ 2 * P + 1 → bOne P ok m d = true

theorem BOK.of_box {P M : ℕ} {ok : ℕ → Bool} (hM : 2 * P + 1 < 4 * M)
    (hb : Box (fun m d => d < (2 * P + 1) / (4 * m) + 1 → bOne P ok m d = true) 1 M 1 (2 * P + 2)) :
    BOK P ok := by
  intro m d hm hd hmd
  have hmM : m < M := by
    by_contra hc
    have : 4 * M * 1 ≤ 4 * m * d := Nat.mul_le_mul (by omega) hd
    omega
  refine hb m d hm hmM hd
    (Nat.lt_succ_of_le (le_trans (Nat.le_mul_of_pos_left d (by omega : 0 < 4 * m)) hmd)) ?_
  have : d ≤ (2 * P + 1) / (4 * m) := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  omega

/-! ### The faster B check (Brief 70)

`bOne P ok m d` can fail `ok` only when 4m²d mod P is one of the residues `R` that `ok`
rejects. If c = 4m² mod P is a unit with inverse u, those d are d ≡ r·u (mod P), r ∈ R; for
d < P that is d = r·u mod P. So one inverse per m replaces the loop over d: `bRow` checks that
each such d is out of range or passes `deepB`. If q ∣ c (q = 17, q ∣ P) no residue in `R` is
reached at all. The inverse u is computed by Hensel lifting from mod q (`invH`) and never
trusted: `bRow` checks c·u ≡ 1 (mod P). `bRowF` is the copy in the kernel's primitive
operations (`bRowF_eq`); the generated files run `row`, its unrolled form at one level, through
`bRows_sound` (equal to `bRowF` by `rfl`, `row_eq` in `L<j>Ok`). Rows with only one or two d
(large m) still use the old per-(m, d) loop. -/

/-- The residue test that rejects exactly the residues in `R` (`ok_mem` in the generated
`L<j>Ok` files shows that the generated `ok` rejects nothing else). -/
def okOf (R : List ℕ) (v : ℕ) : Bool := R.all fun r => !Nat.beq v r

theorem mem_of_okOf {R : List ℕ} {v : ℕ} (h : okOf R v = false) : v ∈ R := by
  simpa [okOf] using h

/-- One Newton step for the inverse of c mod P. -/
def newt (P c u : ℕ) : ℕ := u * (P + 2 - c * u % P) % P

/-- A candidate inverse of c mod P = q^j (j ≤ 8, q prime): Fermat mod q, then three Newton steps.
Nothing depends on it being right; `bRow` checks it. -/
def invH (P q c : ℕ) : ℕ := newt P c (newt P c (newt P c ((c % q) ^ (q - 2) % q)))

/-- The B checks at one m, for all d < L at once. -/
def bRow (P q : ℕ) (R : List ℕ) (L m : ℕ) : Bool :=
  (4 * m * m % P % q == 0) ||
    (L ≤ P && 4 * m * m % P * invH P q (4 * m * m % P) % P == 1 &&
      R.all fun r => L ≤ r * invH P q (4 * m * m % P) % P || deepB P m (r * invH P q (4 * m * m % P) % P))

/-- `List.all` written with the recursor (for the kernel). -/
def allL (p : ℕ → Bool) (l : List ℕ) : Bool := @List.rec ℕ (fun _ => Bool) true (fun h _ r => p h && r) l

theorem allL_eq (p : ℕ → Bool) (l : List ℕ) : allL p l = l.all p := by
  induction l with
  | nil => rfl
  | cons h t ih => simp only [List.all_cons, ← ih]; rfl

def newtF (P c u : ℕ) : ℕ := Nat.mod (Nat.mul u (Nat.sub (Nat.add P 2) (Nat.mod (Nat.mul c u) P))) P

def invHF (P q c : ℕ) : ℕ :=
  newtF P c (newtF P c (newtF P c (Nat.mod (Nat.pow (Nat.mod c q) (Nat.sub q 2)) q)))

def bRowF2 (P q : ℕ) (R : List ℕ) (L m c : ℕ) : Bool :=
  (fun u => Nat.beq (Nat.mod c q) 0 ||
    (Nat.ble L P && Nat.beq (Nat.mod (Nat.mul c u) P) 1 &&
      allL (fun r => Nat.ble L (Nat.mod (Nat.mul r u) P) || deepB P m (Nat.mod (Nat.mul r u) P)) R))
  (invHF P q c)

def bRowF (P q : ℕ) (R : List ℕ) (L m : ℕ) : Bool :=
  bRowF2 P q R L m (Nat.mod (Nat.mul (Nat.mul 4 m) m) P)

theorem bRowF_eq (P q : ℕ) (R : List ℕ) (L m : ℕ) : bRowF P q R L m = bRow P q R L m := by
  simp only [bRowF, bRowF2, allL_eq]
  rfl

theorem bRow_sound {P q : ℕ} {R : List ℕ} {ok : ℕ → Bool} {L m d : ℕ}
    (hqP : q ∣ P) (hR : ∀ r ∈ R, ¬ q ∣ r) (hok : ∀ v, ok v = false → v ∈ R)
    (hrow : bRow P q R L m = true) (hd : d < L) : bOne P ok m d = true := by
  unfold bOne
  cases hv : ok (4 * m * m * d % P) with
  | true => rfl
  | false =>
    have hvR := hok _ hv
    simp only [Bool.false_or]
    unfold bRow at hrow
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hrow
    rcases hrow with h17 | ⟨⟨hLP, hinv⟩, hall⟩
    · exfalso
      apply hR _ hvR
      have h1 : q ∣ 4 * m * m % P := Nat.dvd_of_mod_eq_zero h17
      have h2 : q ∣ 4 * m * m := (Nat.dvd_mod_iff hqP).mp h1
      have h3 : q ∣ 4 * m * m * d := Dvd.dvd.mul_right h2 d
      exact (Nat.dvd_mod_iff hqP).mpr h3
    · set u := invH P q (4 * m * m % P)
      have key : 4 * m * m * d % P * u % P = d := by
        have hdP : d < P := lt_of_lt_of_le hd hLP
        have e3 : 4 * m * m * u % P = 1 := by rw [← Nat.mod_mul_mod]; exact hinv
        calc 4 * m * m * d % P * u % P = 4 * m * m * u * d % P := by
                rw [Nat.mod_mul_mod]; ring_nf
          _ = 4 * m * m * u % P * d % P := (Nat.mod_mul_mod _ _ _).symm
          _ = d := by rw [e3, Nat.one_mul, Nat.mod_eq_of_lt hdP]
      have := hall _ hvR
      rw [key] at this
      rcases this with h | h
      · omega
      · exact h

/-- A box of B checks from `bRowF` rows (all d at once for each m). -/
theorem bRows_sound {P q : ℕ} {R : List ℕ} {ok : ℕ → Bool} {lim : ℕ → ℕ} {a0 a1 t0 t1 : ℕ}
    (hqP : q ∣ P) (hR : ∀ r ∈ R, ¬ q ∣ r) (hok : ∀ v, ok v = false → v ∈ R)
    (h : allBelow (a1 - a0) (fun i => bRowF P q R (lim (a0 + i)) (a0 + i)) = true) :
    Box (fun m d => d < lim m → bOne P ok m d = true) a0 a1 t0 t1 := by
  intro m d ha0 ha1 _ _ hl
  have := allBelow_spec h (m - a0) (by omega)
  rw [Nat.add_sub_cancel' ha0, bRowF_eq] at this
  exact bRow_sound hqP hR hok this hl

/-- The B core: no a, d, w, g ≥ 1 with 4adw = Pg + 1, g ∣ a + w and P ∣ τ + 4a²d, once the B
checks pass and `ok` rejects −τ and −τ' (τ' an inverse of τ mod P). -/
theorem b_core {P : ℕ} {ok : ℕ → Bool} (hP : 0 < P) (hok : BOK P ok) {τ τ' : ℕ}
    (hinv : τ * τ' % P = 1 % P) (h1 : ok ((P - τ % P) % P) = false)
    (h2 : ok ((P - τ' % P) % P) = false)
    {a d w g : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) (hw : 1 ≤ w) (hg : 1 ≤ g)
    (heq : 4 * a * d * w = P * g + 1) (hgd : g ∣ a + w) (hτ : P ∣ τ + 4 * a * a * d) : False := by
  obtain ⟨k, hk⟩ := hgd
  have hgle : g ≤ a + w := Nat.le_of_dvd (by omega) ⟨k, hk⟩
  rcases Nat.le_total a w with haw | hwa
  · -- m = a
    have hb : 4 * a * d ≤ 2 * P + 1 := by
      have : 4 * a * d * w ≤ (2 * P + 1) * w := by
        rw [heq]; nlinarith
      exact Nat.le_of_mul_le_mul_right this (by omega)
    have hchk := hok a d ha hd hb
    simp only [bOne, Bool.or_eq_true] at hchk
    rcases hchk with h | h
    · rw [mod_of_dvd_add hP (by rwa [Nat.add_comm] at hτ), h1] at h; exact absurd h (by simp)
    · refine deepB_sound h (g := g) (k := k) (by omega) ?_ (k_bound hw haw hk heq)
      have : g * (4 * a * d * k) = 4 * a * d * (a + w) := by rw [hk]; ring
      rw [this, Nat.mul_add, heq]; ring
  · -- m = w
    have hb : 4 * w * d ≤ 2 * P + 1 := by
      have : 4 * w * d * a ≤ (2 * P + 1) * a := by
        rw [show 4 * w * d * a = 4 * a * d * w by ring, heq]; nlinarith
      exact Nat.le_of_mul_le_mul_right this (by omega)
    have hτw : P ∣ 1 + τ * (4 * w * w * d) := by
      have h1 : P ∣ 4 * d * w * w * (τ + 4 * a * a * d) := Dvd.dvd.mul_left hτ _
      have h2 : 4 * d * w * w * (τ + 4 * a * a * d) =
          (1 + τ * (4 * w * w * d)) + P * (g * (P * g + 2)) := by
        have : 4 * d * w * w * (τ + 4 * a * a * d) =
            4 * τ * d * w * w + (4 * a * d * w) * (4 * a * d * w) := by ring
        rw [this, heq]; ring
      rw [h2] at h1
      exact (Nat.dvd_add_left (Dvd.dvd.mul_right (dvd_refl P) _)).mp h1
    have hw' : P ∣ 4 * w * w * d + τ' * 1 := dvd_swap_inv hinv hτw
    have hchk := hok w d hw hd hb
    simp only [bOne, Bool.or_eq_true] at hchk
    rcases hchk with h | h
    · rw [Nat.mul_one] at hw'
      rw [mod_of_dvd_add hP hw', h2] at h; exact absurd h (by simp)
    · refine deepB_sound h (g := g) (k := k) (by omega) ?_
        (k_bound ha hwa (by rw [Nat.add_comm]; exact hk) (by rw [← heq]; ring))
      have : g * (4 * w * d * k) = 4 * a * d * w + 4 * w * w * d := by
        rw [show g * (4 * w * d * k) = 4 * w * d * (g * k) by ring, ← hk]; ring
      rw [this, heq]; ring

/-! ## Type ad -/

/-- The ad check at (x, y) for K = 17^k: with M = 4xy, the least positive δ ≡ −K (mod M) does
not divide x + y. Pairs with y < x pass trivially. -/
def adOne (K x y : ℕ) : Bool :=
  Nat.blt y x || (Nat.beq ((4 * x * y - K % (4 * x * y)) % (4 * x * y)) 0 ||
    !Nat.beq ((x + y) % ((4 * x * y - K % (4 * x * y)) % (4 * x * y))) 0)

theorem adOne_sound {K x y a₁ d₁ : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) (ha : 1 ≤ a₁)
    (heq : a₁ * (4 * d₁ * x * y) = x + y + a₁ * K) (hchk : adOne K x y = true) : False := by
  have hK : K ≤ 4 * d₁ * x * y := by
    by_contra hc
    have : a₁ * (4 * d₁ * x * y) < a₁ * K := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  set δ := 4 * d₁ * x * y - K with hδ
  have hδe : a₁ * δ = x + y := by rw [hδ, Nat.mul_sub, heq]; omega
  have hδ0 : 0 < δ := by
    rcases Nat.eq_zero_or_pos δ with h | h
    · rw [h] at hδe; omega
    · exact h
  have hδle : δ ≤ x + y := by rw [← hδe]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hM : x + y < 4 * x * y := by nlinarith
  have hmod : δ % (4 * x * y) = (4 * x * y - K % (4 * x * y)) % (4 * x * y) :=
    mod_of_dvd_add (by omega) ⟨d₁, by rw [hδ]; rw [Nat.sub_add_cancel hK]; ring⟩
  rw [Nat.mod_eq_of_lt (by omega)] at hmod
  have hdiv : (x + y) % δ = 0 := by rw [← hδe]; simp
  unfold adOne at hchk
  rw [← hmod] at hchk
  have k1 : Nat.blt y x = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; omega
  have k2 : Nat.beq δ 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; omega
  have k3 : Nat.beq ((x + y) % δ) 0 = true := by rw [Nat.beq_eq]; exact hdiv
  rw [k1, k2, k3] at hchk
  exact absurd hchk (by decide)

/-- `adOne` in the kernel's primitive operations (Brief 53), at y = y₀(x) + iP with
y₀(x) = (P − μx mod P) mod P, as in the generated ad chunks. -/
def adOneF (K x y : ℕ) : Bool :=
  cond (Nat.blt y x) true
    (cond (Nat.beq (Nat.mod (Nat.sub (Nat.mul (Nat.mul 4 x) y) (Nat.mod K (Nat.mul (Nat.mul 4 x) y)))
        (Nat.mul (Nat.mul 4 x) y)) 0) true
      (!Nat.beq (Nat.mod (Nat.add x y) (Nat.mod (Nat.sub (Nat.mul (Nat.mul 4 x) y)
        (Nat.mod K (Nat.mul (Nat.mul 4 x) y))) (Nat.mul (Nat.mul 4 x) y))) 0))

theorem adOneF_eq (K x y : ℕ) : adOneF K x y = adOne K x y := by
  unfold adOneF adOne
  cases Nat.blt y x <;> cases Nat.beq ((4 * x * y - K % (4 * x * y)) % (4 * x * y)) 0 <;> rfl

/-- The generated ad chunks' check at (x, i), in primitive operations. -/
def adQF (P K μ x i : ℕ) : Bool :=
  adOneF K x (Nat.add (Nat.mod (Nat.sub P (Nat.mod (Nat.mul μ x) P)) P) (Nat.mul i P))

theorem adQF_eq (P K μ x i : ℕ) :
    adQF P K μ x i = adOne K x ((P - μ * x % P) % P + i * P) := adOneF_eq _ _ _

/-- The generated ad chunks' bound on i, in primitive operations. -/
def adLimF (P K x : ℕ) : ℕ := Nat.add (Nat.div (Nat.div (Nat.add x K) (Nat.sub (Nat.mul 4 x) 1)) P) 1

theorem adLimF_eq (P K x : ℕ) : adLimF P K x = (x + K) / (4 * x - 1) / P + 1 := rfl

/-! ### The faster ad check (Brief 80)

`adOne K x y` fails (with 1 ≤ x ≤ y) only if δ = (−K mod 4xy) divides x + y; then d = K/(4xy) + 1
has 4dxy = K + δ ∈ (K, K + x + y] (`adOne_false_window`). So y lies in the window
K/(4dx) < y ≤ (x + K)/(4dx − 1). For d ≤ D these windows are short; for d > D, y ≤ (x + K)/(4(D+1)x − 1).
`adRow` checks the lattice points y = y₀ + iP (as before) only for i in those ranges: all i up to the
d = D + 1 bound, and for each d ≤ D the i between the window's ends divided by P. `adRow_sound` shows
this covers every i of the old box. `adRowF` is the copy in primitive operations (`adRowF_eq`). -/

theorem adOne_false_window {K x y : ℕ} (hx : 1 ≤ x) (h : adOne K x y = false) :
    x ≤ y ∧ ∃ d, 1 ≤ d ∧ K < 4 * d * x * y ∧ 4 * d * x * y ≤ x + y + K := by
  unfold adOne at h
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hxy : x ≤ y := by
    by_contra hc; rw [Nat.blt_eq.mpr (by omega)] at h1; exact absurd h1 (by decide)
  refine ⟨hxy, ?_⟩
  have hM : 0 < 4 * x * y := Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)
  set M := 4 * x * y with hMdef
  have hδ0 : (M - K % M) % M ≠ 0 := by
    intro hc; rw [hc] at h2; exact absurd h2 (by decide)
  have hdiv : (x + y) % ((M - K % M) % M) = 0 := Nat.eq_of_beq_eq_true h3
  have hKM : K % M < M := Nat.mod_lt _ hM
  have hr0 : K % M ≠ 0 := by
    intro hc; rw [hc, Nat.sub_zero, Nat.mod_self] at hδ0; exact hδ0 rfl
  have hδ : (M - K % M) % M = M - K % M := Nat.mod_eq_of_lt (by omega)
  rw [hδ] at hdiv
  have hle : M - K % M ≤ x + y := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hdiv)
  refine ⟨K / M + 1, Nat.le_add_left 1 _, ?_, ?_⟩
  · have := Nat.div_add_mod K M
    have e : 4 * (K / M + 1) * x * y = M * (K / M) + M := by rw [hMdef]; ring
    omega
  · have := Nat.div_add_mod K M
    have e : 4 * (K / M + 1) * x * y = M * (K / M) + M := by rw [hMdef]; ring
    omega

/-- The ad checks at one x, for the i of the old box: all i ≤ (x + K)/(4(D+1)x − 1)/P, and for each
d = e + 1 ≤ D the i from (K/(4dx) + 1)/P to (x + K)/(4dx − 1)/P. -/
def adRow (P K μ D x : ℕ) : Bool :=
  allBelow ((x + K) / (4 * (D + 1) * x - 1) / P + 1)
      (fun i => adOne K x ((P - μ * x % P) % P + i * P)) &&
    allBelow D fun e =>
      allBelow ((x + K) / (4 * (e + 1) * x - 1) / P + 1 - (K / (4 * (e + 1) * x) + 1) / P)
        fun s => adOne K x ((P - μ * x % P) % P + ((K / (4 * (e + 1) * x) + 1) / P + s) * P)

theorem adRow_sound {P K μ D x i : ℕ} (hP : 0 < P) (hx : 1 ≤ x) (hrow : adRow P K μ D x = true) :
    adOne K x ((P - μ * x % P) % P + i * P) = true := by
  cases hv : adOne K x ((P - μ * x % P) % P + i * P) with
  | true => rfl
  | false =>
    exfalso
    set y := (P - μ * x % P) % P + i * P with hy
    obtain ⟨hxy, d, hd1, hlo, hhi⟩ := adOne_false_window hx hv
    have hy0 : (P - μ * x % P) % P < P := Nat.mod_lt _ hP
    have hyi : y / P = i := by
      rw [hy, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hy0, Nat.zero_add]
    -- y ≤ (x + K) / (4cx − 1) whenever c ≤ d
    have hup : ∀ c, 1 ≤ c → c ≤ d → i ≤ (x + K) / (4 * c * x - 1) / P := by
      intro c hc hcd
      have h1 : 4 * c * x * y ≤ x + y + K :=
        le_trans (Nat.mul_le_mul_right y (Nat.mul_le_mul_right x (Nat.mul_le_mul_left 4 hcd))) hhi
      have h2 : y * (4 * c * x - 1) ≤ x + K := by
        rw [Nat.mul_sub, Nat.mul_one]
        have : y * (4 * c * x) = 4 * c * x * y := by ring
        omega
      have h3 : y ≤ (x + K) / (4 * c * x - 1) :=
        (Nat.le_div_iff_mul_le (by have : 4 ≤ 4 * c * x := by nlinarith
                                   omega)).mpr h2
      rw [← hyi]; exact Nat.div_le_div_right h3
    unfold adRow at hrow
    rw [Bool.and_eq_true] at hrow
    obtain ⟨hA, hB⟩ := hrow
    rcases Nat.lt_or_ge D d with hDd | hDd
    · have := allBelow_spec hA i (Nat.lt_succ_of_le (hup (D + 1) (by omega) hDd))
      rw [← hy, hv] at this; exact absurd this (by decide)
    · have hrowd := allBelow_spec hB (d - 1) (by omega)
      rw [show d - 1 + 1 = d by omega] at hrowd
      have hlo' : (K / (4 * d * x) + 1) / P ≤ i := by
        have : K / (4 * d * x) < y := by
          rw [Nat.div_lt_iff_lt_mul (by positivity)]
          have : y * (4 * d * x) = 4 * d * x * y := by ring
          omega
        rw [← hyi]; exact Nat.div_le_div_right this
      have hhi' := hup d hd1 le_rfl
      have := allBelow_spec hrowd (i - (K / (4 * d * x) + 1) / P) (by omega)
      rw [Nat.add_sub_cancel' hlo', ← hy, hv] at this
      exact absurd this (by decide)

/-- `adRow` in the kernel's primitive operations. -/
def adRowF (P K μ D x : ℕ) : Bool :=
  allBelow (Nat.add (Nat.div (Nat.div (Nat.add x K) (Nat.sub (Nat.mul (Nat.mul 4 (Nat.add D 1)) x) 1)) P) 1)
      (fun i => adQF P K μ x i) &&
    allBelow D fun e =>
      (fun l => allBelow (Nat.sub (Nat.add (Nat.div (Nat.div (Nat.add x K)
          (Nat.sub (Nat.mul (Nat.mul 4 (Nat.add e 1)) x) 1)) P) 1) l) fun s => adQF P K μ x (Nat.add l s))
        (Nat.div (Nat.add (Nat.div K (Nat.mul (Nat.mul 4 (Nat.add e 1)) x)) 1) P)

theorem adRowF_eq (P K μ D x : ℕ) : adRowF P K μ D x = adRow P K μ D x := by
  simp only [adRowF, adRow, adQF_eq]
  rfl

/-- A box of ad checks (the old chunk statement) from `adRowF` rows with a fixed D. -/
theorem adRows_sound {P K μ D x0 x1 t0 t1 : ℕ} (hP : 0 < P) (hx0 : 1 ≤ x0)
    (h : allBelow (x1 - x0) (fun i => adRowF P K μ D (x0 + i)) = true) :
    Box (fun x i => i < (x + K) / (4 * x - 1) / P + 1 →
      adOne K x ((P - μ * x % P) % P + i * P) = true) x0 x1 t0 t1 := by
  intro x i hx0' hx1 _ _ _
  have := allBelow_spec h (x - x0) (by omega)
  rw [Nat.add_sub_cancel' hx0', adRowF_eq] at this
  exact adRow_sound hP (le_trans hx0 hx0') this

/-- The ad check passes at every (x, y) with 1 ≤ x ≤ y, P ∣ y + μx and 4xy ≤ x + y + K. -/
def ADOK (P K μ : ℕ) : Prop :=
  ∀ x y, 1 ≤ x → x ≤ y → P ∣ y + μ * x → 4 * x * y ≤ x + y + K → adOne K x y = true

theorem ADOK.of_box {P K μ X : ℕ} (hP : 0 < P) (hX : K + 2 * X < 4 * X * X)
    (hb : Box (fun x i => i < (x + K) / (4 * x - 1) / P + 1 →
      adOne K x ((P - μ * x % P) % P + i * P) = true) 1 X 0 (X + K + 1)) :
    ADOK P K μ := by
  intro x y hx hxy hd hb4
  have hy : y * (4 * x - 1) ≤ x + K := by
    rw [Nat.mul_sub, Nat.mul_one]
    have : y * (4 * x) = 4 * x * y := by ring
    omega
  have hxX : x < X := by
    by_contra hc
    have h1 : x * (4 * x - 1) ≤ x + K := le_trans (Nat.mul_le_mul_right _ hxy) hy
    rw [Nat.mul_sub, Nat.mul_one] at h1
    have h2 : 4 * X * X + 2 * x ≤ 4 * x * x + 2 * X := by nlinarith
    have : x * (4 * x) = 4 * x * x := by ring
    omega
  have hyle : y ≤ (x + K) / (4 * x - 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hy
  have hmod := mod_of_dvd_add hP hd
  have hi : y / P < (x + K) / (4 * x - 1) / P + 1 := by
    have := Nat.div_le_div_right (c := P) hyle; omega
  have hyK : y ≤ x + K := le_trans hyle (Nat.div_le_self _ _)
  have := hb x (y / P) hx hxX (Nat.zero_le _)
    (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)) hi
  rwa [← hmod, Nat.mod_add_div'] at this

/-- The ad core: no x, y, a₁, d₁ with 1 ≤ x ≤ y, a₁ ≥ 1, a₁(4d₁xy) = x + y + a₁K and
P ∣ y + μx, once `ADOK P K μ` holds. -/
theorem ad_core {P K μ : ℕ} (hok : ADOK P K μ) {x y a₁ d₁ : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y)
    (ha : 1 ≤ a₁) (hd : 1 ≤ d₁) (heq : a₁ * (4 * d₁ * x * y) = x + y + a₁ * K)
    (hdiv : P ∣ y + μ * x) : False := by
  have hb : 4 * x * y ≤ x + y + K := by
    have h1 : a₁ * (4 * x * y) ≤ a₁ * (4 * d₁ * x * y) := by
      apply Nat.mul_le_mul_left
      have := Nat.mul_le_mul_left (4 * x * y) hd
      linarith
    have h2 : a₁ * (x + y + K) ≥ x + y + a₁ * K := by nlinarith
    have : a₁ * (4 * x * y) ≤ a₁ * (x + y + K) := by omega
    exact Nat.le_of_mul_le_mul_left this (by omega)
  exact adOne_sound hx hxy ha heq (hok x y hx hxy hdiv hb)

end Xi5
