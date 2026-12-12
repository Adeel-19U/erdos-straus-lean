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

/-- No ab-core solution at (a, t) for the target τ, where τ' is an inverse of τ mod P. The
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

/-- The ab check passes for the target (τ, τ') on the whole searched range. -/
def ABOK (P τ τ' : ℕ) : Prop :=
  ∀ a t, 1 ≤ a → 1 ≤ t → t < limAB P τ a → abOne P a t τ τ' = true

theorem ABOK.of_box {P τ τ' A : ℕ} (hA : 3 * P < 4 * A)
    (hb : Box (fun a t => t < limAB P τ a → abOne P a t τ τ' = true) 1 A 1 (3 * P + 1)) :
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
    (hinv : τ * τ' % P = 1 % P)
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
  exact abOne_sound hP hτ hinv (hok a t ha ht hl) he heq hd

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
