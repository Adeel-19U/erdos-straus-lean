import Xi5.Cores
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Family classes, the points ξ(u), and the reduction to the three cores

**Families.** `Fam` lists the seven families of Elsholtz–Tao, *Counting the number of solutions
to the Erdős–Straus equation on unit fractions* (J. Aust. Math. Soc. 94 (2013)), Prop. 1.9, as
tabled in §1 of `notes/frontier-theory.md`. Each has three positive parameters, a modulus, and a
membership condition `Fam.Mem F n` that depends only on n mod `F.modulus`:

| family | parameters | condition on n | modulus |
|---|---|---|---|
| I1  | a, d, f | 4ad ∣ n + f, f ∣ 4a²d + 1 | 4ad |
| I2  | a, c, f | 4ac ∣ n + f, f ∣ an + c, (f, 4ac) = 1 | 4acf |
| I3  | c, d, f | 4cd ∣ n + f, f ∣ n² + 4c²d, (f, 4cd) = 1 | 4cdf |
| I4  | a, b, e | 4ab ∣ en + 1, e ∣ a + b, (e, 4ab) = 1 | 4ab |
| II1 | a, b, e | 4ab ∣ n + e, e ∣ a + b, (e, 4ab) = 1 | 4ab |
| II2 | a, d, f | 4ad ∣ f + 1, f ∣ n + 4a²d | f |
| II3 | a, d, e | 4ade ∣ n + 4a²d + e, (4ad, e) = 1 | 4ade |

II1 is the main project's Type II congruence test; I4 with e = (a + b)/c is its Type I test on
primitive classes; the other five are `famLinOK` kinds 5–7, 9, 10, and I4 is also kind 8
(`ErdosStraus/Families.lean`; linked in `Optimality/FamLink.lean`).

**The points.** ξ(u) is the profinite point that is u at 17 and 1 at every other prime. It lies
in the class r mod m exactly when r ≡ u modulo the 17-part of m and r ≡ 1 modulo the rest:
`Agrees u m n`. So "ξ(u) is not in the family class F" is the statement
`∀ n, Agrees u F.modulus n → ¬ F.Mem n`.

**The reduction** (`notes/frontier-theory.md` §5.1). With P = 17^j the 17-part of the modulus and
Q the rest, the conditions at the primes of Q become conditions at n = 1 and those at 17 become
conditions at n = u. Each family then gives a solution of one of the cores of `Xi5/Cores.lean`:

* ab: II1 (target u), I4 (target u⁻¹), I2 with 17 ∤ f (target u);
* B: II2, II3 with 17 ∣ e, I2 with 17 ∣ f (target u), I3 with 17 ∣ f (target u²);
* ad: I1, II3 with 17 ∤ e, I3 with 17 ∤ f (target u).

`not_mem_of_good` packages this: if the checks pass at level j for u (`Good j u`), then ξ(u)
lies in no family class whose modulus has v₁₇ = j.
-/

namespace Xi5

/-- The seven families of Elsholtz–Tao, Prop. 1.9. -/
inductive Fam where
  | I1 (a d f : ℕ)
  | I2 (a c f : ℕ)
  | I3 (c d f : ℕ)
  | I4 (a b e : ℕ)
  | II1 (a b e : ℕ)
  | II2 (a d f : ℕ)
  | II3 (a d e : ℕ)

namespace Fam

/-- All three parameters are positive. -/
def Pos : Fam → Prop
  | I1 a b c | I2 a b c | I3 a b c | I4 a b c | II1 a b c | II2 a b c | II3 a b c =>
    0 < a ∧ 0 < b ∧ 0 < c

/-- The modulus of the family class. -/
def modulus : Fam → ℕ
  | I1 a d _ => 4 * a * d
  | I2 a c f => 4 * a * c * f
  | I3 c d f => 4 * c * d * f
  | I4 a b _ => 4 * a * b
  | II1 a b _ => 4 * a * b
  | II2 _ _ f => f
  | II3 a d e => 4 * a * d * e

/-- Membership of n in the family class. -/
def Mem : Fam → ℕ → Prop
  | I1 a d f, n => 4 * a * d ∣ n + f ∧ f ∣ 4 * a ^ 2 * d + 1
  | I2 a c f, n => 4 * a * c ∣ n + f ∧ f ∣ a * n + c ∧ Nat.Coprime f (4 * a * c)
  | I3 c d f, n => 4 * c * d ∣ n + f ∧ f ∣ n ^ 2 + 4 * c ^ 2 * d ∧ Nat.Coprime f (4 * c * d)
  | I4 a b e, n => 4 * a * b ∣ e * n + 1 ∧ e ∣ a + b ∧ Nat.Coprime e (4 * a * b)
  | II1 a b e, n => 4 * a * b ∣ n + e ∧ e ∣ a + b ∧ Nat.Coprime e (4 * a * b)
  | II2 a d f, n => 4 * a * d ∣ f + 1 ∧ f ∣ n + 4 * a ^ 2 * d
  | II3 a d e, n => 4 * a * d * e ∣ n + 4 * a ^ 2 * d + e ∧ Nat.Coprime (4 * a * d) e

theorem modulus_pos {F : Fam} (h : F.Pos) : 0 < F.modulus := by
  cases F <;> simp only [Pos, modulus] at h ⊢ <;> obtain ⟨h1, h2, h3⟩ := h <;> positivity

end Fam

/-- n agrees with ξ(u) modulo m: n ≡ u modulo the 17-part of m, and n ≡ 1 modulo the rest. -/
def Agrees (u m n : ℕ) : Prop :=
  n ≡ u [MOD 17 ^ m.factorization 17] ∧ n ≡ 1 [MOD m / 17 ^ m.factorization 17]

/-- What the checks give at level j (P = 17^j) for the point ξ(u): an inverse u' of u mod P, and
the three cores ruled out for the targets that the families need (ab: u and u⁻¹; B: u and u²,
through a residue test `ok` that rejects −u, −u⁻¹, −u², −u⁻²; ad: u, for every K = 17^k,
j ≤ k ≤ 2j, and both multipliers u⁻¹ and u). -/
def Good (j u : ℕ) : Prop :=
  ∃ (u' : ℕ) (ok : ℕ → Bool), u' < 17 ^ j ∧ (u % 17 ^ j) * u' % 17 ^ j = 1 % 17 ^ j ∧
    (u * u % 17 ^ j) * (u' * u' % 17 ^ j) % 17 ^ j = 1 % 17 ^ j ∧
    ABOK (17 ^ j) (u % 17 ^ j) u' ∧ ABOK (17 ^ j) u' (u % 17 ^ j) ∧
    BOK (17 ^ j) ok ∧
    ok ((17 ^ j - u % 17 ^ j % 17 ^ j) % 17 ^ j) = false ∧
    ok ((17 ^ j - u' % 17 ^ j) % 17 ^ j) = false ∧
    ok ((17 ^ j - u * u % 17 ^ j % 17 ^ j) % 17 ^ j) = false ∧
    ok ((17 ^ j - u' * u' % 17 ^ j % 17 ^ j) % 17 ^ j) = false ∧
    ∀ k, j ≤ k → k ≤ 2 * j → ADOK (17 ^ j) (17 ^ k) u' ∧ ADOK (17 ^ j) (17 ^ k) (u % 17 ^ j)

/-! ## Arithmetic helpers -/

theorem prime17 : Nat.Prime 17 := by norm_num

/-- 17^i·m = 17^k·n with 17 ∤ m, n forces i = k and m = n. -/
theorem pow17_cancel {i k m n : ℕ} (hm : ¬ 17 ∣ m) (hn : ¬ 17 ∣ n)
    (h : 17 ^ i * m = 17 ^ k * n) : i = k ∧ m = n := by
  have key : ∀ {i k m n : ℕ}, ¬ 17 ∣ m → i < k → 17 ^ i * m = 17 ^ k * n → False := by
    intro i k m n hm hik h
    have : 17 ^ k = 17 ^ i * 17 ^ (k - i) := by rw [← pow_add]; congr 1; omega
    rw [this, mul_assoc] at h
    have h2 := Nat.eq_of_mul_eq_mul_left (by positivity) h
    rw [h2] at hm
    exact hm (Dvd.dvd.mul_right (dvd_pow_self 17 (by omega)) n)
  rcases lt_trichotomy i k with hik | hik | hik
  · exact (key hm hik h).elim
  · subst hik; exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) h⟩
  · exact (key hn hik h.symm).elim

theorem coprime_pow17 {j Q : ℕ} (h : ¬ 17 ∣ Q) : Nat.Coprime (17 ^ j) Q :=
  Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd prime17).mpr h)

/-- A factor f of P·Q (P = 17^j) is either prime to 17^j, and then divides Q, or divisible by 17. -/
theorem coprime_or_dvd17 (j f : ℕ) : Nat.Coprime f (17 ^ j) ∨ 17 ∣ f := by
  by_cases h : 17 ∣ f
  · exact Or.inr h
  · exact Or.inl (Nat.Coprime.symm (coprime_pow17 h))

/-! ## The three shapes -/

/-- ab shape: 4ab = PQ, Q ∣ e + 1, P ∣ e + τ, e ∣ a + b. -/
theorem ab_shape {P τ τ' : ℕ} (hP : 0 < P) (hok : ABOK P τ τ') (hτ : τ < P)
    (hinv : τ * τ' % P = 1 % P)
    {a b e Q : ℕ} (ha : 0 < a) (hb : 0 < b) (he : 0 < e)
    (h1 : 4 * a * b = P * Q) (h2 : Q ∣ e + 1) (h3 : P ∣ e + τ) (h4 : e ∣ a + b) : False := by
  have main : ∀ a b, 0 < a → 0 < b → a ≤ b → 4 * a * b = P * Q → e ∣ a + b → False := by
    intro a b ha hb hab h1 h4
    obtain ⟨t, ht⟩ := h2
    obtain ⟨c, hc⟩ := h4
    have ht1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · rw [h] at ht; omega
      · exact h
    have hle : e ≤ a + b := Nat.le_of_dvd (by omega) ⟨c, hc⟩
    have hkey : 4 * a * b * t = P * (e + 1) := by rw [h1, ht]; ring
    have hat : 4 * a * t ≤ 3 * P := by
      have : 4 * a * t * b ≤ 3 * P * b := by
        calc 4 * a * t * b = P * (e + 1) := by rw [← hkey]; ring
          _ ≤ P * (2 * b + 1) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ 3 * P * b := by nlinarith
      exact Nat.le_of_mul_le_mul_right this hb
    refine ab_core hP hok hτ hinv (a := a) (t := t) (c := c) ha ht1 he hat ?_ h3
    calc 4 * a * t * c * e = 4 * a * t * (a + b) := by rw [hc]; ring
      _ = 4 * a * a * t + 4 * a * b * t := by ring
      _ = 4 * a * a * t + P * e + P := by rw [hkey]; ring
  rcases Nat.le_total a b with hab | hba
  · exact main a b ha hb hab h1 h4
  · exact main b a hb ha hba (by rw [← h1]; ring) (by rwa [Nat.add_comm])

/-- B shape (II2): 4ad ∣ Pg + 1, g ∣ 4a²d + 1, P ∣ τ + 4a²d. -/
theorem b_shape {P : ℕ} {ok : ℕ → Bool} (hP : 0 < P) (hok : BOK P ok) {τ τ' : ℕ}
    (hinv : τ * τ' % P = 1 % P) (hr1 : ok ((P - τ % P) % P) = false)
    (hr2 : ok ((P - τ' % P) % P) = false) {a d g : ℕ} (ha : 0 < a) (hd : 0 < d) (hg : 0 < g)
    (h1 : 4 * a * d ∣ P * g + 1) (h2 : g ∣ 4 * a * a * d + 1) (h3 : P ∣ τ + 4 * a * a * d) :
    False := by
  obtain ⟨w, hw⟩ := h1
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · rw [h] at hw; omega
    · exact h
  refine b_core hP hok hinv hr1 hr2 (a := a) (d := d) (w := w) (g := g) ha hd hw1 hg
    (by rw [← hw]) ?_ h3
  have e1 : (4 * a * a * d + 1) * w = a * P * g + (a + w) := by
    calc (4 * a * a * d + 1) * w = a * (4 * a * d * w) + w := by ring
      _ = a * (P * g + 1) + w := by rw [← hw]
      _ = a * P * g + (a + w) := by ring
  have : g ∣ a * P * g + (a + w) := e1 ▸ Dvd.dvd.mul_right h2 w
  exact (Nat.dvd_add_right (Dvd.intro_left _ rfl)).mp this

/-- ad shape (I1): 4ad = PQ' with 17 ∤ Q', Q' ∣ f + 1, P ∣ f + τ, f ∣ 4a²d + 1. -/
theorem ad_shape {j τ τ' : ℕ} (hτinv : τ * τ' % 17 ^ j = 1 % 17 ^ j)
    (hok : ∀ k, j ≤ k → k ≤ 2 * j → ADOK (17 ^ j) (17 ^ k) τ' ∧ ADOK (17 ^ j) (17 ^ k) τ)
    {a d f Q' : ℕ} (ha : 0 < a) (hd : 0 < d) (hf : 0 < f)
    (h1 : 4 * a * d = 17 ^ j * Q') (hQ : ¬ 17 ∣ Q') (h2 : Q' ∣ f + 1) (h3 : 17 ^ j ∣ f + τ)
    (h4 : f ∣ 4 * a * a * d + 1) : False := by
  obtain ⟨α, a₁, ha₁, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha.ne' 17 (by norm_num)
  obtain ⟨β, d₁, hd₁, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' 17 (by norm_num)
  have ha1 : 0 < a₁ := Nat.pos_of_ne_zero (by rintro rfl; simp at ha)
  have hd1 : 0 < d₁ := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
  -- the 17-parts: α + β = j and Q' = 4a₁d₁
  have hsplit : 17 ^ (α + β) * (4 * a₁ * d₁) = 17 ^ j * Q' := by rw [← h1, pow_add]; ring
  have h17 : ¬ 17 ∣ 4 * a₁ * d₁ := by
    intro h
    rcases (Nat.Prime.dvd_mul prime17).mp h with h | h
    · rcases (Nat.Prime.dvd_mul prime17).mp h with h | h
      · exact absurd (Nat.le_of_dvd (by norm_num) h) (by norm_num)
      · exact ha₁ h
    · exact hd₁ h
  obtain ⟨hαβ, hQ'⟩ := pow17_cancel h17 hQ hsplit
  subst hQ'
  -- the cofactor h and the quotients x, y
  obtain ⟨h, hh⟩ := h4
  have hQd : 4 * a₁ * d₁ ∣ 4 * (17 ^ α * a₁) * (17 ^ α * a₁) * (17 ^ β * d₁) :=
    ⟨17 ^ α * (17 ^ α * a₁) * 17 ^ β, by ring⟩
  have hh1 : 4 * a₁ * d₁ ∣ h + 1 := by
    have e1 : (f + 1) * h = 4 * (17 ^ α * a₁) * (17 ^ α * a₁) * (17 ^ β * d₁) + (h + 1) := by
      rw [Nat.add_mul, ← hh]; ring
    have : 4 * a₁ * d₁ ∣ (f + 1) * h := Dvd.dvd.mul_right h2 h
    rw [e1] at this
    exact (Nat.dvd_add_right hQd).mp this
  obtain ⟨x, hx⟩ := h2
  obtain ⟨y, hy⟩ := hh1
  have hx1 : 1 ≤ x := by
    rcases Nat.eq_zero_or_pos x with h0 | h0
    · rw [h0] at hx; omega
    · exact h0
  have hy1 : 1 ≤ y := by
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · rw [h0] at hy; omega
    · exact h0
  -- the equation a₁(4d₁xy) = x + y + a₁·17^(α+j)
  have heq : a₁ * (4 * d₁ * x * y) = x + y + a₁ * 17 ^ (α + j) := by
    have e2 : (4 * a₁ * d₁) * ((4 * a₁ * d₁) * x * y) =
        (4 * a₁ * d₁) * (17 ^ α * a₁ * 17 ^ j + x + y) := by
      have : (f + 1) * (h + 1) = 4 * (17 ^ α * a₁) * (17 ^ α * a₁) * (17 ^ β * d₁) + (f + 1) + (h + 1) := by
        rw [show (f + 1) * (h + 1) = f * h + f + h + 1 by ring, ← hh]; ring
      rw [hx, hy] at this
      have e3 : 4 * (17 ^ α * a₁) * (17 ^ α * a₁) * (17 ^ β * d₁) =
          (17 ^ α * a₁) * (17 ^ j * (4 * a₁ * d₁)) := by rw [← h1]; ring
      rw [e3] at this
      calc (4 * a₁ * d₁) * ((4 * a₁ * d₁) * x * y) = 4 * a₁ * d₁ * x * (4 * a₁ * d₁ * y) := by ring
        _ = _ := this
        _ = _ := by ring
    have e4 := Nat.eq_of_mul_eq_mul_left (by positivity) e2
    rw [pow_add]
    calc a₁ * (4 * d₁ * x * y) = 4 * a₁ * d₁ * x * y := by ring
      _ = 17 ^ α * a₁ * 17 ^ j + x + y := e4
      _ = _ := by ring
  -- the target: 17^j ∣ x + τy
  have hP4 : 17 ^ j ∣ 4 * (17 ^ α * a₁) * (17 ^ α * a₁) * (17 ^ β * d₁) :=
    ⟨(17 ^ α * a₁) * (4 * a₁ * d₁), by
      rw [show 4 * (17 ^ α * a₁) * (17 ^ α * a₁) * (17 ^ β * d₁) =
        (17 ^ α * a₁) * (4 * (17 ^ α * a₁) * (17 ^ β * d₁)) by ring, h1]; ring⟩
  have hτh : 17 ^ j ∣ 1 + τ * h := by
    have e5 : h * (f + τ) = 4 * (17 ^ α * a₁) * (17 ^ α * a₁) * (17 ^ β * d₁) + (1 + τ * h) := by
      rw [Nat.mul_add, Nat.mul_comm h f, ← hh]; ring
    have := Dvd.dvd.mul_left h3 h
    rw [e5] at this
    exact (Nat.dvd_add_right hP4).mp this
  have hxy : 17 ^ j ∣ x + τ * y := by
    have e6 : 4 * a₁ * d₁ * (x + τ * y) = (f + τ) + (1 + τ * h) := by
      have : 4 * a₁ * d₁ * (x + τ * y) = 4 * a₁ * d₁ * x + τ * (4 * a₁ * d₁ * y) := by ring
      rw [this, ← hx, ← hy]; ring
    have : 17 ^ j ∣ 4 * a₁ * d₁ * (x + τ * y) := e6 ▸ Nat.dvd_add h3 hτh
    exact (coprime_pow17 h17).dvd_of_dvd_mul_left this
  obtain ⟨hA, hB⟩ := hok (α + j) (by omega) (by omega)
  rcases Nat.le_total x y with hle | hle
  · exact ad_core hA hx1 hle ha1 hd1 heq (dvd_swap_inv hτinv hxy)
  · refine ad_core hB hy1 hle ha1 hd1 ?_ hxy
    rw [show 4 * d₁ * y * x = 4 * d₁ * x * y by ring, heq]; ring

end Xi5
