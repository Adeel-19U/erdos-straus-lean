import Optimality.ParityTree

/-!
# Why the tree lists 1801801 mod 2,042,040 (Brief 12, item 4)

The class `1801801 mod 2,042,040` (`2,042,040 = 840·11·13·17`) is a lift of `2521 mod 14280`, the
lineage of ξ₅ in `notes/frontier-theory.md` (the profinite point that is 5 in Z₁₇ and 1 at every
other prime). The tree lists it at modulus 2,042,040. This file proves in Lean that it has to:

**`not_covered_1801801`.** For every modulus `m ∣ 2,042,040` and every reason `w` of nonzero kind
(not an exclusion), `entryOK m exc (1801801 mod m) w = false`. So no reason of any kind the
tree checker accepts (Type I/II witnesses, divisors, Elsholtz–Tao families 5–10), at any level
whose modulus divides 2,042,040, covers this class.

The proof:

1. `entryOK_fam` (`ParityTree.lean`) turns an accepted reason into its family's hypotheses for
   the residue `1801801 mod m`, with own modulus dividing `m`; `FamConds.transfer` moves them to
   the residue 1801801 itself.
2. `1801801 mod 2,042,040` is a near-square class at 17 (`nearSquare_1801801`: 1801801 ≡ 5 is a
   non-residue mod 17, and 1801801 ≡ 1 mod 120,120). So the parity rule `famConds_parity`
   applies: `v₁₇` of the reason's parity part is odd, in particular `17` divides it.
3. Since the own modulus divides 2,042,040, all parameters are bounded (a few through a
   congruence, see `chk2`, `chk5`, `chk8`, `chk9`), and a finite check by `decide` shows that no
   family with `17` in its parity part contains 1801801 (`chk1` … `chk10`). The parity rule cuts
   each search: for example only the 729 pairs `(a, d)` with `17 ∣ d` need checking for I1.

The search is exhaustive within these bounds and checked by the kernel, so this is a Lean
result, not a computation. It is the level-1 case (`v₁₇(m) ≤ 1`) of the computed statement that
ξ₅ lies in no family class with `v₁₇(m) ≤ 9` (Brief 9). Since `1801801 ≡ 2521 (mod 14280)`, the
same holds for `2521 mod 14280` at every modulus dividing 14280 (`not_covered_2521`).
-/

namespace ErdosStrausOptimality.Parity.Lineage

/-! ### Enumerating divisors of a squarefree number -/

/-- All triples `(a, b, c)` obtained by giving each prime of the list to `a`, `b`, `c` or none. -/
def trips : List ℕ → List (ℕ × ℕ × ℕ)
  | [] => [(1, 1, 1)]
  | p :: ps => (trips ps).flatMap fun t =>
      [t, (p * t.1, t.2.1, t.2.2), (t.1, p * t.2.1, t.2.2), (t.1, t.2.1, p * t.2.2)]

/-- If `abc` divides a product of primes, then `(a, b, c)` is one of the `trips`. -/
theorem mem_trips : ∀ (ps : List ℕ), (∀ p ∈ ps, p.Prime) → ∀ a b c : ℕ,
    a * b * c ∣ ps.prod → (a, b, c) ∈ trips ps
  | [], _, a, b, c, h => by
    simp only [List.prod_nil, Nat.dvd_one, mul_eq_one] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    simp [trips]
  | p :: ps, hp, a, b, c, h => by
    have hpp : p.Prime := hp p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, q.Prime := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    rw [List.prod_cons] at h
    simp only [trips, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    by_cases ha : p ∣ a
    · obtain ⟨a', rfl⟩ := ha
      have : a' * b * c ∣ ps.prod :=
        Nat.dvd_of_mul_dvd_mul_left hpp.pos (by convert h using 1; ring)
      exact ⟨(a', b, c), mem_trips ps hps a' b c this, by simp⟩
    by_cases hb : p ∣ b
    · obtain ⟨b', rfl⟩ := hb
      have : a * b' * c ∣ ps.prod :=
        Nat.dvd_of_mul_dvd_mul_left hpp.pos (by convert h using 1; ring)
      exact ⟨(a, b', c), mem_trips ps hps a b' c this, by simp⟩
    by_cases hc : p ∣ c
    · obtain ⟨c', rfl⟩ := hc
      have : a * b * c' ∣ ps.prod :=
        Nat.dvd_of_mul_dvd_mul_left hpp.pos (by convert h using 1; ring)
      exact ⟨(a, b, c'), mem_trips ps hps a b c' this, by simp⟩
    have hcop : Nat.Coprime (a * b * c) p := by
      refine Nat.Coprime.symm ((hpp.coprime_iff_not_dvd).mpr fun hd => ?_)
      rcases (Nat.Prime.dvd_mul hpp).mp hd with hd | hd
      · rcases (Nat.Prime.dvd_mul hpp).mp hd with hd | hd
        · exact ha hd
        · exact hb hd
      · exact hc hd
    exact ⟨(a, b, c), mem_trips ps hps a b c (hcop.dvd_of_dvd_mul_left (mul_comm p ps.prod ▸ h)),
      by simp⟩

/-! ### The constants -/

/-- The primes of `2,042,040 / 4 = 510,510`. -/
def P : List ℕ := [2, 3, 5, 7, 11, 13, 17]

theorem P_prime : ∀ p ∈ P, p.Prime := by
  intro p hp; simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem P_prod : P.prod = 510510 := by decide

/-- The class. -/
abbrev R : ℕ := 1801801

/-- Its inverse modulo 2,042,040 (the lift `1681681` of ξ₇: `7 ≡ 5⁻¹ mod 17`). -/
abbrev U : ℕ := 1681681

theorem RU : R * U % 2042040 = 1 := by decide

/-- `X ∣ 2,042,040` gives `R·U ≡ 1 (mod X)`. -/
theorem RU_mod {X : ℕ} (hX : X ∣ 2042040) : R * U ≡ 1 [MOD X] :=
  (show R * U ≡ 1 [MOD 2042040] from RU).of_dvd hX

/-- A divisor of `4·N` written as `4·(abc)` gives a triple dividing `N`. -/
theorem mem_of_four {a b c : ℕ} (h : 4 * (a * b * c) ∣ 2042040) : (a, b, c) ∈ trips P :=
  mem_trips P P_prime a b c (by
    rw [P_prod]; exact Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 4) (by simpa using h))

/-! ### Two arithmetic facts -/

/-- `m ∣ x`, `0 < x < 2m` force `x = m`. -/
theorem eq_of_dvd_lt {m x : ℕ} (h : m ∣ x) (h0 : 0 < x) (h2 : x < 2 * m) : x = m := by
  obtain ⟨k, rfl⟩ := h
  rcases k with _ | _ | k
  · simp at h0
  · simp
  · nlinarith

/-- A residue `0 < e < m` with `m ∣ e + x` is `(m - x mod m) mod m`. -/
theorem eq_neg_mod {m e x : ℕ} (h0 : 0 < e) (hm : e < m) (h : m ∣ e + x) :
    e = (m - x % m) % m := by
  have hx := Nat.mod_add_div x m
  have hmx : m ∣ e + x % m := by
    have : e + x = (e + x % m) + m * (x / m) := by omega
    rw [this] at h
    exact (Nat.dvd_add_left (dvd_mul_right m _)).mp h
  have hlt : x % m < m := Nat.mod_lt _ (by omega)
  have := eq_of_dvd_lt hmx (by omega) (by omega)
  rw [show m - x % m = e by omega, Nat.mod_eq_of_lt hm]

/-- `X ∣ R·x + y` and `X ∣ 2,042,040` give `X ∣ x + y·U` (`U = R⁻¹`). -/
theorem dvd_add_mul_U {X x y : ℕ} (hX : X ∣ 2042040) (h : X ∣ R * x + y) : X ∣ x + y * U := by
  have h1 : (R * x + y) * U ≡ x + y * U [MOD X] := by
    have : (R * x + y) * U = x * (R * U) + y * U := by ring
    rw [this]
    have := ((RU_mod hX).mul_left x).add_right (y * U)
    simpa using this
  exact Nat.modEq_zero_iff_dvd.mp (h1.symm.trans (Nat.modEq_zero_iff_dvd.mpr (h.mul_right U)))

/-- `X ∣ R·e + 1` and `X ∣ 2,042,040` give `X ∣ e + U`. -/
theorem dvd_add_U {X e : ℕ} (hX : X ∣ 2042040) (h : X ∣ R * e + 1) : X ∣ e + U := by
  simpa using dvd_add_mul_U hX h

/-! ### The finite checks (by `decide`) -/

/-- Type I: no `(a, b, c)`, `17 ∣ ab`, `4abc ∣ 2,042,040` with `4abc ∣ R(a + b) + c`. -/
def chk1 : Bool := (trips P).all fun t =>
  (t.1 * t.2.1) % 17 != 0 || (R * (t.1 + t.2.1) + t.2.2) % (4 * t.1 * t.2.1 * t.2.2) != 0

/-- Type II: the only candidate `e ≡ -R (mod 4ab)` below `4ab` does not divide `a + b`. -/
def chk2 : Bool := (trips P).all fun t =>
  t.2.2 != 1 || (t.1 * t.2.1) % 17 != 0 ||
    ((4 * t.1 * t.2.1 - R % (4 * t.1 * t.2.1)) % (4 * t.1 * t.2.1) == 0 ||
     (t.1 + t.2.1) % ((4 * t.1 * t.2.1 - R % (4 * t.1 * t.2.1)) % (4 * t.1 * t.2.1)) != 0)

/-- I1: with `m = 4ad`, `N = 4a²d + 1 = fg`, either `f < m` (so `f ≡ -R`) or `g < m`
(so `g ≡ -R⁻¹`); neither candidate divides `N`. -/
def chk5 : Bool := (trips P).all fun t =>
  t.2.2 != 1 || t.2.1 % 17 != 0 ||
    (((4 * t.1 * t.2.1 - R % (4 * t.1 * t.2.1)) % (4 * t.1 * t.2.1) == 0 ||
      (4 * t.1 * t.1 * t.2.1 + 1) % ((4 * t.1 * t.2.1 - R % (4 * t.1 * t.2.1)) % (4 * t.1 * t.2.1)) != 0) &&
     ((4 * t.1 * t.2.1 - U % (4 * t.1 * t.2.1)) % (4 * t.1 * t.2.1) == 0 ||
      (4 * t.1 * t.1 * t.2.1 + 1) % ((4 * t.1 * t.2.1 - U % (4 * t.1 * t.2.1)) % (4 * t.1 * t.2.1)) != 0))

/-- I2. -/
def chk6 : Bool := (trips P).all fun t =>
  (t.1 * t.2.1 * t.2.2) % 17 != 0 || (R + t.2.2) % (4 * t.1 * t.2.1) != 0 ||
    (t.1 * R + t.2.1) % t.2.2 != 0

/-- I3. -/
def chk7 : Bool := (trips P).all fun t =>
  t.2.1 % 17 != 0 || (R + t.2.2) % (4 * t.1 * t.2.1) != 0 ||
    (R * R + 4 * t.1 * t.1 * t.2.1) % t.2.2 != 0

/-- I4: the only candidate `e ≡ -R⁻¹ (mod 4ab)` below `4ab` does not divide `a + b`. -/
def chk8 : Bool := (trips P).all fun t =>
  t.2.2 != 1 || (t.1 * t.2.1) % 17 != 0 ||
    ((4 * t.1 * t.2.1 - U % (4 * t.1 * t.2.1)) % (4 * t.1 * t.2.1) == 0 ||
     (t.1 + t.2.1) % ((4 * t.1 * t.2.1 - U % (4 * t.1 * t.2.1)) % (4 * t.1 * t.2.1)) != 0)

/-- II2, one pair: `a`, `c` with `K = adc` and the condition `f ∣ R + 4a²d`. -/
def ok9 (f a c : ℕ) : Bool :=
  a == 0 || c == 0 || ((f + 1) / 4) % (a * c) != 0 ||
    (R + 4 * a * a * ((f + 1) / 4 / (a * c))) % f != 0

/-- II2: for `f`, write `f + 1 = 4adc`; `f ∣ Rc + a` fixes `a` from `c` and `c` from `a`, and
`min(a, c) < 360` since `ac ≤ (f + 1)/4 < 360²`. -/
def chk9 : Bool := (trips P).all fun t =>
  t.2.1 != 1 || t.2.2 != 1 || t.1 % 17 != 0 || t.1 % 2 == 0 || (t.1 + 1) % 4 != 0 ||
    (List.range 360).all fun s =>
      ok9 t.1 s ((t.1 - s * U % t.1) % t.1) && ok9 t.1 ((t.1 - R * s % t.1) % t.1) s

/-- II3. -/
def chk10 : Bool := (trips P).all fun t =>
  (t.2.1 * t.2.2) % 17 != 0 || (R + (4 * t.1 * t.1 * t.2.1 + t.2.2)) % (4 * t.1 * t.2.1 * t.2.2) != 0

/-- All eight checks in one pass over `trips P`: the conjunction of the bodies of `chk1` …
`chk10`, in that order. Building `trips P` (16,384 triples) is most of the kernel's work, so one
pass instead of eight makes this file about 5× faster. -/
def chkAll : Bool := (trips P).all fun t =>
  ((t.1 * t.2.1) % 17 != 0 || (R * (t.1 + t.2.1) + t.2.2) % (4 * t.1 * t.2.1 * t.2.2) != 0) && (
  (t.2.2 != 1 || (t.1 * t.2.1) % 17 != 0 ||
       ((4 * t.1 * t.2.1 - R % (4 * t.1 * t.2.1)) % (4 * t.1 * t.2.1) == 0 ||
        (t.1 + t.2.1) % ((4 * t.1 * t.2.1 - R % (4 * t.1 * t.2.1)) % (4 * t.1 * t.2.1)) != 0)) && (
  (t.2.2 != 1 || t.2.1 % 17 != 0 ||
       (((4 * t.1 * t.2.1 - R % (4 * t.1 * t.2.1)) % (4 * t.1 * t.2.1) == 0 ||
         (4 * t.1 * t.1 * t.2.1 + 1) % ((4 * t.1 * t.2.1 - R % (4 * t.1 * t.2.1)) % (4 * t.1 * t.2.1)) != 0) &&
        ((4 * t.1 * t.2.1 - U % (4 * t.1 * t.2.1)) % (4 * t.1 * t.2.1) == 0 ||
         (4 * t.1 * t.1 * t.2.1 + 1) % ((4 * t.1 * t.2.1 - U % (4 * t.1 * t.2.1)) % (4 * t.1 * t.2.1)) != 0))) && (
  ((t.1 * t.2.1 * t.2.2) % 17 != 0 || (R + t.2.2) % (4 * t.1 * t.2.1) != 0 ||
       (t.1 * R + t.2.1) % t.2.2 != 0) && (
  (t.2.1 % 17 != 0 || (R + t.2.2) % (4 * t.1 * t.2.1) != 0 ||
       (R * R + 4 * t.1 * t.1 * t.2.1) % t.2.2 != 0) && (
  (t.2.2 != 1 || (t.1 * t.2.1) % 17 != 0 ||
       ((4 * t.1 * t.2.1 - U % (4 * t.1 * t.2.1)) % (4 * t.1 * t.2.1) == 0 ||
        (t.1 + t.2.1) % ((4 * t.1 * t.2.1 - U % (4 * t.1 * t.2.1)) % (4 * t.1 * t.2.1)) != 0)) && (
  (t.2.1 != 1 || t.2.2 != 1 || t.1 % 17 != 0 || t.1 % 2 == 0 || (t.1 + 1) % 4 != 0 ||
       (List.range 360).all fun s =>
         ok9 t.1 s ((t.1 - s * U % t.1) % t.1) && ok9 t.1 ((t.1 - R * s % t.1) % t.1) s) && (
  ((t.2.1 * t.2.2) % 17 != 0 || (R + (4 * t.1 * t.1 * t.2.1 + t.2.2)) % (4 * t.1 * t.2.1 * t.2.2) != 0))))))))

theorem chkAll_ok : chkAll = true := by decide +kernel

theorem chk1_ok : chk1 = true := List.all_eq_true.mpr fun _ ht => by
  have h := List.all_eq_true.mp chkAll_ok _ ht; simp only [Bool.and_eq_true] at h; exact h.1
theorem chk2_ok : chk2 = true := List.all_eq_true.mpr fun _ ht => by
  have h := List.all_eq_true.mp chkAll_ok _ ht; simp only [Bool.and_eq_true] at h; exact h.2.1
theorem chk5_ok : chk5 = true := List.all_eq_true.mpr fun _ ht => by
  have h := List.all_eq_true.mp chkAll_ok _ ht; simp only [Bool.and_eq_true] at h; exact h.2.2.1
theorem chk6_ok : chk6 = true := List.all_eq_true.mpr fun _ ht => by
  have h := List.all_eq_true.mp chkAll_ok _ ht; simp only [Bool.and_eq_true] at h; exact h.2.2.2.1
theorem chk7_ok : chk7 = true := List.all_eq_true.mpr fun _ ht => by
  have h := List.all_eq_true.mp chkAll_ok _ ht; simp only [Bool.and_eq_true] at h; exact h.2.2.2.2.1
theorem chk8_ok : chk8 = true := List.all_eq_true.mpr fun _ ht => by
  have h := List.all_eq_true.mp chkAll_ok _ ht; simp only [Bool.and_eq_true] at h; exact h.2.2.2.2.2.1
theorem chk9_ok : chk9 = true := List.all_eq_true.mpr fun _ ht => by
  have h := List.all_eq_true.mp chkAll_ok _ ht; simp only [Bool.and_eq_true] at h; exact h.2.2.2.2.2.2.1
theorem chk10_ok : chk10 = true := List.all_eq_true.mpr fun _ ht => by
  have h := List.all_eq_true.mp chkAll_ok _ ht; simp only [Bool.and_eq_true] at h; exact h.2.2.2.2.2.2.2

/-! ### Soundness of the checks -/

theorem mod17 {x : ℕ} (h : 17 ∣ x) : x % 17 = 0 := Nat.mod_eq_zero_of_dvd h

theorem pos_of_dvd_add {m x y : ℕ} (h : m ∣ x + y) (hx : 0 < x) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with rfl | h'
  · rw [zero_dvd_iff] at h; omega
  · exact h'

theorem no1 {a b c : ℕ} (h : FamConds (1, a, b, c) R) (hown : 4 * a * b * c ∣ 2042040)
    (h17 : 17 ∣ a * b) : False := by
  obtain ⟨-, -, -, hd⟩ := h
  have := List.all_eq_true.mp chk1_ok (a, b, c) (mem_of_four (a := a) (b := b) (c := c) (by convert hown using 1; ring))
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at this
  rcases this with h1 | h1
  · exact h1 (mod17 h17)
  · exact h1 (Nat.mod_eq_zero_of_dvd hd)

theorem no2 {a b e : ℕ} (h : FamConds (2, a, b, e) R) (hown : 4 * a * b ∣ 2042040)
    (h17 : 17 ∣ a * b) : False := by
  obtain ⟨ha, hb, he, hab, hRe⟩ := h
  have hlt : e < 4 * a * b := by
    have := Nat.le_of_dvd (by omega) hab; nlinarith
  have heq := eq_neg_mod he hlt (by rw [add_comm]; exact hRe)
  have := List.all_eq_true.mp chk2_ok (a, b, 1) (mem_of_four (by rw [mul_one, ← mul_assoc]; exact hown))
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, not_true_eq_false, false_or] at this
  rw [← heq] at this
  rcases this with h1 | h1 | h1
  · exact h1 (mod17 h17)
  · omega
  · exact h1 (Nat.mod_eq_zero_of_dvd hab)

theorem no5 {a d f : ℕ} (h : FamConds (5, a, d, f) R) (hown : 4 * a * d ∣ 2042040)
    (h17 : 17 ∣ d) : False := by
  obtain ⟨hd, hf, hRf⟩ := h
  have hm : 0 < 4 * a * d := pos_of_dvd_add hRf (by norm_num)
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h; · simp at hm
    · exact h
  have hf0 : 0 < f := by
    rcases Nat.eq_zero_or_pos f with rfl | h; · rw [zero_dvd_iff] at hf; omega
    · exact h
  obtain ⟨g, hg⟩ := hf
  have := List.all_eq_true.mp chk5_ok (a, d, 1) (mem_of_four (by rw [mul_one, ← mul_assoc]; exact hown))
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, not_true_eq_false, false_or,
    Bool.and_eq_true] at this
  rcases this with h1 | ⟨h1, h2⟩
  · exact h1 (mod17 h17)
  by_cases hfm : f < 4 * a * d
  · have heq := eq_neg_mod hf0 hfm (by rw [add_comm]; exact hRf)
    rw [← heq] at h1
    rcases h1 with h1 | h1
    · omega
    · exact h1 (by rw [hg]; exact Nat.mul_mod_right f g)
  · -- then g ≤ a < 4ad, and g ≡ -R⁻¹ (mod 4ad)
    have hg0 : 0 < g := by
      rcases Nat.eq_zero_or_pos g with rfl | h; · simp at hg
      · exact h
    have hga : g ≤ a := by
      by_contra hc
      have : 4 * a * d * (a + 1) ≤ f * g := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have hgm : g < 4 * a * d := by nlinarith
    have h1' : 4 * a * d ∣ R * g + 1 := by
      have h3 : 4 * a * d ∣ (R + f) * g := hRf.mul_right g
      have : (R + f) * g = (R * g + 1) + 4 * a * d * a := by
        rw [add_mul, ← hg]; ring
      rw [this] at h3
      exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp h3
    have heq := eq_neg_mod hg0 hgm (dvd_add_U hown h1')
    rw [← heq] at h2
    rcases h2 with h2 | h2
    · omega
    · exact h2 (by rw [hg]; exact Nat.mul_mod_left f g)

theorem no6 {a c f : ℕ} (h : FamConds (6, a, c, f) R) (hown : 4 * a * c * f ∣ 2042040)
    (h17 : 17 ∣ a * c * f) : False := by
  obtain ⟨-, -, -, h1, h2⟩ := h
  have := List.all_eq_true.mp chk6_ok (a, c, f) (mem_of_four (a := a) (b := c) (c := f) (by convert hown using 1; ring))
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at this
  rcases this with (h3 | h3) | h3
  · exact h3 (mod17 h17)
  · exact h3 (Nat.mod_eq_zero_of_dvd h1)
  · exact h3 (Nat.mod_eq_zero_of_dvd h2)

theorem no7 {c d f : ℕ} (h : FamConds (7, c, d, f) R) (hown : 4 * c * d * f ∣ 2042040)
    (h17 : 17 ∣ d) : False := by
  obtain ⟨-, -, h1, h2⟩ := h
  have := List.all_eq_true.mp chk7_ok (c, d, f) (mem_of_four (a := c) (b := d) (c := f) (by convert hown using 1; ring))
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at this
  rcases this with (h3 | h3) | h3
  · exact h3 (mod17 h17)
  · exact h3 (Nat.mod_eq_zero_of_dvd h1)
  · exact h3 (Nat.mod_eq_zero_of_dvd h2)

theorem no8 {a b e : ℕ} (h : FamConds (8, a, b, e) R) (hown : 4 * a * b ∣ 2042040)
    (h17 : 17 ∣ a * b) : False := by
  obtain ⟨ha, hb, hab, -, h1⟩ := h
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with rfl | h; · rw [zero_dvd_iff] at hab; omega
    · exact h
  have hlt : e < 4 * a * b := by
    have := Nat.le_of_dvd (by omega) hab; nlinarith
  have heq := eq_neg_mod he hlt (dvd_add_U hown h1)
  have := List.all_eq_true.mp chk8_ok (a, b, 1) (mem_of_four (by rw [mul_one, ← mul_assoc]; exact hown))
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, not_true_eq_false, false_or] at this
  rw [← heq] at this
  rcases this with h1 | h1 | h1
  · exact h1 (mod17 h17)
  · omega
  · exact h1 (Nat.mod_eq_zero_of_dvd hab)

theorem no9 {a d f : ℕ} (h : FamConds (9, a, d, f) R) (hown : f ∣ 2042040) (h17 : 17 ∣ f) :
    False := by
  obtain ⟨hd, ⟨C, hC⟩, hRf⟩ := h
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h; · simp at hC
    · exact h
  have hC0 : 0 < C := by
    rcases Nat.eq_zero_or_pos C with rfl | h; · simp at hC
    · exact h
  have hf2 : f % 2 = 1 := by
    have : 2 ∣ f + 1 := ⟨2 * a * d * C, by rw [hC]; ring⟩
    omega
  have hf4 : (f + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd ⟨a * d * C, by rw [hC]; ring⟩
  have hK : (f + 1) / 4 = a * C * d := by rw [hC]; rw [show 4 * a * d * C = 4 * (a * C * d) by ring]; simp
  -- f ∣ R C + a and f ∣ C + a U
  have h1 : f ∣ R * C + a := by
    have h3 : f ∣ (R + 4 * a * a * d) * C := hRf.mul_right C
    have : (R + 4 * a * a * d) * C = (R * C + a) + f * a := by
      have : (R + 4 * a * a * d) * C = R * C + a * (4 * a * d * C) := by ring
      rw [this, ← hC]; ring
    rw [this] at h3
    exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp h3
  have h2 : f ∣ C + a * U := dvd_add_mul_U hown h1
  have hc2 : Nat.Coprime f 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
  have hf' : f ∣ 255255 :=
    (show Nat.Coprime f 8 by simpa using hc2.pow_right 3).dvd_of_dvd_mul_right
      (by simpa using hown)
  have hfle : f ≤ 255255 := Nat.le_of_dvd (by norm_num) hf'
  have hmem : (f, 1, 1) ∈ trips P := mem_trips P P_prime f 1 1 (by
    rw [P_prod, mul_one, mul_one]; exact hf'.trans ⟨2, by norm_num⟩)
  have := List.all_eq_true.mp chk9_ok (f, 1, 1) hmem
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, not_true_eq_false, false_or,
    List.all_eq_true, List.mem_range, Bool.and_eq_true] at this
  have hall : ∀ s < 360, ok9 f s ((f - s * U % f) % f) = true ∧
      ok9 f ((f - R * s % f) % f) s = true := by
    have e17 := mod17 h17
    rcases this with ((h | h) | h) | h
    · exact absurd e17 h
    · omega
    · exact absurd hf4 h
    · exact h
  have hacd : a * C ≤ a * C * d := Nat.le_mul_of_pos_right _ hd
  have haC : a ≤ a * C := Nat.le_mul_of_pos_right _ hC0
  have hCa : C ≤ a * C := Nat.le_mul_of_pos_left _ ha
  have haf : a < f := by omega
  have hCf : C < f := by omega
  have hK' : a * C < 360 * 360 := by omega
  have hpos : 0 < a * C := Nat.mul_pos ha hC0
  -- the final test, once `a` and `c` are the actual parameters
  have fin : ok9 f a C = true → False := by
    intro hok
    simp only [ok9, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, hK,
      Nat.mul_mod_right, Nat.mul_div_cancel_left d hpos, not_true_eq_false, or_false] at hok
    rcases hok with (h | h) | h
    · omega
    · omega
    · exact h (Nat.mod_eq_zero_of_dvd hRf)
  by_cases has : a < 360
  · have heq := eq_neg_mod hC0 hCf h2
    have := (hall a has).1
    rw [← heq] at this
    exact fin this
  · have hCs : C < 360 := by
      by_contra hc
      have : 360 * 360 ≤ a * C := Nat.mul_le_mul (by omega) (by omega)
      omega
    have heq := eq_neg_mod ha haf (by rw [add_comm]; exact h1)
    have := (hall C hCs).2
    rw [← heq] at this
    exact fin this

theorem no10 {a d e : ℕ} (h : FamConds (10, a, d, e) R) (hown : 4 * a * d * e ∣ 2042040)
    (h17 : 17 ∣ d * e) : False := by
  obtain ⟨-, -, h1⟩ := h
  have := List.all_eq_true.mp chk10_ok (a, d, e)
    (mem_of_four (a := a) (b := d) (c := e) (by convert hown using 1; ring))
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at this
  rcases this with h3 | h3
  · exact h3 (mod17 h17)
  · exact h3 (Nat.mod_eq_zero_of_dvd h1)

/-- **No family class with 17 in its parity part and own modulus dividing 2,042,040 contains
1801801.** -/
theorem no_family {w : Wit} (h : FamConds w R) (hown : w.ownModulus ∣ 2042040)
    (h17 : 17 ∣ w.parityPart) : False := by
  obtain ⟨k, a, b, c⟩ := w
  rcases FamConds.kind h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact no1 h hown h17
  · exact no2 h hown h17
  · exact no5 h hown h17
  · exact no6 h hown h17
  · exact no7 h hown h17
  · exact no8 h hown h17
  · exact no9 h hown h17
  · exact no10 h hown h17

/-! ### The theorem -/

theorem ordCompl_17_2042040 : ordCompl[17] 2042040 = 120120 := by
  have h : (2042040 : ℕ).factorization 17 = 1 := by
    rw [show (2042040 : ℕ) = 17 * 120120 by norm_num, Nat.factorization_mul (by norm_num)
      (by norm_num), Finsupp.add_apply, (by norm_num : Nat.Prime 17).factorization,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  rw [h]; norm_num

/-- `1801801 mod 2,042,040` is a near-square class at 17: `1801801 ≡ 5 (mod 17)` is a
non-residue, and `1801801 ≡ 1² (mod 120,120)`. -/
theorem nearSquare_1801801 : NearSquareClass 17 2042040 1801801 :=
  ⟨by norm_num, ⟨1, by rw [ordCompl_17_2042040]; decide, by rw [ordCompl_17_2042040]⟩⟩

/-- **The tree has to list 1801801 mod 2,042,040.** At every modulus `m ∣ 2,042,040`, no reason
of nonzero kind that the tree checker `entryOK` accepts covers the class `1801801 mod m`,
whatever the exclusion list. -/
theorem not_covered_1801801 {m : ℕ} (hm : m ∣ 2042040) (exc : NatTree) (w : Wit)
    (hk : w.1 ≠ 0) : entryOK m exc (1801801 % m) w = false := by
  by_contra hne
  have h : entryOK m exc (1801801 % m) w = true := by simpa using hne
  have hcop : Nat.Coprime (1801801 % m) m := by
    have h0 : Nat.Coprime m 1801801 := Nat.Coprime.coprime_dvd_left hm (by norm_num)
    unfold Nat.Coprime; rw [← Nat.gcd_rec]; exact h0
  obtain ⟨hfam, hown⟩ := entryOK_fam hcop hk h
  have hfam' : FamConds w R := hfam.transfer ((Nat.mod_modEq 1801801 m).symm.of_dvd hown)
  have hown' := hown.trans hm
  have hodd := famConds_parity (by norm_num : Nat.Prime 17) (by norm_num) (by norm_num)
    nearSquare_1801801 hown' hfam'
  have h17 : 17 ∣ w.parityPart :=
    Nat.dvd_of_factorization_pos (by rcases hodd with ⟨t, ht⟩; omega)
  exact no_family hfam' hown' h17

/-- The same for the class itself at the tree's level 2,042,040. -/
theorem not_covered_1801801_top (exc : NatTree) (w : Wit) (hk : w.1 ≠ 0) :
    entryOK 2042040 exc 1801801 w = false :=
  not_covered_1801801 dvd_rfl exc w hk

/-- **The lineage at 14,280.** `1801801 ≡ 2521 (mod 14280)`, so at every modulus `m ∣ 14,280` no
reason of nonzero kind accepted by `entryOK` covers `2521 mod m`. -/
theorem not_covered_2521 {m : ℕ} (hm : m ∣ 14280) (exc : NatTree) (w : Wit) (hk : w.1 ≠ 0) :
    entryOK m exc (2521 % m) w = false := by
  have hm' : m ∣ 2042040 := hm.trans ⟨143, by norm_num⟩
  have : 2521 % m = 1801801 % m :=
    (show 2521 ≡ 1801801 [MOD 14280] by decide).of_dvd hm
  rw [this]; exact not_covered_1801801 hm' exc w hk

end ErdosStrausOptimality.Parity.Lineage

#print axioms ErdosStrausOptimality.Parity.Lineage.mem_trips
#print axioms ErdosStrausOptimality.Parity.Lineage.no_family
#print axioms ErdosStrausOptimality.Parity.Lineage.nearSquare_1801801
#print axioms ErdosStrausOptimality.Parity.Lineage.not_covered_1801801
#print axioms ErdosStrausOptimality.Parity.Lineage.not_covered_1801801_top
#print axioms ErdosStrausOptimality.Parity.Lineage.not_covered_2521
