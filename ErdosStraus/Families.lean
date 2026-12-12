module

public import ErdosStraus.Covering

@[expose] public section

/-!
# Elsholtz and Tao's polynomial families

Elsholtz and Tao (J. Aust. Math. Soc. 94 (2013), Prop. 1.9) list seven families of residue
classes that are solvable by polynomials. Each is given by three parameters and congruences for
n; on such a class the Type I or Type II parameters are polynomials in n. One family
(II1: e ∣ a + b, n ≡ −e mod 4ab) is a Type II congruence test (`witOK`); the other six are
checked here by `famLinOK`:

| kind | family | parameters | congruences on n | Type I / II parameters |
|---|---|---|---|---|
| 5  | I1  | a, d, f | 4adf ∣ (4a²d + 1)·n + f | (a, t, (n + f)/(4ad), d), t = ((4a²d + 1)n + f)/(4adf) |
| 6  | I2  | a, c, f | 4ac ∣ n + f, f ∣ a·n + c | (a, (an + c)/f, c, (n + f)/(4ac)) |
| 7  | I3  | c, d, f | 4cd ∣ n + f, 4cdf ∣ n² + f·n + 4c²d | ((n + f)/(4cd), (n² + fn + 4c²d)/(4cdf), c, d) |
| 8  | I4  | a, b, e | e ∣ a + b, 4ab ∣ e·n + 1 | (a, b, (a + b)/e, (en + 1)/(4ab)) |
| 9  | II2 | a, d, f | 4ad ∣ f + 1, f ∣ C·n + a, C = (f + 1)/(4ad) | (a, (Cn + a)/f, C, d) |
| 10 | II3 | a, d, e | 4ade ∣ n + 4a²d + e = 4ade·m, a < e·m | (a, e·m − a, m, d) |

Type I gives 4/n = 1/(abdn) + 1/(acd) + 1/(bcd) when n(a + b) + c = 4abcd, and Type II gives
4/n = 1/(abd) + 1/(acdn) + 1/(bcdn) when nc + a + b = 4abcd (`Congruence.lean`). The lemmas
`I1_eq` … `II3_eq` derive that equation from the congruences for a single n, and `linOK`,
`quadOK` check a congruence for every n in a residue class r mod M (coefficient by coefficient
in n = M·q + r). These are the conditions under which Elsholtz and Tao's polynomials have
integer coefficients; the families' parameters, not their polynomials, are the data. A wrong
parameter simply makes the check fail.
-/

/-! ## Congruences on a whole residue class -/

/-- `Q ∣ α·n + β` for every n ≡ r (mod M): Q divides α·M and α·r + β. -/
def linOK (M r α β Q : Nat) : Bool := α * M % Q == 0 && (α * r + β) % Q == 0

theorem linOK_dvd' {M r α β Q : Nat} (h : linOK M r α β Q = true) (k : Nat) :
    Q ∣ α * (M * k + r) + β := by
  simp only [linOK, Bool.and_eq_true, beq_iff_eq] at h
  rw [show α * (M * k + r) + β = α * M * k + (α * r + β) by grind]
  exact Nat.dvd_add (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h.1) (Nat.dvd_mul_right _ _))
    (Nat.dvd_of_mod_eq_zero h.2)

/-- `Q ∣ n² + f·n + K` for every n ≡ r (mod M): Q divides M², (2r + f)·M and r² + f·r + K. -/
def quadOK (M r f K Q : Nat) : Bool :=
  M * M % Q == 0 && (2 * r + f) * M % Q == 0 && (r * r + f * r + K) % Q == 0

theorem quadOK_dvd' {M r f K Q : Nat} (h : quadOK M r f K Q = true) (k : Nat) :
    Q ∣ (M * k + r) * (M * k + r) + f * (M * k + r) + K := by
  simp only [quadOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [show (M * k + r) * (M * k + r) + f * (M * k + r) + K =
      M * M * (k * k) + (2 * r + f) * M * k + (r * r + f * r + K) by grind]
  exact Nat.dvd_add (Nat.dvd_add
    (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_mul_right _ _))
    (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h2) (Nat.dvd_mul_right _ _)))
    (Nat.dvd_of_mod_eq_zero h3)

/-! ## The six families for a single n

Each lemma gives the Type I parameters (with n(a + b) + c = 4abcd) or Type II parameters (with
nc + a + b = 4abcd), all positive. -/

private theorem pos_of_mul_eq {x y z : Nat} (h : x * y = z) (hz : 0 < z) : 0 < y := by
  rcases Nat.eq_zero_or_pos y with h0 | h0
  · subst h0; simp at h; omega
  · exact h0

/-- I1 (a, d, f): if (4a²d + 1)·n + f = 4adf·t, then n(a + t) + c = 4atcd with
4ad·c = n + f. -/
theorem I1_eq {n a d f t : Nat} (hn : 0 < n)
    (h : (4 * a * a * d + 1) * n + f = 4 * a * d * f * t) :
    ∃ c, 0 < t ∧ 0 < c ∧ 4 * a * d * c = n + f ∧ n * (a + t) + c = 4 * a * t * c * d := by
  have hlt : a * n < f * t := by
    have e : 4 * a * d * (f * t) = 4 * a * d * (a * n) + n + f := by grind
    have : 4 * a * d * (a * n) < 4 * a * d * (f * t) := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt hlt
  have h1 : 4 * a * d * (c + 1) = n + f := by grind
  have ht : 0 < t := pos_of_mul_eq h.symm
    (by have : n ≤ (4 * a * a * d + 1) * n := Nat.le_mul_of_pos_left n (by omega); omega)
  exact ⟨c + 1, ht, Nat.succ_pos c, h1, by grind⟩

/-- I2 (a, c, f): n + f = 4ac·D and a·n + c = f·B give n(a + B) + c = 4aBcD. -/
theorem I2_eq {n a c f D B : Nat} (hn : 0 < n) (hc : 0 < c)
    (hD : n + f = 4 * a * c * D) (hB : a * n + c = f * B) :
    0 < B ∧ 0 < D ∧ n * (a + B) + c = 4 * a * B * c * D :=
  ⟨pos_of_mul_eq hB.symm (by omega), pos_of_mul_eq hD.symm (by omega), by grind⟩

/-- I3 (c, d, f): n + f = 4cd·A and n² + f·n + 4c²d = 4cdf·B give n(A + B) + c = 4ABcd. -/
theorem I3_eq {n c d f A B : Nat} (hn : 0 < n) (hc : 0 < c) (hd : 0 < d)
    (hA : n + f = 4 * c * d * A) (hB : n * n + f * n + 4 * c * c * d = 4 * c * d * f * B) :
    0 < A ∧ 0 < B ∧ n * (A + B) + c = 4 * A * B * c * d := by
  have h1 : f * B = n * A + c := by
    have : 4 * c * d * (f * B) = 4 * c * d * (n * A + c) := by grind
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos (by decide) hc) hd) this
  exact ⟨pos_of_mul_eq hA.symm (by omega), pos_of_mul_eq h1 (by omega), by grind⟩

/-- I4 (a, b, e): a + b = e·C and e·n + 1 = 4ab·D give n(a + b) + C = 4abCD. -/
theorem I4_eq {n a b e C D : Nat} (ha : 0 < a)
    (hC : a + b = e * C) (hD : e * n + 1 = 4 * a * b * D) :
    0 < C ∧ 0 < D ∧ n * (a + b) + C = 4 * a * b * C * D :=
  ⟨pos_of_mul_eq hC.symm (by omega), pos_of_mul_eq hD.symm (by omega), by grind⟩

/-- II2 (a, d, f): f + 1 = 4ad·C and C·n + a = f·B give nC + a + B = 4aBCd. -/
theorem II2_eq {n a d f C B : Nat} (ha : 0 < a)
    (hC : f + 1 = 4 * a * d * C) (hB : C * n + a = f * B) :
    0 < B ∧ 0 < C ∧ n * C + a + B = 4 * a * B * C * d :=
  ⟨pos_of_mul_eq hB.symm (by omega), pos_of_mul_eq hC.symm (by omega), by grind⟩

/-- II3 (a, d, e): n + 4a²d + e = 4ade·m and a < e·m give nm + a + B = 4aBmd with
B + a = e·m. -/
theorem II3_eq {n a d e m : Nat} (hn : 0 < n)
    (hm : n + (4 * a * a * d + e) = 4 * a * d * e * m) (hlt : a < e * m) :
    ∃ B, 0 < B ∧ 0 < m ∧ B + a = e * m ∧ n * m + a + B = 4 * a * B * m * d := by
  obtain ⟨B, hB⟩ := Nat.exists_eq_add_of_lt hlt
  exact ⟨B + 1, Nat.succ_pos B, pos_of_mul_eq hm.symm (by omega), by omega, by grind⟩

/-! ## The check -/

/-- The family (kind, p, q, s) for the class r mod M (see the table above). -/
def famLinOK (M r : Nat) (w : Wit) : Bool :=
  let (k, p, q, s) := w
  0 < p && 0 < q && 0 < s &&
  (if k = 5 then linOK M r (4 * p * p * q + 1) s (4 * p * q * s)
   else if k = 6 then linOK M r 1 s (4 * p * q) && linOK M r p q s
   else if k = 7 then linOK M r 1 s (4 * p * q) && quadOK M r s (4 * p * p * q) (4 * p * q * s)
   else if k = 8 then (p + q) % s == 0 && linOK M r s 1 (4 * p * q)
   else if k = 9 then (s + 1) % (4 * p * q) == 0 && linOK M r ((s + 1) / (4 * p * q)) p s
   else if k = 10 then linOK M r 1 (4 * p * p * q + s) (4 * p * q * s) &&
     p < s * ((r + (4 * p * p * q + s)) / (4 * p * q * s))
   else false)

/-- A family that passes `famLinOK` proves `ES n` for every n > 0 in its class r mod M,
n = M·k + r. -/
theorem famLinOK_sound' {M r k : Nat} {w : Wit} (h : famLinOK M r w = true)
    (h0 : 0 < M * k + r) : ES (M * k + r) := by
  obtain ⟨kd, p, q, s⟩ := w
  simp only [famLinOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp, hq⟩, hs⟩, h⟩ := h
  split at h
  · obtain ⟨t, ht⟩ := linOK_dvd' h k
    obtain ⟨c, ht0, hc, -, he⟩ := I1_eq h0 ht
    exact ES_typeI h0 hp ht0 hc hq he
  split at h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨D, hD⟩ := linOK_dvd' h.1 k
    obtain ⟨B, hB⟩ := linOK_dvd' h.2 k
    obtain ⟨hB0, hD0, he⟩ := I2_eq h0 hq (by simpa using hD) hB
    exact ES_typeI h0 hp hB0 hq hD0 he
  split at h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨A, hA⟩ := linOK_dvd' h.1 k
    obtain ⟨B, hB⟩ := quadOK_dvd' h.2 k
    obtain ⟨hA0, hB0, he⟩ := I3_eq h0 hp hq (by simpa using hA) hB
    exact ES_typeI h0 hA0 hB0 hp hq he
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨C, hC⟩ := Nat.dvd_of_mod_eq_zero h.1
    obtain ⟨D, hD⟩ := linOK_dvd' h.2 k
    obtain ⟨hC0, hD0, he⟩ := I4_eq hp hC hD
    exact ES_typeI h0 hp hq hC0 hD0 he
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨B, hB⟩ := linOK_dvd' h.2 k
    obtain ⟨hB0, hC0, he⟩ := II2_eq hp (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.1)).symm hB
    exact ES_typeII h0 hp hB0 hC0 hq he
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hd, hlt⟩ := h
    have hdvd := linOK_dvd' hd k
    simp only [Nat.one_mul] at hdvd
    obtain ⟨B, hB0, hm0, -, he⟩ := II3_eq h0 (Nat.mul_div_cancel' hdvd).symm
      (Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_left _ (Nat.div_le_div_right (by omega))))
    exact ES_typeII h0 hp hB0 hm0 hq he
  · contradiction

/-- `famLinOK_sound'` for n with n mod M = r. -/
theorem famLinOK_sound {M r n : Nat} {w : Wit} (h : famLinOK M r w = true) (hn : n % M = r)
    (h0 : 0 < n) : ES n := by
  have e := Nat.div_add_mod n M
  rw [hn] at e
  rw [← e] at h0 ⊢
  exact famLinOK_sound' h h0
