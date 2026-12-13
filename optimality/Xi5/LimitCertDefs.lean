import Xi5.Families

/-!
# Easy-direction certificates: definitions and the generic covering theorem (Brief 23)

`notes/limit-set.md` (branch research-notes), Theorem 5.2: for q = 11 (resp. 13) and the number
N = N₁₁ (resp. N₁₃), every unit point ξ with ξ ≡ 1 (mod N) and ξ₁₇ a non-residue mod 17 lies in a
family class, unless ξ₁₇ ≡ 5 or 7 (mod 17) and ξ_q ≡ 1 (mod q).

A certificate entry `⟨u, v, R, F⟩` says: the residue R mod M = 17·q·N with R ≡ 1 (mod N), R ≡ u
(mod 17), R ≡ v (mod q) lies in the family class F, and F's modulus divides M. Every n with the
same three residues is ≡ R (mod M) (Chinese remainder theorem), hence lies in F too, because
membership depends only on n mod F.modulus (`Fam.mem_iff_of_modEq`).

The statements are about natural numbers n. Since the class F is determined modulo M, this is the
statement about profinite points: a point ξ lies in the class of F exactly when its residue mod M
does, and every residue mod M is represented by an integer.
-/

namespace Xi5

namespace Fam

/-- Membership in a family class is decidable (so finite certificates are checked by `decide`). -/
instance decMem : (F : Fam) → (n : ℕ) → Decidable (F.Mem n)
  | I1 a d f, n => inferInstanceAs (Decidable (4 * a * d ∣ n + f ∧ f ∣ 4 * a ^ 2 * d + 1))
  | I2 a c f, n => inferInstanceAs
      (Decidable (4 * a * c ∣ n + f ∧ f ∣ a * n + c ∧ Nat.Coprime f (4 * a * c)))
  | I3 c d f, n => inferInstanceAs
      (Decidable (4 * c * d ∣ n + f ∧ f ∣ n ^ 2 + 4 * c ^ 2 * d ∧ Nat.Coprime f (4 * c * d)))
  | I4 a b e, n => inferInstanceAs
      (Decidable (4 * a * b ∣ e * n + 1 ∧ e ∣ a + b ∧ Nat.Coprime e (4 * a * b)))
  | II1 a b e, n => inferInstanceAs
      (Decidable (4 * a * b ∣ n + e ∧ e ∣ a + b ∧ Nat.Coprime e (4 * a * b)))
  | II2 a d f, n => inferInstanceAs (Decidable (4 * a * d ∣ f + 1 ∧ f ∣ n + 4 * a ^ 2 * d))
  | II3 a d e, n => inferInstanceAs
      (Decidable (4 * a * d * e ∣ n + 4 * a ^ 2 * d + e ∧ Nat.Coprime (4 * a * d) e))

instance decPos : (F : Fam) → Decidable F.Pos
  | I1 a b c | I2 a b c | I3 a b c | I4 a b c | II1 a b c | II2 a b c | II3 a b c =>
    inferInstanceAs (Decidable (0 < a ∧ 0 < b ∧ 0 < c))

/-- Membership in a family class depends only on n modulo the class's modulus. -/
theorem mem_iff_of_modEq {F : Fam} {n r : ℕ} (h : n ≡ r [MOD F.modulus]) : F.Mem n ↔ F.Mem r := by
  cases F with
  | I1 a d f =>
    simp only [modulus] at h
    simp only [Mem]
    rw [(h.add_right f).dvd_iff dvd_rfl]
  | I2 a c f =>
    simp only [modulus] at h
    simp only [Mem]
    have h1 : n ≡ r [MOD 4 * a * c] := h.of_dvd ⟨f, rfl⟩
    have h2 : n ≡ r [MOD f] := h.of_dvd ⟨4 * a * c, by ring⟩
    rw [(h1.add_right f).dvd_iff dvd_rfl, ((h2.mul_left a).add_right c).dvd_iff dvd_rfl]
  | I3 c d f =>
    simp only [modulus] at h
    simp only [Mem]
    have h1 : n ≡ r [MOD 4 * c * d] := h.of_dvd ⟨f, rfl⟩
    have h2 : n ≡ r [MOD f] := h.of_dvd ⟨4 * c * d, by ring⟩
    rw [(h1.add_right f).dvd_iff dvd_rfl, ((h2.pow 2).add_right _).dvd_iff dvd_rfl]
  | I4 a b e =>
    simp only [modulus] at h
    simp only [Mem]
    rw [((h.mul_left e).add_right 1).dvd_iff dvd_rfl]
  | II1 a b e =>
    simp only [modulus] at h
    simp only [Mem]
    rw [(h.add_right e).dvd_iff dvd_rfl]
  | II2 a d f =>
    simp only [modulus] at h
    simp only [Mem]
    rw [(h.add_right _).dvd_iff dvd_rfl]
  | II3 a d e =>
    simp only [modulus] at h
    simp only [Mem]
    rw [((h.add_right (4 * a ^ 2 * d)).add_right e).dvd_iff dvd_rfl]

end Fam

namespace LimitCert

/-- A certificate entry: the pair (u at 17, v at q), the residue R mod 17·q·N that is u at 17, v at
q and 1 modulo N, and the family class F that contains it. -/
structure Entry where
  u : ℕ
  v : ℕ
  R : ℕ
  F : Fam

/-- The checks for one entry (q, N fixed): R has the stated residues, F is a genuine family class
(positive parameters) containing R, and F's modulus divides 17·q·N. -/
def Entry.ok (q N : ℕ) (e : Entry) : Bool :=
  e.R % N == 1 % N && e.R % 17 == e.u && e.R % q == e.v && 17 * q * N % e.F.modulus == 0 &&
    decide e.F.Pos && decide (e.F.Mem e.R)

/-- The excluded pairs of Theorem 5.2: u ≡ 5, 7 at 17 and v ≡ 1 at q. -/
def excluded (u v : ℕ) : Bool := (u == 5 || u == 7) && v == 1

/-- u is a non-residue mod 17 (u < 17). -/
def nonres17 (u : ℕ) : Bool := (List.range 17).all fun x => x * x % 17 != u

/-- Every pair (u, v) with u a non-residue mod 17, v a unit mod q, not excluded, has an entry. -/
def covers (q : ℕ) (cert : List Entry) : Bool :=
  (List.range 17).all fun u => (List.range q).all fun v =>
    !(nonres17 u && v != 0 && !excluded u v) || cert.any fun e => e.u == u && e.v == v

theorem nonres17_of {n : ℕ} (h : ∀ x : ℕ, x ^ 2 % 17 ≠ n % 17) : nonres17 (n % 17) = true := by
  simp only [nonres17, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq]
  intro x _
  have := h x
  rwa [pow_two] at this

/-- The generic covering theorem: if every entry checks out and the entries cover every pair, then
every n ≡ 1 (mod N) whose residue at 17 is a non-residue and whose residue at q is a unit lies in a
family class of the certificate with modulus dividing 17·q·N, unless the pair is excluded. -/
theorem mem_of_cert {q N : ℕ} {cert : List Entry} (hq : Nat.Coprime 17 q)
    (hN : Nat.Coprime (17 * q) N) (hok : cert.all (Entry.ok q N) = true)
    (hcov : covers q cert = true) (n : ℕ) (hn : n ≡ 1 [MOD N])
    (h17 : ∀ x : ℕ, x ^ 2 % 17 ≠ n % 17) (hqn : n % q ≠ 0)
    (hex : ¬ ((n % 17 = 5 ∨ n % 17 = 7) ∧ n % q = 1)) :
    ∃ F : Fam, F.Pos ∧ F.Mem n ∧ F.modulus ∣ 17 * q * N := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
  have hnr := nonres17_of h17
  simp only [covers, List.all_eq_true, List.mem_range] at hcov
  have hc := hcov (n % 17) (Nat.mod_lt _ (by norm_num)) (n % q) (Nat.mod_lt _ hq0)
  have hexB : excluded (n % 17) (n % q) = false := by
    rw [Bool.eq_false_iff]; intro h; apply hex
    simpa [excluded] using h
  have hv : (n % q != 0) = true := by simpa using hqn
  rw [hnr, hexB, hv] at hc
  simp only [Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_or, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨e, he, hu, hvq⟩ := hc
  have hoke := List.all_eq_true.mp hok e he
  simp only [Entry.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hoke
  obtain ⟨⟨⟨⟨⟨hRN, hR17⟩, hRq⟩, hdvd⟩, hpos⟩, hmem⟩ := hoke
  have m17 : n ≡ e.R [MOD 17] := by
    show n % 17 = e.R % 17; rw [hR17, hu]
  have mq : n ≡ e.R [MOD q] := by
    show n % q = e.R % q; rw [hRq, hvq]
  have mN : n ≡ e.R [MOD N] := hn.trans hRN.symm
  have m17q : n ≡ e.R [MOD 17 * q] := (Nat.modEq_and_modEq_iff_modEq_mul hq).mp ⟨m17, mq⟩
  have mall : n ≡ e.R [MOD 17 * q * N] := (Nat.modEq_and_modEq_iff_modEq_mul hN).mp ⟨m17q, mN⟩
  have hd : e.F.modulus ∣ 17 * q * N := Nat.dvd_of_mod_eq_zero hdvd
  exact ⟨e.F, hpos, (Fam.mem_iff_of_modEq (mall.of_dvd hd)).mpr hmem, hd⟩

/-! ### Single-prime certificates (Brief 23 + 28: Theorem 5.3, U₁₁ = U₁₃ = ∅)

An entry `⟨u, R, F⟩` for a prime p and a number N coprime to p says: the residue R mod p·N with
R ≡ 1 (mod N) and R ≡ u (mod p) lies in the family class F, and F's modulus divides p·N. -/

/-- A single-prime certificate entry: u at p, the residue R mod p·N that is u at p and 1 modulo N,
and the family class F that contains it. -/
structure Entry1 where
  u : ℕ
  R : ℕ
  F : Fam

/-- The checks for one single-prime entry (p, N fixed). -/
def Entry1.ok (p N : ℕ) (e : Entry1) : Bool :=
  e.R % N == 1 % N && e.R % p == e.u && p * N % e.F.modulus == 0 &&
    decide e.F.Pos && decide (e.F.Mem e.R)

/-- u is a non-residue mod p (u < p): no x < p has x² ≡ u. -/
def nonres (p u : ℕ) : Bool := (List.range p).all fun x => x * x % p != u

/-- Every non-residue u mod p has an entry. -/
def covers1 (p : ℕ) (cert : List Entry1) : Bool :=
  (List.range p).all fun u => !nonres p u || cert.any fun e => e.u == u

theorem nonres_of {p n : ℕ} (h : ∀ x : ℕ, x ^ 2 % p ≠ n % p) : nonres p (n % p) = true := by
  simp only [nonres, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq]
  intro x _
  have := h x
  rwa [pow_two] at this

/-- The generic single-prime covering theorem: if every entry checks out and the entries cover
every non-residue mod p, then every n ≡ 1 (mod N) that is a non-residue at p lies in a family class
of the certificate with modulus dividing p·N. -/
theorem mem_of_cert1 {p N : ℕ} {cert : List Entry1} (hp : 0 < p) (hN : Nat.Coprime p N)
    (hok : cert.all (Entry1.ok p N) = true) (hcov : covers1 p cert = true) (n : ℕ)
    (hn : n ≡ 1 [MOD N]) (hnr : ∀ x : ℕ, x ^ 2 % p ≠ n % p) :
    ∃ F : Fam, F.Pos ∧ F.Mem n ∧ F.modulus ∣ p * N := by
  have hr := nonres_of hnr
  simp only [covers1, List.all_eq_true, List.mem_range] at hcov
  have hc := hcov (n % p) (Nat.mod_lt _ hp)
  rw [hr] at hc
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
  obtain ⟨e, he, hu⟩ := hc
  have hoke := List.all_eq_true.mp hok e he
  simp only [Entry1.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hoke
  obtain ⟨⟨⟨⟨hRN, hRp⟩, hdvd⟩, hpos⟩, hmem⟩ := hoke
  have mp : n ≡ e.R [MOD p] := by
    show n % p = e.R % p; rw [hRp, hu]
  have mN : n ≡ e.R [MOD N] := hn.trans hRN.symm
  have mall : n ≡ e.R [MOD p * N] := (Nat.modEq_and_modEq_iff_modEq_mul hN).mp ⟨mp, mN⟩
  have hd : e.F.modulus ∣ p * N := Nat.dvd_of_mod_eq_zero hdvd
  exact ⟨e.F, hpos, (Fam.mem_iff_of_modEq (mall.of_dvd hd)).mpr hmem, hd⟩

end LimitCert

end Xi5
