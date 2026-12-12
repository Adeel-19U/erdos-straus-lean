import ErdosTrackA
import Optimality.Reciprocity

/-!
# A quadratic constraint on every solution for a prime

For an odd prime p and a solution of 4/p = 1/x + 1/y + 1/z, exactly one or exactly two of
x, y, z are divisible by p (Type I and Type II). Let u, v be the other two in Type I, and the
two multiples of p divided by p in Type II. Then −uv is a quadratic non-residue mod p:
`legendreSym p (-(u v)) = -1`. This is the explicit form of Corollary 1.3 of Bright and
Loughran, *Brauer–Manin obstruction for Erdős–Straus surfaces* (Bull. LMS 52 (2020)), and
going back to quadratic conditions of Yamamoto (1965). Every proof of the conjecture for all
primes has to produce such a pair.

The parameter lemmas `es_gcd_split_triple`, `typeI_params` and `typeII_params` are adapted from
xapqrt/erdos-tracka (`ErdosTrackA/OddSquareObstruction.lean`, MIT License, © 2026 Vivaan
(xapqrt)), where they are private; here they also record how y and z are built from the
parameters.
-/

open ErdosTrackA
open scoped NumberTheorySymbols

namespace ErdosStrausOptimality

/-- Elementary GCD triple-splitting lemma: if `x', y', z' > 0` have `gcd(x', y', z') = 1`
and each divides the product of the other two, then `(x', y', z') = (a*b, a*c, b*c)`. -/
theorem es_gcd_split_triple {x' y' z' : ℕ}
    (hx' : 0 < x') (hy' : 0 < y') (_hz' : 0 < z')
    (hcop : Nat.Coprime x' (Nat.gcd y' z'))
    (h1 : x' ∣ y' * z') (h2 : y' ∣ x' * z') (h3 : z' ∣ x' * y') :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      x' = a * b ∧ y' = a * c ∧ z' = b * c := by
  set a := Nat.gcd x' y'
  have ha : 0 < a := Nat.gcd_pos_of_pos_left y' hx'
  obtain ⟨b, hb_eq⟩ := Nat.gcd_dvd_left x' y'
  obtain ⟨c, hc_eq⟩ := Nat.gcd_dvd_right x' y'
  change x' = a * b at hb_eq
  change y' = a * c at hc_eq
  have hb : 0 < b := Nat.pos_of_mul_pos_left (hb_eq ▸ hx')
  have hc : 0 < c := Nat.pos_of_mul_pos_left (hc_eq ▸ hy')
  have hcop_bc : Nat.Coprime b c := by
    have hdiv := Nat.coprime_div_gcd_div_gcd ha (m := x') (n := y')
    have hxb : x' / a = b := by rw [hb_eq, Nat.mul_div_cancel_left _ ha]
    have hyc : y' / a = c := by rw [hc_eq, Nat.mul_div_cancel_left _ ha]
    rwa [hxb, hyc] at hdiv
  have hcop_az : Nat.Coprime a z' := by
    rw [Nat.Coprime]
    have hd1 : Nat.gcd a z' ∣ x' := Nat.dvd_trans (Nat.gcd_dvd_left a z') (Nat.gcd_dvd_left x' y')
    have hd2 : Nat.gcd a z' ∣ Nat.gcd y' z' :=
      Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left a z') (Nat.gcd_dvd_right x' y'))
        (Nat.gcd_dvd_right a z')
    exact Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hd1 hd2)
  have hzdvd : z' ∣ b * c := by
    have hmul : z' ∣ (a * a) * (b * c) := by
      have hxy : x' * y' = (a * a) * (b * c) := by rw [hb_eq, hc_eq]; ring
      rwa [← hxy]
    exact (hcop_az.symm.mul_right hcop_az.symm).dvd_of_dvd_mul_left hmul
  have hbdvd : b ∣ z' := by
    have hmul : a * b ∣ a * (c * z') := by
      have hyz : y' * z' = a * (c * z') := by rw [hc_eq]; ring
      rwa [← hb_eq, ← hyz]
    exact hcop_bc.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left ha hmul)
  have hcdvd : c ∣ z' := by
    have hmul : a * c ∣ a * (b * z') := by
      have hxz : x' * z' = a * (b * z') := by rw [hb_eq]; ring
      rwa [← hc_eq, ← hxz]
    exact hcop_bc.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left ha hmul)
  have hbcdvd : b * c ∣ z' := hcop_bc.mul_dvd_of_dvd_of_dvd hbdvd hcdvd
  exact ⟨a, b, c, ha, hb, hc, hb_eq, hc_eq, Nat.dvd_antisymm hzdvd hbcdvd⟩

/-- Elsholtz–Tao Proposition 2.2 (`\Sigma^I_n`; numbering of arXiv:1107.1010 v4–v6, it is
Proposition 2.1 in v3): every Type I solution for `n > 0` yields positive `(a, b, c, d, e)` with
`4*a*b*d = n*e + 1` (their (2.1)), `c*e = a + b` (2.2), `gcd(n, a*b*d) = 1` and `gcd(n, c) = 1`,
and `(y, z) = (acd, bcd)`. Their extra normalisation (a, b, c without common factor) is not
recorded. -/
theorem typeI_params {n x y z : ℕ} (hn : 0 < n) (h : IsTypeISolution n x y z) :
    ∃ a b c d e : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧
      4 * a * b * d = n * e + 1 ∧ c * e = a + b ∧ Nat.Coprime n (a * b * d) ∧
      Nat.Coprime n c ∧ y = d * (a * c) ∧ z = d * (b * c) := by
  rcases h with ⟨hx, hy, hz, heq, ⟨x₀, rfl⟩, hny, hnz⟩
  have hx₀ : 0 < x₀ := Nat.pos_of_mul_pos_left hx
  have hcore0 : 4 * x₀ * y * z = y * z + n * x₀ * z + n * x₀ * y := by
    apply Nat.eq_of_mul_eq_mul_left hn
    linear_combination heq
  set d := Nat.gcd x₀ (Nat.gcd y z)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hx₀
  obtain ⟨x', hx'_eq⟩ := Nat.gcd_dvd_left x₀ (Nat.gcd y z)
  obtain ⟨y', hy'_eq⟩ := Nat.dvd_trans (Nat.gcd_dvd_right x₀ (Nat.gcd y z)) (Nat.gcd_dvd_left y z)
  obtain ⟨z', hz'_eq⟩ := Nat.dvd_trans (Nat.gcd_dvd_right x₀ (Nat.gcd y z)) (Nat.gcd_dvd_right y z)
  change x₀ = d * x' at hx'_eq
  change y = d * y' at hy'_eq
  change z = d * z' at hz'_eq
  have hx' : 0 < x' := Nat.pos_of_mul_pos_left (hx'_eq ▸ hx₀)
  have hy' : 0 < y' := Nat.pos_of_mul_pos_left (hy'_eq ▸ hy)
  have hz' : 0 < z' := Nat.pos_of_mul_pos_left (hz'_eq ▸ hz)
  have hcop_xyz : Nat.Coprime x' (Nat.gcd y' z') := by
    have hdiv := Nat.coprime_div_gcd_div_gcd hd (m := x₀) (n := Nat.gcd y z)
    have h1 : x₀ / d = x' := by rw [hx'_eq, Nat.mul_div_cancel_left _ hd]
    have hg : d * Nat.gcd y' z' = Nat.gcd y z := by
      rw [← Nat.gcd_mul_left, ← hy'_eq, ← hz'_eq]
    have h2 : Nat.gcd y z / d = Nat.gcd y' z' := by rw [← hg, Nat.mul_div_cancel_left _ hd]
    rwa [h1, h2] at hdiv
  have hny' : Nat.Coprime n y' := hny.coprime_dvd_right ⟨d, by rw [hy'_eq, mul_comm]⟩
  have hnz' : Nat.Coprime n z' := hnz.coprime_dvd_right ⟨d, by rw [hz'_eq, mul_comm]⟩
  have hnd : Nat.Coprime n d := hny.coprime_dvd_right ⟨y', hy'_eq⟩
  have hcore1 : 4 * d * x' * y' * z' = y' * z' + n * x' * y' + n * x' * z' := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd hd)
    have h0 : 4 * (d * x') * (d * y') * (d * z') =
        (d * y') * (d * z') + n * (d * x') * (d * z') + n * (d * x') * (d * y') := by
      rwa [← hx'_eq, ← hy'_eq, ← hz'_eq]
    linear_combination h0
  have hcore1_z : (4 : ℤ) * d * x' * y' * z' = y' * z' + n * x' * y' + n * x' * z' := by
    exact_mod_cast hcore1
  have h1 : x' ∣ y' * z' := by
    have hcm : (x' : ℤ) ∣ (y' : ℤ) * z' := ⟨4 * (d : ℤ) * y' * z' - n * (y' + z'), by linarith⟩
    exact Int.natCast_dvd.mp hcm
  have h2 : y' ∣ x' * z' := by
    have hcm : (y' : ℤ) ∣ (n : ℤ) * (x' * z') := ⟨4 * (d : ℤ) * x' * z' - (z' + n * x'), by linarith⟩
    exact hny'.symm.dvd_of_dvd_mul_left (Int.natCast_dvd.mp hcm)
  have h3 : z' ∣ x' * y' := by
    have hcm : (z' : ℤ) ∣ (n : ℤ) * (x' * y') := ⟨4 * (d : ℤ) * x' * y' - (y' + n * x'), by linarith⟩
    exact hnz'.symm.dvd_of_dvd_mul_left (Int.natCast_dvd.mp hcm)
  obtain ⟨a, b, c, ha, hb, hc, rfl, rfl, rfl⟩ :=
    es_gcd_split_triple hx' hy' hz' hcop_xyz h1 h2 h3
  have habc : 0 < a * b * c := by positivity
  have hcore2 : 4 * a * b * c * d = n * a + n * b + c := by
    apply Nat.eq_of_mul_eq_mul_left habc
    linear_combination hcore1
  have hcore2_z : (4 : ℤ) * a * b * c * d = n * a + n * b + c := by exact_mod_cast hcore2
  have hnc : Nat.Coprime n c := hny'.coprime_dvd_right (Nat.dvd_mul_left c a)
  have hc_dvd : c ∣ a + b := by
    have hcm : (c : ℤ) ∣ (n : ℤ) * (a + b) := ⟨4 * (a : ℤ) * b * d - 1, by linarith⟩
    exact hnc.symm.dvd_of_dvd_mul_left (Int.natCast_dvd.mp hcm)
  obtain ⟨e, he_eq⟩ := hc_dvd
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with rfl | he'
    · simp at he_eq; omega
    · exact he'
  have h4abd : 4 * a * b * d = n * e + 1 := by
    apply Nat.eq_of_mul_eq_mul_left hc
    have hce : c * e = a + b := he_eq.symm
    have hcore2' : c * (4 * a * b * d) = n * (a + b) + c := by linear_combination hcore2
    rw [← hce] at hcore2'
    linear_combination hcore2'
  have hna : Nat.Coprime n a := hny'.coprime_dvd_right (Nat.dvd_mul_right a c)
  have hnb : Nat.Coprime n b := hnz'.coprime_dvd_right (Nat.dvd_mul_right b c)
  exact ⟨a, b, c, d, e, ha, hb, hc, hd, he, h4abd, he_eq.symm,
    (hna.mul_right hnb).mul_right hnd, hnc, hy'_eq, hz'_eq⟩

/-- Elsholtz–Tao Proposition 2.6 (`\Sigma^{II}_n`; numbering of arXiv:1107.1010 v4–v6, it is
Proposition 2.5 in v3): every Type II solution for `n > 0` yields positive `(a, b, c, d, e)` with
`4*a*b*d = n + e` (their (2.13)), `c*e = a + b` (2.14) and `gcd(n, a*b*d) = 1`, and
`(y, z) = (acdn, bcdn)`. Their extra normalisation (a, b, c without common factor) is not
recorded. -/
theorem typeII_params {n x y z : ℕ} (hn : 0 < n) (h : IsTypeIISolution n x y z) :
    ∃ a b c d e : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧
      4 * a * b * d = n + e ∧ c * e = a + b ∧ Nat.Coprime n (a * b * d) ∧
      y = n * (d * (a * c)) ∧ z = n * (d * (b * c)) := by
  rcases h with ⟨hx, hy, hz, heq, hnx, ⟨y₀, rfl⟩, ⟨z₀, rfl⟩⟩
  have hy₀ : 0 < y₀ := Nat.pos_of_mul_pos_left hy
  have hz₀ : 0 < z₀ := Nat.pos_of_mul_pos_left hz
  have hcore0 : 4 * x * y₀ * z₀ = n * y₀ * z₀ + x * z₀ + x * y₀ := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hn hn)
    linear_combination heq
  set d := Nat.gcd x (Nat.gcd y₀ z₀)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hx
  obtain ⟨x', hx'_eq⟩ := Nat.gcd_dvd_left x (Nat.gcd y₀ z₀)
  obtain ⟨y', hy'_eq⟩ := Nat.dvd_trans (Nat.gcd_dvd_right x (Nat.gcd y₀ z₀)) (Nat.gcd_dvd_left y₀ z₀)
  obtain ⟨z', hz'_eq⟩ := Nat.dvd_trans (Nat.gcd_dvd_right x (Nat.gcd y₀ z₀)) (Nat.gcd_dvd_right y₀ z₀)
  change x = d * x' at hx'_eq
  change y₀ = d * y' at hy'_eq
  change z₀ = d * z' at hz'_eq
  have hx' : 0 < x' := Nat.pos_of_mul_pos_left (hx'_eq ▸ hx)
  have hy' : 0 < y' := Nat.pos_of_mul_pos_left (hy'_eq ▸ hy₀)
  have hz' : 0 < z' := Nat.pos_of_mul_pos_left (hz'_eq ▸ hz₀)
  have hcop_xyz : Nat.Coprime x' (Nat.gcd y' z') := by
    have hdiv := Nat.coprime_div_gcd_div_gcd hd (m := x) (n := Nat.gcd y₀ z₀)
    have h1 : x / d = x' := by rw [hx'_eq, Nat.mul_div_cancel_left _ hd]
    have hg : d * Nat.gcd y' z' = Nat.gcd y₀ z₀ := by
      rw [← Nat.gcd_mul_left, ← hy'_eq, ← hz'_eq]
    have h2 : Nat.gcd y₀ z₀ / d = Nat.gcd y' z' := by rw [← hg, Nat.mul_div_cancel_left _ hd]
    rwa [h1, h2] at hdiv
  have hnx' : Nat.Coprime n x' := hnx.coprime_dvd_right ⟨d, by rw [hx'_eq, mul_comm]⟩
  have hnd : Nat.Coprime n d := hnx.coprime_dvd_right ⟨x', hx'_eq⟩
  have hcore1 : 4 * d * x' * y' * z' = n * y' * z' + x' * y' + x' * z' := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd hd)
    have h0 : 4 * (d * x') * (d * y') * (d * z') =
        n * (d * y') * (d * z') + (d * x') * (d * z') + (d * x') * (d * y') := by
      rwa [← hx'_eq, ← hy'_eq, ← hz'_eq]
    linear_combination h0
  have hcore1_z : (4 : ℤ) * d * x' * y' * z' = n * y' * z' + x' * y' + x' * z' := by
    exact_mod_cast hcore1
  have h1 : x' ∣ y' * z' := by
    have hcm : (x' : ℤ) ∣ (n : ℤ) * (y' * z') := ⟨4 * (d : ℤ) * y' * z' - (y' + z'), by linarith⟩
    exact hnx'.symm.dvd_of_dvd_mul_left (Int.natCast_dvd.mp hcm)
  have h2 : y' ∣ x' * z' := by
    have hcm : (y' : ℤ) ∣ (x' : ℤ) * z' := ⟨4 * (d : ℤ) * x' * z' - (n * z' + x'), by linarith⟩
    exact Int.natCast_dvd.mp hcm
  have h3 : z' ∣ x' * y' := by
    have hcm : (z' : ℤ) ∣ (x' : ℤ) * y' := ⟨4 * (d : ℤ) * x' * y' - (n * y' + x'), by linarith⟩
    exact Int.natCast_dvd.mp hcm
  obtain ⟨a, b, c, ha, hb, hc, rfl, rfl, rfl⟩ :=
    es_gcd_split_triple hx' hy' hz' hcop_xyz h1 h2 h3
  have habc : 0 < a * b * c := by positivity
  have hcore2 : 4 * a * b * c * d = n * c + a + b := by
    apply Nat.eq_of_mul_eq_mul_left habc
    linear_combination hcore1
  have hcore2_z : (4 : ℤ) * a * b * c * d = n * c + a + b := by exact_mod_cast hcore2
  have hc_dvd : c ∣ a + b := by
    have hcm : (c : ℤ) ∣ (a : ℤ) + b := ⟨4 * (a : ℤ) * b * d - n, by linarith⟩
    exact Int.natCast_dvd.mp hcm
  obtain ⟨e, he_eq⟩ := hc_dvd
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with rfl | he'
    · simp at he_eq; omega
    · exact he'
  have h4abd : 4 * a * b * d = n + e := by
    apply Nat.eq_of_mul_eq_mul_left hc
    have hce : c * e = a + b := he_eq.symm
    have hcore2' : c * (4 * a * b * d) = c * n + (a + b) := by linear_combination hcore2
    rw [← hce] at hcore2'
    linear_combination hcore2'
  have hna : Nat.Coprime n a := hnx'.coprime_dvd_right (Nat.dvd_mul_right a b)
  have hnb : Nat.Coprime n b := hnx'.coprime_dvd_right (Nat.dvd_mul_left b a)
  exact ⟨a, b, c, d, e, ha, hb, hc, hd, he, h4abd, he_eq.symm,
    (hna.mul_right hnb).mul_right hnd, by rw [hy'_eq], by rw [hz'_eq]⟩



/-! ### Residue bookkeeping -/

theorem mod4_of_mul {p e : ℕ} (h : (p * e) % 4 = 3) :
    (p % 4 = 1 ∧ e % 4 = 3) ∨ (p % 4 = 3 ∧ e % 4 = 1) := by
  rw [Nat.mul_mod] at h
  have hu : p % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hv : e % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize p % 4 = u at *
  generalize e % 4 = v at *
  interval_cases u <;> interval_cases v <;> simp_all

theorem chi8_eq_of_mul {p e : ℕ} (h : (p * e) % 8 = 7) : ZMod.χ₈ p = ZMod.χ₈ e := by
  rw [ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₈_nat_eq_if_mod_eight]
  have h2p : p % 2 = p % 8 % 2 := (Nat.mod_mod_of_dvd p (by norm_num)).symm
  have h2e : e % 2 = e % 8 % 2 := (Nat.mod_mod_of_dvd e (by norm_num)).symm
  rw [Nat.mul_mod] at h
  rw [h2p, h2e]
  have hu : p % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have hv : e % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize p % 8 = u at *
  generalize e % 8 = v at *
  interval_cases u <;> interval_cases v <;> simp_all

theorem chi8_eq_of_add {p e : ℕ} (h : (p + e) % 8 = 0) : ZMod.χ₈ p = ZMod.χ₈ e := by
  rw [ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₈_nat_eq_if_mod_eight]
  have h2p : p % 2 = p % 8 % 2 := (Nat.mod_mod_of_dvd p (by norm_num)).symm
  have h2e : e % 2 = e % 8 % 2 := (Nat.mod_mod_of_dvd e (by norm_num)).symm
  have hpe : (p % 8 + e % 8) % 8 = 0 := by rw [← Nat.add_mod]; exact h
  rw [h2p, h2e]
  have hu : p % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have hv : e % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize p % 8 = u at *
  generalize e % 8 = v at *
  interval_cases u <;> interval_cases v <;> simp_all

theorem ab_mod_e {a b c e : ℕ} (hce : c * e = a + b) :
    ((a * b : ℕ) : ℤ) % e = (-(a : ℤ) ^ 2) % e := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  have hz : (c : ℤ) * e = a + b := by exact_mod_cast hce
  rw [show ((a * b : ℕ) : ℤ) - -(a : ℤ) ^ 2 = (e : ℤ) * (a * c) by push_cast; linear_combination (-(a : ℤ)) * hz]
  exact Int.mul_emod_right _ _

/-! ### Type I and Type II -/

/-- **Type I.** If `p` divides `x` but not `y`, `z`, then `-(y z)` is not a square mod `p`. -/
theorem typeI_constraint {p x y z : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (h : IsTypeISolution p x y z) :
    legendreSym p (-((y * z : ℕ) : ℤ)) = -1 := by
  have hp : p.Prime := Fact.out
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨a, b, c, d, e, ha, hb, hc, hd, he, h4, hce, hcop, hpc, rfl, rfl⟩ := typeI_params hp.pos h
  rw [jacobiSym.legendreSym.to_jacobiSym,
    show d * (a * c) * (d * (b * c)) = a * b * (c * d) ^ 2 by ring]
  set P := p * e with hP
  set A := a * b * d with hA
  have h4' : 4 * A = P + 1 := by rw [hA, hP, ← h4]; ring
  have hPodd : P % 2 = 1 := by omega
  have heodd : Odd e := (Nat.odd_mul.mp (Nat.odd_iff.mpr hPodd)).2
  refine jacobi_params hpodd ha hb heodd (mod4_of_mul (by omega)) ?_ ?_ (ab_mod_e hce) ?_ ?_
  · rintro ⟨t, ht⟩
    apply chi8_eq_of_mul
    have : A = 2 * (t * d) := by rw [hA, ht]; ring
    omega
  · intro Q hQ hQab
    have hQP : (Q : ℤ) ∣ (p : ℤ) * e + 1 := by
      have : (Q : ℕ) ∣ P + 1 := by
        rw [← h4', hA]; exact Dvd.dvd.mul_left (Dvd.dvd.mul_right hQab d) 4
      exact_mod_cast this
    have hcopQ : Nat.Coprime e Q := by
      apply Nat.Coprime.coprime_mul_left (k := p)
      rw [Nat.coprime_comm, Nat.Coprime]
      apply Nat.dvd_one.mp
      have h1 : Nat.gcd Q (p * e) ∣ p * e + 1 :=
        Nat.dvd_trans (Nat.gcd_dvd_left _ _) (by exact_mod_cast hQP)
      exact (Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp h1
    have hgz : Int.gcd (e : ℤ) Q = 1 := by simpa [Int.gcd_natCast_natCast] using hcopQ
    have hY : J(e | Q) ^ 2 = 1 := jacobiSym.sq_one hgz
    have hXY : J(p | Q) * J(e | Q) = ZMod.χ₄ Q := by
      rw [← jacobiSym.mul_left, ← jacobiSym.at_neg_one hQ]
      apply jacobiSym.mod_left'
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
      obtain ⟨t, ht⟩ := hQP
      rw [show (p : ℤ) * e - -1 = Q * t by rw [← ht]; ring]
      exact Int.mul_emod_right _ _
    linear_combination (-J(p | Q)) * hY + J(e | Q) * hXY
  · rw [Nat.Coprime]
    apply Nat.dvd_one.mp
    have h1 : Nat.gcd a e ∣ P + 1 := by
      rw [← h4', hA]
      exact Nat.dvd_trans (Nat.gcd_dvd_left a e) ⟨4 * b * d, by ring⟩
    have h2 : Nat.gcd a e ∣ P := Nat.dvd_trans (Nat.gcd_dvd_right a e) (Dvd.intro_left p rfl)
    exact (Nat.dvd_add_right h2).mp h1
  · have hpd : Nat.Coprime p d := hcop.coprime_dvd_right (Dvd.intro_left (a * b) rfl)
    exact (Nat.Coprime.mul_right hpc hpd).symm


/-- In Type II the parameter `c` is prime to `p`: otherwise `a + b = c e ≥ p e` would make
`4abd ≥ 4(a + b - 1)` exceed `p + e`. -/
theorem typeII_coprime_c {p a b c d e : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (he : 0 < e) (h4 : 4 * a * b * d = p + e) (hce : c * e = a + b) : Nat.Coprime p c := by
  rw [hp.coprime_iff_not_dvd]
  rintro ⟨c', rfl⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hc' : 1 ≤ c' := by
    rcases Nat.eq_zero_or_pos c' with rfl | h
    · simp at hce; omega
    · exact h
  have hab1 : a + b ≤ a * b + 1 := by nlinarith
  have hsum : p * e ≤ a + b := by rw [← hce]; nlinarith
  have hab4 : 4 * (a * b) ≤ 4 * a * b * d := by nlinarith
  nlinarith

/-- **Type II.** If `p` divides `y` and `z` but not `x`, then `-((y/p)(z/p))` is not a square
mod `p`. -/
theorem typeII_constraint {p x y z : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (h : IsTypeIISolution p x y z) :
    legendreSym p (-((y / p * (z / p) : ℕ) : ℤ)) = -1 := by
  have hp : p.Prime := Fact.out
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨a, b, c, d, e, ha, hb, hc, hd, he, h4, hce, hcop, rfl, rfl⟩ := typeII_params hp.pos h
  have hpc : Nat.Coprime p c := typeII_coprime_c hp ha hb hd he h4 hce
  rw [Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel_left _ hp.pos,
    jacobiSym.legendreSym.to_jacobiSym,
    show d * (a * c) * (d * (b * c)) = a * b * (c * d) ^ 2 by ring]
  set A := a * b * d with hA
  have h4' : 4 * A = p + e := by rw [hA, ← h4]; ring
  have hp1 : p % 2 = 1 := Nat.odd_iff.mp hpodd
  have heodd : Odd e := Nat.odd_iff.mpr (by omega)
  refine jacobi_params hpodd ha hb heodd (by omega) ?_ ?_ (ab_mod_e hce) ?_ ?_
  · rintro ⟨t, ht⟩
    apply chi8_eq_of_add
    have : A = 2 * (t * d) := by rw [hA, ht]; ring
    omega
  · intro Q hQ hQab
    have hQP : (Q : ℤ) ∣ (p : ℤ) + e := by
      have : (Q : ℕ) ∣ p + e := by
        rw [← h4', hA]; exact Dvd.dvd.mul_left (Dvd.dvd.mul_right hQab d) 4
      exact_mod_cast this
    rw [jacobiSym.mod_left' (a₂ := -1 * (e : ℤ)), jacobiSym.mul_left, jacobiSym.at_neg_one hQ]
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    obtain ⟨t, ht⟩ := hQP
    rw [show (p : ℤ) - -1 * e = Q * t by rw [← ht]; ring]
    exact Int.mul_emod_right _ _
  · rw [Nat.Coprime]
    apply Nat.dvd_one.mp
    have h1 : Nat.gcd a e ∣ p + e := by
      rw [← h4', hA]
      exact Nat.dvd_trans (Nat.gcd_dvd_left a e) ⟨4 * b * d, by ring⟩
    have h2 : Nat.gcd a e ∣ p := (Nat.dvd_add_left (Nat.gcd_dvd_right a e)).mp h1
    have hpa : Nat.Coprime p a := hcop.coprime_dvd_right ⟨b * d, by ring⟩
    exact hpa ▸ Nat.dvd_gcd h2 (Nat.gcd_dvd_left a e)
  · have hpd : Nat.Coprime p d := hcop.coprime_dvd_right (Dvd.intro_left (a * b) rfl)
    exact (Nat.Coprime.mul_right hpc hpd).symm


/-- **Every solution for an odd prime.** For an odd prime `p` and positive `x, y, z` with
`4/p = 1/x + 1/y + 1/z`, there are two of `x, y, z` (both prime to `p`), or two of them equal to
`p u` and `p v`, such that `-(u v)` is a quadratic non-residue mod `p`. -/
theorem prime_solution_constraint {p x y z : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (heq : 4 * x * y * z = p * (y * z + x * z + x * y)) :
    ∃ u v : ℕ, legendreSym p (-((u * v : ℕ) : ℤ)) = -1 ∧
      ((u = y ∧ v = z) ∨ (u = x ∧ v = z) ∨ (u = x ∧ v = y) ∨
        (p * u = y ∧ p * v = z) ∨ (p * u = x ∧ p * v = z) ∨ (p * u = x ∧ p * v = y)) := by
  have hp : p.Prime := Fact.out
  have hp_not_dvd_4 : ¬ p ∣ 4 := by
    intro h4
    have := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h4)
    rw [Nat.prime_dvd_prime_iff_eq hp Nat.prime_two] at this
    exact hp2 this
  have hpdvd : p ∣ x * y * z := by
    have h4 : p ∣ 4 * (x * y * z) := ⟨y * z + x * z + x * y, by linear_combination heq⟩
    exact (hp.dvd_mul.mp h4).resolve_left hp_not_dvd_4
  have hnot_all : ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z) := by
    rintro ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩⟩
    have hx' : 0 < x' := Nat.pos_of_mul_pos_left hx
    have hy' : 0 < y' := Nat.pos_of_mul_pos_left hy
    have hz' : 0 < z' := Nat.pos_of_mul_pos_left hz
    have hp0 : 0 < p * p * p := by have := hp.pos; positivity
    have hcore : 4 * (x' * y' * z') = y' * z' + x' * z' + x' * y' := by
      apply Nat.eq_of_mul_eq_mul_left hp0
      linear_combination heq
    have h1 : y' * z' ≤ x' * y' * z' := by
      rw [show x' * y' * z' = x' * (y' * z') by ring]; exact Nat.le_mul_of_pos_left _ hx'
    have h2 : x' * z' ≤ x' * y' * z' := by
      rw [show x' * y' * z' = y' * (x' * z') by ring]; exact Nat.le_mul_of_pos_left _ hy'
    have h3 : x' * y' ≤ x' * y' * z' := by
      rw [show x' * y' * z' = z' * (x' * y') by ring]; exact Nat.le_mul_of_pos_left _ hz'
    have hpos : 0 < x' * y' * z' := by positivity
    omega
  have cop : ∀ u, ¬ p ∣ u → Nat.Coprime p u := fun u hu => hp.coprime_iff_not_dvd.mpr hu
  have dv : ∀ u, p ∣ u → p * (u / p) = u := fun u hu => Nat.mul_div_cancel' hu
  by_cases hx_d : p ∣ x <;> by_cases hy_d : p ∣ y <;> by_cases hz_d : p ∣ z
  · exact absurd ⟨hx_d, hy_d, hz_d⟩ hnot_all
  · -- Type II with z prime to p
    refine ⟨x / p, y / p, typeII_constraint hp2 ⟨hz, hx, hy, by linear_combination heq,
      cop z hz_d, hx_d, hy_d⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨dv x hx_d, dv y hy_d⟩))))⟩
  · refine ⟨x / p, z / p, typeII_constraint hp2 ⟨hy, hx, hz, by linear_combination heq,
      cop y hy_d, hx_d, hz_d⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨dv x hx_d, dv z hz_d⟩))))⟩
  · refine ⟨y, z, typeI_constraint hp2 ⟨hx, hy, hz, heq, hx_d, cop y hy_d, cop z hz_d⟩,
      Or.inl ⟨rfl, rfl⟩⟩
  · refine ⟨y / p, z / p, typeII_constraint hp2 ⟨hx, hy, hz, heq, cop x hx_d, hy_d, hz_d⟩,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨dv y hy_d, dv z hz_d⟩)))⟩
  · refine ⟨x, z, typeI_constraint hp2 ⟨hy, hx, hz, by linear_combination heq, hy_d,
      cop x hx_d, cop z hz_d⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · refine ⟨x, y, typeI_constraint hp2 ⟨hz, hx, hy, by linear_combination heq, hz_d,
      cop x hx_d, cop y hy_d⟩, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · exfalso
    rcases hp.dvd_mul.mp hpdvd with hxy | hz'
    · rcases hp.dvd_mul.mp hxy with hx' | hy'
      · exact hx_d hx'
      · exact hy_d hy'
    · exact hz_d hz'

end ErdosStrausOptimality
