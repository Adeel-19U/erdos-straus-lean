import Xi5.Families

/-!
# Every family class containing ξ(u) at level j gives a core solution

`not_mem_of_good`: if `Good j u` (the checks pass at level j), then no family class whose
modulus has v₁₇ = j contains ξ(u). The proof is one lemma per family; each turns the family's
conditions into one of the shapes of `Xi5/Families.lean`, using only n ≡ τ (mod P) and
n ≡ 1 (mod Q), where P = 17^j and Q are the 17-part and the rest of the modulus.
-/

namespace Xi5

theorem tr {N D x y : ℕ} (h : x ≡ y [MOD N]) (hD : D ∣ N) (hx : D ∣ x) : D ∣ y :=
  (h.dvd_iff hD).mp hx

/-- The common setting of the family lemmas. -/
structure Ctx (j u n Q : ℕ) : Prop where
  good : Good j u
  hQ : ¬ 17 ∣ Q
  hnP : n ≡ u [MOD 17 ^ j]
  hnQ : n ≡ 1 [MOD Q]

section
variable {j u n Q : ℕ}

theorem Ctx.hnτ (c : Ctx j u n Q) : n ≡ u % 17 ^ j [MOD 17 ^ j] :=
  c.hnP.trans (Nat.mod_modEq u _).symm

theorem Ctx.P_pos (_ : Ctx j u n Q) : 0 < 17 ^ j := by positivity

/-- If 17 ∣ f, a factor f of P·Q with f prime to the rest X of the modulus, then P ∣ f. -/
theorem split17 {X f g : ℕ} (h17 : 17 ∣ f) (hcop : Nat.Coprime X f) (hX : X * f = 17 ^ j * g) :
    17 ^ j ∣ f := by
  have h1 : Nat.Coprime 17 X :=
    Nat.Coprime.symm (Nat.Coprime.coprime_dvd_right h17 hcop)
  exact (Nat.Coprime.pow_left j h1).dvd_of_dvd_mul_left ⟨g, by rw [← hX]⟩

theorem fam_II1 (c : Ctx j u n Q) {a b e : ℕ} (ha : 0 < a) (hb : 0 < b) (he : 0 < e)
    (hm : 17 ^ j * Q = 4 * a * b) (h1 : 4 * a * b ∣ n + e) (h2 : e ∣ a + b) : False := by
  obtain ⟨u', ok, hu', hinv, -, hAB, -⟩ := c.good
  have hQe : Q ∣ e + 1 := by
    have := tr (c.hnQ.add_right e) (dvd_refl Q) (dvd_trans ⟨17 ^ j, by rw [← hm]; ring⟩ h1)
    rwa [Nat.add_comm] at this
  have hPe : 17 ^ j ∣ e + u % 17 ^ j := by
    have := tr (c.hnτ.add_right e) (dvd_refl _) (dvd_trans ⟨Q, hm.symm⟩ h1)
    rwa [Nat.add_comm] at this
  exact ab_shape c.P_pos hAB (Nat.mod_lt _ c.P_pos) hinv ha hb he hm.symm hQe hPe h2

theorem fam_I4 (c : Ctx j u n Q) {a b e : ℕ} (ha : 0 < a) (hb : 0 < b) (he : 0 < e)
    (hm : 17 ^ j * Q = 4 * a * b) (h1 : 4 * a * b ∣ e * n + 1) (h2 : e ∣ a + b) : False := by
  obtain ⟨u', ok, hu', hinv, -, -, hAB, -⟩ := c.good
  have hQe : Q ∣ e + 1 := by
    have := tr ((c.hnQ.mul_left e).add_right 1) (dvd_refl Q)
      (dvd_trans ⟨17 ^ j, by rw [← hm]; ring⟩ h1)
    rwa [Nat.mul_one] at this
  have hPe : 17 ^ j ∣ e + u' := by
    have h3 := tr ((c.hnτ.mul_left e).add_right 1) (dvd_refl _) (dvd_trans ⟨Q, hm.symm⟩ h1)
    have h4 : 17 ^ j ∣ 1 + u % 17 ^ j * e := by rwa [Nat.add_comm, Nat.mul_comm] at h3
    have := dvd_swap_inv hinv h4
    rwa [Nat.mul_one] at this
  have hinv' : u' * (u % 17 ^ j) % 17 ^ j = 1 % 17 ^ j := by rwa [Nat.mul_comm]
  exact ab_shape c.P_pos hAB hu' hinv' ha hb he hm.symm hQe hPe h2

theorem fam_I1 (c : Ctx j u n Q) {a d f : ℕ} (ha : 0 < a) (hd : 0 < d) (hf : 0 < f)
    (hm : 17 ^ j * Q = 4 * a * d) (h1 : 4 * a * d ∣ n + f) (h2 : f ∣ 4 * a ^ 2 * d + 1) :
    False := by
  obtain ⟨u', ok, -, hinv, -, -, -, -, -, -, -, -, hAD⟩ := c.good
  have hQf : Q ∣ f + 1 := by
    have := tr (c.hnQ.add_right f) (dvd_refl Q) (dvd_trans ⟨17 ^ j, by rw [← hm]; ring⟩ h1)
    rwa [Nat.add_comm] at this
  have hPf : 17 ^ j ∣ f + u % 17 ^ j := by
    have := tr (c.hnτ.add_right f) (dvd_refl _) (dvd_trans ⟨Q, hm.symm⟩ h1)
    rwa [Nat.add_comm] at this
  exact ad_shape hinv hAD ha hd hf hm.symm c.hQ hQf hPf (by rwa [show 4 * a * a * d = 4 * a ^ 2 * d by ring])

theorem fam_II2 (c : Ctx j u n Q) {a d f : ℕ} (ha : 0 < a) (hd : 0 < d) (hQ0 : 0 < Q)
    (hm : 17 ^ j * Q = f) (h1 : 4 * a * d ∣ f + 1) (h2 : f ∣ n + 4 * a ^ 2 * d) : False := by
  obtain ⟨u', ok, -, hinv, -, -, -, hB, hr1, hr2, -⟩ := c.good
  have e2 : 4 * a ^ 2 * d = 4 * a * a * d := by ring
  rw [e2] at h2
  have hQg : Q ∣ 4 * a * a * d + 1 := by
    have := tr (c.hnQ.add_right _) (dvd_refl Q) (dvd_trans ⟨17 ^ j, by rw [← hm]; ring⟩ h2)
    rwa [Nat.add_comm] at this
  have hP : 17 ^ j ∣ u % 17 ^ j + 4 * a * a * d :=
    tr (c.hnτ.add_right _) (dvd_refl _) (dvd_trans ⟨Q, hm.symm⟩ h2)
  exact b_shape c.P_pos hB hinv hr1 hr2 ha hd hQ0 (by rwa [hm]) hQg hP

theorem fam_I2 (c : Ctx j u n Q) {a b f : ℕ} (ha : 0 < a) (hb : 0 < b) (hf : 0 < f)
    (hm : 17 ^ j * Q = 4 * a * b * f) (h1 : 4 * a * b ∣ n + f) (h2 : f ∣ a * n + b)
    (h3 : Nat.Coprime f (4 * a * b)) : False := by
  obtain ⟨u', ok, -, hinv, -, hAB, -, hB, hr1, hr2, -⟩ := c.good
  rcases coprime_or_dvd17 j f with hcop | h17
  · -- f ∣ Q: type ab with (a, b, f)
    have hfQ : f ∣ Q := hcop.dvd_of_dvd_mul_left ⟨4 * a * b, by rw [hm]; ring⟩
    obtain ⟨Q₁, hQ₁⟩ := hfQ
    have hm1 : 4 * a * b = 17 ^ j * Q₁ := by
      have : f * (4 * a * b) = f * (17 ^ j * Q₁) := by rw [hQ₁] at hm; linarith
      exact Nat.eq_of_mul_eq_mul_left hf this
    have hQ1 : Q₁ ∣ f + 1 := by
      have := tr (D := Q₁) (c.hnQ.add_right f) ⟨f, by rw [hQ₁]; ring⟩
        (dvd_trans ⟨17 ^ j, by rw [hm1]; ring⟩ h1)
      rwa [Nat.add_comm] at this
    have hPf : 17 ^ j ∣ f + u % 17 ^ j := by
      have := tr (c.hnτ.add_right f) (dvd_refl _) (dvd_trans ⟨Q₁, hm1⟩ h1)
      rwa [Nat.add_comm] at this
    have hfab : f ∣ a + b := by
      have := tr (D := f) ((c.hnQ.mul_left a).add_right b) ⟨Q₁, hQ₁⟩ h2
      rwa [Nat.mul_one] at this
    exact ab_shape c.P_pos hAB (Nat.mod_lt _ c.P_pos) hinv ha hb hf hm1 hQ1 hPf hfab
  · -- 17 ∣ f: f = P·g, type B with (a', w) = (b, a)
    have hPf : 17 ^ j ∣ f := split17 h17 h3.symm (by rw [← hm])
    obtain ⟨g, hg⟩ := hPf
    have hQ' : Q = 4 * a * b * g := by
      have : 17 ^ j * Q = 17 ^ j * (4 * a * b * g) := by rw [hm, hg]; ring
      exact Nat.eq_of_mul_eq_mul_left (by positivity) this
    have hg0 : 0 < g := Nat.pos_of_ne_zero (by rintro rfl; rw [Nat.mul_zero] at hg; omega)
    have h4 : 4 * a * b ∣ 17 ^ j * g + 1 := by
      have := tr (D := 4 * a * b) (c.hnQ.add_right f) ⟨g, hQ'⟩ h1
      rwa [Nat.add_comm, hg] at this
    obtain ⟨d, hdd⟩ := h4
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hdd)
    have hgab : g ∣ b + a := by
      have := tr (D := g) ((c.hnQ.mul_left a).add_right b) ⟨4 * a * b, by rw [hQ']; ring⟩
        (dvd_trans ⟨17 ^ j, by rw [hg]; ring⟩ h2)
      rwa [Nat.mul_one, Nat.add_comm] at this
    have hPab : 17 ^ j ∣ a * (u % 17 ^ j) + b :=
      tr ((c.hnτ.mul_left a).add_right b) (dvd_refl _) (dvd_trans ⟨g, hg⟩ h2)
    have hPt : 17 ^ j ∣ u % 17 ^ j + 4 * b * b * d := by
      have e1 : 4 * b * d * (a * (u % 17 ^ j) + b) =
          (u % 17 ^ j + 4 * b * b * d) + 17 ^ j * (g * (u % 17 ^ j)) := by
        have : 4 * b * d * (a * (u % 17 ^ j) + b) =
            (u % 17 ^ j) * (4 * a * b * d) + 4 * b * b * d := by ring
        rw [this, ← hdd]; ring
      have := Dvd.dvd.mul_left hPab (4 * b * d)
      rw [e1] at this
      exact (Nat.dvd_add_left (Dvd.intro _ rfl)).mp this
    exact b_core c.P_pos hB hinv hr1 hr2 (a := b) (d := d) (w := a) (g := g) hb hd0 ha hg0
      (by rw [hdd]; ring) hgab hPt

theorem fam_I3 (c : Ctx j u n Q) {a d f : ℕ} (ha : 0 < a) (hd : 0 < d) (hf : 0 < f)
    (hm : 17 ^ j * Q = 4 * a * d * f) (h1 : 4 * a * d ∣ n + f) (h2 : f ∣ n ^ 2 + 4 * a ^ 2 * d)
    (h3 : Nat.Coprime f (4 * a * d)) : False := by
  obtain ⟨u', ok, -, hinv, hinv2, -, -, hB, -, -, hr3, hr4, hAD⟩ := c.good
  have e2 : 4 * a ^ 2 * d = 4 * a * a * d := by ring
  rw [e2] at h2
  rcases coprime_or_dvd17 j f with hcop | h17
  · -- f ∣ Q: type ad with (a, d, f)
    have hfQ : f ∣ Q := hcop.dvd_of_dvd_mul_left ⟨4 * a * d, by rw [hm]; ring⟩
    obtain ⟨Q₁, hQ₁⟩ := hfQ
    have hm1 : 4 * a * d = 17 ^ j * Q₁ := by
      have : f * (4 * a * d) = f * (17 ^ j * Q₁) := by rw [hQ₁] at hm; linarith
      exact Nat.eq_of_mul_eq_mul_left hf this
    have hQ1 : Q₁ ∣ f + 1 := by
      have := tr (D := Q₁) (c.hnQ.add_right f) ⟨f, by rw [hQ₁]; ring⟩
        (dvd_trans ⟨17 ^ j, by rw [hm1]; ring⟩ h1)
      rwa [Nat.add_comm] at this
    have hPf : 17 ^ j ∣ f + u % 17 ^ j := by
      have := tr (c.hnτ.add_right f) (dvd_refl _) (dvd_trans ⟨Q₁, hm1⟩ h1)
      rwa [Nat.add_comm] at this
    have hf4 : f ∣ 4 * a * a * d + 1 := by
      have := tr (D := f) ((c.hnQ.pow 2).add_right _) ⟨Q₁, hQ₁⟩ h2
      rwa [one_pow, Nat.add_comm] at this
    have hQ1' : ¬ 17 ∣ Q₁ := fun h => c.hQ (hQ₁ ▸ Dvd.dvd.mul_left h f)
    exact ad_shape hinv hAD ha hd hf hm1 hQ1' hQ1 hPf hf4
  · -- 17 ∣ f: f = P·g, type B with target u²
    have hPf : 17 ^ j ∣ f := split17 h17 h3.symm (by rw [← hm])
    obtain ⟨g, hg⟩ := hPf
    have hQ' : Q = 4 * a * d * g := by
      have : 17 ^ j * Q = 17 ^ j * (4 * a * d * g) := by rw [hm, hg]; ring
      exact Nat.eq_of_mul_eq_mul_left (by positivity) this
    have hg0 : 0 < g := Nat.pos_of_ne_zero (by rintro rfl; rw [Nat.mul_zero] at hg; omega)
    have h4 : 4 * a * d ∣ 17 ^ j * g + 1 := by
      have := tr (D := 4 * a * d) (c.hnQ.add_right f) ⟨g, hQ'⟩ h1
      rwa [Nat.add_comm, hg] at this
    have hg4 : g ∣ 4 * a * a * d + 1 := by
      have := tr (D := g) ((c.hnQ.pow 2).add_right _) ⟨4 * a * d, by rw [hQ']; ring⟩
        (dvd_trans ⟨17 ^ j, by rw [hg]; ring⟩ h2)
      rwa [one_pow, Nat.add_comm] at this
    have hPt : 17 ^ j ∣ u * u % 17 ^ j + 4 * a * a * d := by
      have hsq : n ^ 2 ≡ u * u % 17 ^ j [MOD 17 ^ j] :=
        ((c.hnP.pow 2).trans (by rw [sq])).trans (Nat.mod_modEq _ _).symm
      exact tr (hsq.add_right _) (dvd_refl _) (dvd_trans ⟨g, hg⟩ h2)
    exact b_shape c.P_pos hB hinv2 hr3 hr4 ha hd hg0 h4 hg4 hPt

theorem fam_II3 (c : Ctx j u n Q) {a d e : ℕ} (ha : 0 < a) (hd : 0 < d) (he : 0 < e)
    (hm : 17 ^ j * Q = 4 * a * d * e) (h1 : 4 * a * d * e ∣ n + 4 * a ^ 2 * d + e)
    (h3 : Nat.Coprime (4 * a * d) e) : False := by
  obtain ⟨u', ok, -, hinv, -, -, -, hB, hr1, hr2, -, -, hAD⟩ := c.good
  have e2 : 4 * a ^ 2 * d = 4 * a * a * d := by ring
  rw [e2, Nat.add_assoc] at h1
  have h4ad : 4 * a * d ∣ 4 * a * a * d := ⟨a, by ring⟩
  rcases coprime_or_dvd17 j e with hcop | h17
  · -- e ∣ Q: type ad with (a, d, e)
    have heQ : e ∣ Q := hcop.dvd_of_dvd_mul_left ⟨4 * a * d, by rw [hm]; ring⟩
    obtain ⟨Q₁, hQ₁⟩ := heQ
    have hm1 : 4 * a * d = 17 ^ j * Q₁ := by
      have : e * (4 * a * d) = e * (17 ^ j * Q₁) := by rw [hQ₁] at hm; linarith
      exact Nat.eq_of_mul_eq_mul_left he this
    have hQ1 : Q₁ ∣ e + 1 := by
      have h5 := tr (D := Q₁) (c.hnQ.add_right _) ⟨e, by rw [hQ₁]; ring⟩
        (dvd_trans (show Q₁ ∣ 4 * a * d * e from ⟨17 ^ j * e, by rw [hm1]; ring⟩) h1)
      have h6 : Q₁ ∣ 4 * a * a * d := dvd_trans ⟨17 ^ j, by rw [hm1]; ring⟩ h4ad
      rw [show 1 + (4 * a * a * d + e) = 4 * a * a * d + (e + 1) by ring] at h5
      exact (Nat.dvd_add_right h6).mp h5
    have hPe : 17 ^ j ∣ e + u % 17 ^ j := by
      have h5 := tr (c.hnτ.add_right _) (dvd_refl _)
        (dvd_trans (show 17 ^ j ∣ 4 * a * d * e from ⟨Q₁ * e, by rw [hm1]; ring⟩) h1)
      have h6 : 17 ^ j ∣ 4 * a * a * d := dvd_trans ⟨Q₁, hm1⟩ h4ad
      rw [show u % 17 ^ j + (4 * a * a * d + e) = 4 * a * a * d + (e + u % 17 ^ j) by ring] at h5
      exact (Nat.dvd_add_right h6).mp h5
    have he4 : e ∣ 4 * a * a * d + 1 := by
      have h5 := tr (D := e) (c.hnQ.add_right _) ⟨Q₁, hQ₁⟩ (dvd_trans (show e ∣ 4 * a * d * e from ⟨4 * a * d, by ring⟩) h1)
      rw [show 1 + (4 * a * a * d + e) = (4 * a * a * d + 1) + e by ring] at h5
      exact (Nat.dvd_add_left (dvd_refl e)).mp h5
    have hQ1' : ¬ 17 ∣ Q₁ := fun h => c.hQ (hQ₁ ▸ Dvd.dvd.mul_left h e)
    exact ad_shape hinv hAD ha hd he hm1 hQ1' hQ1 hPe he4
  · -- 17 ∣ e: e = P·g, type B
    have hPe : 17 ^ j ∣ e := split17 h17 h3 (by rw [← hm])
    obtain ⟨g, hg⟩ := hPe
    have hQ' : Q = 4 * a * d * g := by
      have : 17 ^ j * Q = 17 ^ j * (4 * a * d * g) := by rw [hm, hg]; ring
      exact Nat.eq_of_mul_eq_mul_left (by positivity) this
    have hg0 : 0 < g := Nat.pos_of_ne_zero (by rintro rfl; rw [Nat.mul_zero] at hg; omega)
    have h4 : 4 * a * d ∣ 17 ^ j * g + 1 := by
      have h5 := tr (D := 4 * a * d) (c.hnQ.add_right _) ⟨g, hQ'⟩ (dvd_trans (show 4 * a * d ∣ 4 * a * d * e from ⟨e, by ring⟩) h1)
      rw [show 1 + (4 * a * a * d + e) = 4 * a * a * d + (e + 1) by ring] at h5
      rw [← hg]; exact (Nat.dvd_add_right h4ad).mp h5
    have hg4 : g ∣ 4 * a * a * d + 1 := by
      have h5 := tr (D := g) (c.hnQ.add_right _) ⟨4 * a * d, by rw [hQ']; ring⟩
        (dvd_trans (show g ∣ 4 * a * d * e from ⟨4 * a * d * 17 ^ j, by rw [hg]; ring⟩) h1)
      rw [show 1 + (4 * a * a * d + e) = (4 * a * a * d + 1) + e by ring] at h5
      exact (Nat.dvd_add_left ⟨17 ^ j, by rw [hg]; ring⟩).mp h5
    have hPt : 17 ^ j ∣ u % 17 ^ j + 4 * a * a * d := by
      have h5 := tr (c.hnτ.add_right _) (dvd_refl _)
        (dvd_trans (show 17 ^ j ∣ 4 * a * d * e from ⟨4 * a * d * g, by rw [hg]; ring⟩) h1)
      rw [← Nat.add_assoc] at h5
      exact (Nat.dvd_add_left ⟨g, hg⟩).mp h5
    exact b_shape c.P_pos hB hinv hr1 hr2 ha hd hg0 h4 hg4 hPt

end

/-- If the checks pass at level j for u, then ξ(u) lies in no family class whose modulus has
v₁₇ = j. -/
theorem not_mem_of_good {j u : ℕ} (hg : Good j u) {F : Fam} (hF : F.Pos)
    (hj : F.modulus.factorization 17 = j) {n : ℕ} (hn : Agrees u F.modulus n) :
    ¬ F.Mem n := by
  have hm := Fam.modulus_pos hF
  have hPQ : 17 ^ j * (F.modulus / 17 ^ j) = F.modulus := by
    rw [← hj]; exact Nat.ordProj_mul_ordCompl_eq_self _ 17
  have hQ : ¬ 17 ∣ F.modulus / 17 ^ j := by rw [← hj]; exact Nat.not_dvd_ordCompl prime17 hm.ne'
  have hQ0 : 0 < F.modulus / 17 ^ j := Nat.pos_of_ne_zero (by
    intro h; rw [h, Nat.mul_zero] at hPQ; omega)
  unfold Agrees at hn
  rw [hj] at hn
  have c : Ctx j u n (F.modulus / 17 ^ j) := ⟨hg, hQ, hn.1, hn.2⟩
  generalize F.modulus / 17 ^ j = Q at c hPQ hQ0
  intro hmem
  cases F with
  | I1 a d f =>
    obtain ⟨ha, hd, hf⟩ := hF; exact fam_I1 c ha hd hf hPQ hmem.1 hmem.2
  | I2 a b f =>
    obtain ⟨ha, hb, hf⟩ := hF; exact fam_I2 c ha hb hf hPQ hmem.1 hmem.2.1 hmem.2.2
  | I3 a d f =>
    obtain ⟨ha, hd, hf⟩ := hF; exact fam_I3 c ha hd hf hPQ hmem.1 hmem.2.1 hmem.2.2
  | I4 a b e =>
    obtain ⟨ha, hb, he⟩ := hF; exact fam_I4 c ha hb he hPQ hmem.1 hmem.2.1
  | II1 a b e =>
    obtain ⟨ha, hb, he⟩ := hF; exact fam_II1 c ha hb he hPQ hmem.1 hmem.2.1
  | II2 a d f =>
    obtain ⟨ha, hd, -⟩ := hF; exact fam_II2 c ha hd hQ0 hPQ hmem.1 hmem.2
  | II3 a d e =>
    obtain ⟨ha, hd, he⟩ := hF; exact fam_II3 c ha hd he hPQ hmem.1 hmem.2

end Xi5
