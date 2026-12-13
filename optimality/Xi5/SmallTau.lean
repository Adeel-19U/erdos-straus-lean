import Xi5.ZListsTable

/-!
# τ ≤ 13 by name, as corollaries of the τ ≤ 100 table (Brief 72)

Briefs 36 and 39 proved the named τ ≤ 13 results with one finite check per τ (`starZCheck`,
`exCheck`, `divCheck` in `Xi5/ThreeFiveHard.lean`, `Xi5/HardResidues.lean`). Brief 58's table
(`Xi5/ZListsTable.lean`) checks every τ ≤ 100 with exact lists, so the named results are now short
corollaries of `zlists_tauOKG`: same names, same statements, no per-τ check. The only new check is
`zExc_small` (the table's exceptional lists for τ ≤ 13, read off by `decide +kernel`).

About the covering method only (witness classes); nothing here says that any n fails to have a
solution.
-/

namespace Xi5

/-- The exceptional lists of brief 58's table for τ ≤ 13. -/
theorem zExc_small : zExc 1 = [2] ∧ zExc 3 = [2, 3, 5, 7] ∧ zExc 4 = [2] ∧
    zExc 5 = [2, 3, 5, 7] ∧ zExc 6 = [2, 3, 7, 13] ∧ zExc 7 = [2, 5, 7, 11, 23] ∧
    zExc 8 = [2, 3, 5, 11, 19] ∧ zExc 9 = [2, 3] ∧ zExc 10 = [2, 5, 7, 11, 17, 23] ∧
    zExc 11 = [2, 3, 11, 13, 17, 23, 47] ∧ zExc 12 = [2, 3, 5, 7, 17, 19] ∧
    zExc 13 = [2, 5, 7, 13] := by decide +kernel

/-! ## The `TauOKG` package for each τ ≤ 13 (from the table) -/

theorem tauOKZ3 {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) : TauOKG 3 ℓ (zZs 3) (zExc 3) :=
  zlists_tauOKG (by norm_num) (by norm_num) hℓ (by rw [zExc_small.2.1]; simp; omega)
theorem tauOKZ5 {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) : TauOKG 5 ℓ (zZs 5) (zExc 5) :=
  zlists_tauOKG (by norm_num) (by norm_num) hℓ (by rw [zExc_small.2.2.2.1]; simp; omega)
theorem tauOKZ13 {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (h5 : ℓ ≠ 5) (h7 : ℓ ≠ 7) (h13 : ℓ ≠ 13) :
    TauOKG 13 ℓ (zZs 13) (zExc 13) :=
  zlists_tauOKG (by norm_num) (by norm_num) hℓ (by rw [zExc_small.2.2.2.2.2.2.2.2.2.2.2]; simp [*])
theorem tauOKZ1 {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2]) : TauOKG 1 ℓ (zZs 1) (zExc 1) :=
  zlists_tauOKG (by norm_num) (by norm_num) hℓ (by rw [zExc_small.1]; exact hE)
theorem tauOKZ4 {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2]) : TauOKG 4 ℓ (zZs 4) (zExc 4) :=
  zlists_tauOKG (by norm_num) (by norm_num) hℓ (by rw [zExc_small.2.2.1]; exact hE)
theorem tauOKZ6 {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 3, 7, 13]) : TauOKG 6 ℓ (zZs 6) (zExc 6) :=
  zlists_tauOKG (by norm_num) (by norm_num) hℓ (by rw [zExc_small.2.2.2.2.1]; exact hE)
theorem tauOKZ7 {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 5, 7, 11, 23]) : TauOKG 7 ℓ (zZs 7) (zExc 7) :=
  zlists_tauOKG (by norm_num) (by norm_num) hℓ (by rw [zExc_small.2.2.2.2.2.1]; exact hE)
theorem tauOKZ8 {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 3, 5, 11, 19]) : TauOKG 8 ℓ (zZs 8) (zExc 8) :=
  zlists_tauOKG (by norm_num) (by norm_num) hℓ (by rw [zExc_small.2.2.2.2.2.2.1]; exact hE)
theorem tauOKZ9 {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 3]) : TauOKG 9 ℓ (zZs 9) (zExc 9) :=
  zlists_tauOKG (by norm_num) (by norm_num) hℓ (by rw [zExc_small.2.2.2.2.2.2.2.1]; exact hE)
theorem tauOKZ10 {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 5, 7, 11, 17, 23]) : TauOKG 10 ℓ (zZs 10) (zExc 10) :=
  zlists_tauOKG (by norm_num) (by norm_num) hℓ (by rw [zExc_small.2.2.2.2.2.2.2.2.1]; exact hE)
theorem tauOKZ11 {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 3, 11, 13, 17, 23, 47]) : TauOKG 11 ℓ (zZs 11) (zExc 11) :=
  zlists_tauOKG (by norm_num) (by norm_num) hℓ (by rw [zExc_small.2.2.2.2.2.2.2.2.2.1]; exact hE)
theorem tauOKZ12 {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 3, 5, 7, 17, 19]) : TauOKG 12 ℓ (zZs 12) (zExc 12) :=
  zlists_tauOKG (by norm_num) (by norm_num) hℓ (by rw [zExc_small.2.2.2.2.2.2.2.2.2.2.1]; exact hE)

/-! ## The named results (statements unchanged from briefs 36, 37, 39) -/

theorem three_not_in_abL {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) (F : Fam) (hF : F.Pos)
    (hab : F.IsABL ℓ) (n : ℕ) (hn : AgreesL ℓ 3 F.modulus n) : ¬ F.Mem n :=
  tauG_not_in_abL (tauOKZ3 hℓ h11) F hF hab n hn

theorem three_inv_not_in_abL {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) (F : Fam) (hF : F.Pos)
    (hab : F.IsABL ℓ) (n : ℕ) (hn : AgreesInvL ℓ 3 F.modulus n) : ¬ F.Mem n :=
  tauG_inv_not_in_abL (tauOKZ3 hℓ h11) F hF hab n hn

theorem three_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) {M n : ℕ} (hM : 0 < M)
    (hn : AgreesL ℓ 3 M n) (w : Wit) : witOK (n % M) M w = false :=
  tauG_not_in_witness (tauOKZ3 hℓ h11) hM hn w

theorem three_inv_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) {M n : ℕ} (hM : 0 < M)
    (hn : AgreesInvL ℓ 3 M n) (w : Wit) : witOK (n % M) M w = false :=
  tauG_inv_not_in_witness (tauOKZ3 hℓ h11) hM hn w

theorem five_not_in_abL {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) (F : Fam) (hF : F.Pos)
    (hab : F.IsABL ℓ) (n : ℕ) (hn : AgreesL ℓ 5 F.modulus n) : ¬ F.Mem n :=
  tauG_not_in_abL (tauOKZ5 hℓ h11) F hF hab n hn

theorem five_inv_not_in_abL {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) (F : Fam) (hF : F.Pos)
    (hab : F.IsABL ℓ) (n : ℕ) (hn : AgreesInvL ℓ 5 F.modulus n) : ¬ F.Mem n :=
  tauG_inv_not_in_abL (tauOKZ5 hℓ h11) F hF hab n hn

theorem five_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) {M n : ℕ} (hM : 0 < M)
    (hn : AgreesL ℓ 5 M n) (w : Wit) : witOK (n % M) M w = false :=
  tauG_not_in_witness (tauOKZ5 hℓ h11) hM hn w

theorem five_inv_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) {M n : ℕ} (hM : 0 < M)
    (hn : AgreesInvL ℓ 5 M n) (w : Wit) : witOK (n % M) M w = false :=
  tauG_inv_not_in_witness (tauOKZ5 hℓ h11) hM hn w

theorem thirteen_not_in_abL {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (h5 : ℓ ≠ 5) (h7 : ℓ ≠ 7)
    (h13 : ℓ ≠ 13) (F : Fam) (hF : F.Pos) (hab : F.IsABL ℓ) (n : ℕ)
    (hn : AgreesL ℓ 13 F.modulus n) : ¬ F.Mem n :=
  tauG_not_in_abL (tauOKZ13 hℓ h2 h5 h7 h13) F hF hab n hn

theorem thirteen_inv_not_in_abL {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (h5 : ℓ ≠ 5) (h7 : ℓ ≠ 7)
    (h13 : ℓ ≠ 13) (F : Fam) (hF : F.Pos) (hab : F.IsABL ℓ) (n : ℕ)
    (hn : AgreesInvL ℓ 13 F.modulus n) : ¬ F.Mem n :=
  tauG_inv_not_in_abL (tauOKZ13 hℓ h2 h5 h7 h13) F hF hab n hn

theorem thirteen_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (h5 : ℓ ≠ 5) (h7 : ℓ ≠ 7)
    (h13 : ℓ ≠ 13) {M n : ℕ} (hM : 0 < M) (hn : AgreesL ℓ 13 M n) (w : Wit) :
    witOK (n % M) M w = false :=
  tauG_not_in_witness (tauOKZ13 hℓ h2 h5 h7 h13) hM hn w

theorem thirteen_inv_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (h5 : ℓ ≠ 5)
    (h7 : ℓ ≠ 7) (h13 : ℓ ≠ 13) {M n : ℕ} (hM : 0 < M) (hn : AgreesInvL ℓ 13 M n) (w : Wit) :
    witOK (n % M) M w = false :=
  tauG_inv_not_in_witness (tauOKZ13 hℓ h2 h5 h7 h13) hM hn w

theorem noWitnessAt_three {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) : NoWitnessAt ℓ 3 :=
  (tauOKZ3 hℓ h11).noWitnessAt

theorem noWitnessAtInv_three {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) : NoWitnessAtInv ℓ 3 :=
  (tauOKZ3 hℓ h11).noWitnessAtInv

theorem noWitnessAt_five {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) : NoWitnessAt ℓ 5 :=
  (tauOKZ5 hℓ h11).noWitnessAt

theorem noWitnessAtInv_five {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) : NoWitnessAtInv ℓ 5 :=
  (tauOKZ5 hℓ h11).noWitnessAtInv

theorem noWitnessAt_thirteen {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (h5 : ℓ ≠ 5) (h7 : ℓ ≠ 7)
    (h13 : ℓ ≠ 13) : NoWitnessAt ℓ 13 :=
  (tauOKZ13 hℓ h2 h5 h7 h13).noWitnessAt

theorem noWitnessAtInv_thirteen {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (h5 : ℓ ≠ 5) (h7 : ℓ ≠ 7)
    (h13 : ℓ ≠ 13) : NoWitnessAtInv ℓ 13 :=
  (tauOKZ13 hℓ h2 h5 h7 h13).noWitnessAtInv

theorem three_infinite_primes_no_small_witness {ℓ Q : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ)
    (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ 3 [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  (tauOKZ3 hℓ h11).infinite_primes hQ hQℓ X

theorem three_infinite_primes_no_small_witness_modulus {ℓ Q : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ)
    (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ 3 [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, witOK (p % M) M w = true → X < w.modulus}.Infinite :=
  (tauOKZ3 hℓ h11).infinite_primes_modulus hQ hQℓ X

theorem three_infinite_primes_no_small_witness' {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ 3 [MOD ℓ] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  (tauOKZ3 hℓ h11).infinite_primes' X

theorem three_inv_infinite_primes_no_small_witness {ℓ Q : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ)
    (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ 3 * p ≡ 1 [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  (tauOKZ3 hℓ h11).infinite_primes_inv hQ hQℓ X

theorem five_infinite_primes_no_small_witness {ℓ Q : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ)
    (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ 5 [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  (tauOKZ5 hℓ h11).infinite_primes hQ hQℓ X

theorem five_infinite_primes_no_small_witness_modulus {ℓ Q : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ)
    (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ 5 [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, witOK (p % M) M w = true → X < w.modulus}.Infinite :=
  (tauOKZ5 hℓ h11).infinite_primes_modulus hQ hQℓ X

theorem five_infinite_primes_no_small_witness' {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ 5 [MOD ℓ] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  (tauOKZ5 hℓ h11).infinite_primes' X

theorem five_inv_infinite_primes_no_small_witness {ℓ Q : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ)
    (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ 5 * p ≡ 1 [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  (tauOKZ5 hℓ h11).infinite_primes_inv hQ hQℓ X

theorem thirteen_infinite_primes_no_small_witness {ℓ Q : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2)
    (h5 : ℓ ≠ 5) (h7 : ℓ ≠ 7) (h13 : ℓ ≠ 13) (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ 13 [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  (tauOKZ13 hℓ h2 h5 h7 h13).infinite_primes hQ hQℓ X

theorem thirteen_infinite_primes_no_small_witness_modulus {ℓ Q : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2)
    (h5 : ℓ ≠ 5) (h7 : ℓ ≠ 7) (h13 : ℓ ≠ 13) (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ 13 [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, witOK (p % M) M w = true → X < w.modulus}.Infinite :=
  (tauOKZ13 hℓ h2 h5 h7 h13).infinite_primes_modulus hQ hQℓ X

theorem thirteen_infinite_primes_no_small_witness' {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2)
    (h5 : ℓ ≠ 5) (h7 : ℓ ≠ 7) (h13 : ℓ ≠ 13) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ 13 [MOD ℓ] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  (tauOKZ13 hℓ h2 h5 h7 h13).infinite_primes' X

theorem thirteen_inv_infinite_primes_no_small_witness {ℓ Q : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2)
    (h5 : ℓ ≠ 5) (h7 : ℓ ≠ 7) (h13 : ℓ ≠ 13) (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ 13 * p ≡ 1 [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  (tauOKZ13 hℓ h2 h5 h7 h13).infinite_primes_inv hQ hQℓ X

theorem one_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2]) {M n : ℕ} (hM : 0 < M)
    (hn : AgreesL ℓ 1 M n) (w : Wit) : witOK (n % M) M w = false :=
  tauG_not_in_witness (tauOKZ1 hℓ hE) hM hn w

theorem one_inv_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2]) {M n : ℕ} (hM : 0 < M)
    (hn : AgreesInvL ℓ 1 M n) (w : Wit) : witOK (n % M) M w = false :=
  tauG_inv_not_in_witness (tauOKZ1 hℓ hE) hM hn w

theorem four_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2]) {M n : ℕ} (hM : 0 < M)
    (hn : AgreesL ℓ 4 M n) (w : Wit) : witOK (n % M) M w = false :=
  tauG_not_in_witness (tauOKZ4 hℓ hE) hM hn w

theorem four_inv_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2]) {M n : ℕ} (hM : 0 < M)
    (hn : AgreesInvL ℓ 4 M n) (w : Wit) : witOK (n % M) M w = false :=
  tauG_inv_not_in_witness (tauOKZ4 hℓ hE) hM hn w

theorem six_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 3, 7, 13]) {M n : ℕ}
    (hM : 0 < M) (hn : AgreesL ℓ 6 M n) (w : Wit) : witOK (n % M) M w = false :=
  tauG_not_in_witness (tauOKZ6 hℓ hE) hM hn w

theorem six_inv_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 3, 7, 13]) {M n : ℕ}
    (hM : 0 < M) (hn : AgreesInvL ℓ 6 M n) (w : Wit) : witOK (n % M) M w = false :=
  tauG_inv_not_in_witness (tauOKZ6 hℓ hE) hM hn w

theorem seven_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 5, 7, 11, 23]) {M n : ℕ}
    (hM : 0 < M) (hn : AgreesL ℓ 7 M n) (w : Wit) : witOK (n % M) M w = false :=
  tauG_not_in_witness (tauOKZ7 hℓ hE) hM hn w

theorem seven_inv_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 5, 7, 11, 23]) {M n : ℕ}
    (hM : 0 < M) (hn : AgreesInvL ℓ 7 M n) (w : Wit) : witOK (n % M) M w = false :=
  tauG_inv_not_in_witness (tauOKZ7 hℓ hE) hM hn w

theorem eight_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 3, 5, 11, 19]) {M n : ℕ}
    (hM : 0 < M) (hn : AgreesL ℓ 8 M n) (w : Wit) : witOK (n % M) M w = false :=
  tauG_not_in_witness (tauOKZ8 hℓ hE) hM hn w

theorem eight_inv_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 3, 5, 11, 19]) {M n : ℕ}
    (hM : 0 < M) (hn : AgreesInvL ℓ 8 M n) (w : Wit) : witOK (n % M) M w = false :=
  tauG_inv_not_in_witness (tauOKZ8 hℓ hE) hM hn w

theorem nine_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 3]) {M n : ℕ}
    (hM : 0 < M) (hn : AgreesL ℓ 9 M n) (w : Wit) : witOK (n % M) M w = false :=
  tauG_not_in_witness (tauOKZ9 hℓ hE) hM hn w

theorem nine_inv_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 3]) {M n : ℕ}
    (hM : 0 < M) (hn : AgreesInvL ℓ 9 M n) (w : Wit) : witOK (n % M) M w = false :=
  tauG_inv_not_in_witness (tauOKZ9 hℓ hE) hM hn w

theorem ten_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 5, 7, 11, 17, 23]) {M n : ℕ}
    (hM : 0 < M) (hn : AgreesL ℓ 10 M n) (w : Wit) : witOK (n % M) M w = false :=
  tauG_not_in_witness (tauOKZ10 hℓ hE) hM hn w

theorem ten_inv_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 5, 7, 11, 17, 23])
    {M n : ℕ} (hM : 0 < M) (hn : AgreesInvL ℓ 10 M n) (w : Wit) :
    witOK (n % M) M w = false :=
  tauG_inv_not_in_witness (tauOKZ10 hℓ hE) hM hn w

theorem eleven_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 3, 11, 13, 17, 23, 47])
    {M n : ℕ} (hM : 0 < M) (hn : AgreesL ℓ 11 M n) (w : Wit) : witOK (n % M) M w = false :=
  tauG_not_in_witness (tauOKZ11 hℓ hE) hM hn w

theorem eleven_inv_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hE : ℓ ∉ [2, 3, 11, 13, 17, 23, 47]) {M n : ℕ} (hM : 0 < M) (hn : AgreesInvL ℓ 11 M n)
    (w : Wit) : witOK (n % M) M w = false :=
  tauG_inv_not_in_witness (tauOKZ11 hℓ hE) hM hn w

theorem twelve_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 3, 5, 7, 17, 19]) {M n : ℕ}
    (hM : 0 < M) (hn : AgreesL ℓ 12 M n) (w : Wit) : witOK (n % M) M w = false :=
  tauG_not_in_witness (tauOKZ12 hℓ hE) hM hn w

theorem twelve_inv_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 3, 5, 7, 17, 19])
    {M n : ℕ} (hM : 0 < M) (hn : AgreesInvL ℓ 12 M n) (w : Wit) :
    witOK (n % M) M w = false :=
  tauG_inv_not_in_witness (tauOKZ12 hℓ hE) hM hn w

end Xi5
