import Xi5.ThreeFiveHard
import Xi5.PtsToPrimes

/-!
# Every τ ≤ 13 is hard at every prime outside a short list, and its primes (brief 39)

`Xi5/ThreeFiveHard.lean` (brief 36) reduces "ξ_ℓ(τ) lies in no witness class" (τ at the prime ℓ,
1 at every other prime) to two finite checks, for any τ ≤ 13:

* `starZCheck τ Zs`: every solution of (★) 4μk·abc = μa + μc + ab + τbc with μ ∣ a + τc has
  Z = (a + τc)/μ in the list `Zs`;
* `exCheck 128 Zs E`: every prime with a power ℓ^t (t ≥ 1) in `Zs` lies in `E`.

Here both checks are run for every τ = 1, …, 13 (`decide +kernel`), and the lists are shown to be
exact (`star_sols*`: each listed Z occurs). The exceptional list `Exc τ` below contains 2, the
primes dividing τ and the primes with a power in the Z-list; `divCheck` checks the first two.

| τ  | Z-list (exact)                                         | exceptional ℓ              |
|----|--------------------------------------------------------|----------------------------|
| 1  | 2                                                      | 2                          |
| 2  | 3, 5                                                   | 2, 3, 5                    |
| 3  | 2, 5, 7, 10                                            | 2, 3, 5, 7                 |
| 4  | (none)                                                 | 2                          |
| 5  | 2, 3, 6, 7, 8, 12                                      | 2, 3, 5, 7                 |
| 6  | 7, 13, 14, 26                                          | 2, 3, 7, 13                |
| 7  | 2, 5, 10, 11, 15, 18, 22, 23, 30, 44                   | 2, 5, 7, 11, 23            |
| 8  | 3, 5, 11, 19                                           | 2, 3, 5, 11, 19            |
| 9  | 2, 10, 14, 30                                          | 2, 3                       |
| 10 | 7, 11, 17, 21, 23, 33, 63                              | 2, 5, 7, 11, 17, 23        |
| 11 | 2, 3, 6, 12, 13, 14, 15, 17, 23, 26, 34, 47, 58, 69, 102 | 2, 3, 11, 13, 17, 23, 47 |
| 12 | 5, 7, 17, 19                                           | 2, 3, 5, 7, 17, 19         |
| 13 | 2, 5, 7, 8, 10, 14, 15, 18, 20, 28, 30, 40, 56         | 2, 5, 7, 13                |

The same list serves ξ_ℓ(τ) and ξ_ℓ(τ⁻¹) (the reduction `abL_shape` covers both).

**Results.**
* `tauOK_of_checks`: the four checks give `TauOK τ ℓ Zs E` for every prime ℓ ∉ E;
* for τ = 1, 4, 6, 7, 8, 9, 10, 11, 12: `one_not_in_witness`, `one_inv_not_in_witness`, …,
  `twelve_inv_not_in_witness` (τ = 2, 3, 5, 13 are in TwoHard / ThreeFiveHard);
* `TauOK.noWitnessAt`, `TauOK.noWitnessAtInv`, and `TauOK.infinite_primes`,
  `TauOK.infinite_primes_inv` (brief 37's Dirichlet + CRT step for any τ whose checks pass);
* the corollaries of brief 37 for τ = 3, 5, 13: `three_infinite_primes_no_small_witness` (p ≡ 3
  mod ℓ, p ≡ 1 mod Q), its `_modulus` form, the case Q = 1 (`…'`) and the inverse point
  (`three_inv_infinite_primes_no_small_witness`, 3p ≡ 1 mod ℓ); the same for five and thirteen.

"Exceptional" means only that the reduction leaves a (★) solution with Z a power of ℓ (or that ℓ
divides 4τ); it does not show that ξ_ℓ(τ) lies in a witness class. As everywhere in `Xi5`, this is
about the covering method (the size of witnesses), not about the conjecture itself.
-/

namespace Xi5

/-! ## From the checks to `TauOK` -/

/-- Every prime d ≤ 52 dividing 4τ lies in `E` (so a prime ℓ ∉ E divides neither 4 nor τ). -/
def divCheck (τ : ℕ) (E : List ℕ) : Bool :=
  allBelow 53 fun d => !(primeB d) || !(Nat.beq ((4 * τ) % d) 0) || E.contains d

theorem not_dvd_of_divCheck {τ ℓ : ℕ} {E : List ℕ} (h1 : 1 ≤ τ) (h13 : τ ≤ 13)
    (hd : divCheck τ E = true) (hℓ : ℓ.Prime) (hE : ℓ ∉ E) : ¬ ℓ ∣ 4 * τ := by
  intro h
  have hle : ℓ ≤ 4 * τ := Nat.le_of_dvd (by omega) h
  have h2 := allBelow_spec hd ℓ (by omega)
  have hb : Nat.beq ((4 * τ) % ℓ) 0 = true := by
    rw [Nat.mod_eq_zero_of_dvd h]; rfl
  have hEc : E.contains ℓ = false := by simpa using hE
  rw [primeB_of_prime hℓ, hb, hEc] at h2
  simp at h2

/-- **The four checks give `TauOK`** for every prime ℓ outside `E`. -/
theorem tauOK_of_checks {τ ℓ : ℕ} {Zs E : List ℕ} (h1 : 1 ≤ τ) (h13 : τ ≤ 13)
    (hc : starZCheck τ Zs = true) (hb : ∀ Z ∈ Zs, Z < 128) (hx : exCheck 128 Zs E = true)
    (hd : divCheck τ E = true) (hℓ : ℓ.Prime) (hE : ℓ ∉ E) : TauOK τ ℓ Zs E :=
  have hn := not_dvd_of_divCheck h1 h13 hd hℓ hE
  ⟨h13, hc, hb, hx, hℓ, fun h => hn (Dvd.dvd.mul_right h τ),
    fun h => hn (Dvd.dvd.mul_left h 4), hE⟩

/-! ## From `TauOK` to primes (brief 37) -/

theorem TauOK.noWitnessAt {τ ℓ : ℕ} {Zs E : List ℕ} (h : TauOK τ ℓ Zs E) : NoWitnessAt ℓ τ :=
  fun _ _ hM hn w => tau_not_in_witness h hM hn w

theorem TauOK.noWitnessAtInv {τ ℓ : ℕ} {Zs E : List ℕ} (h : TauOK τ ℓ Zs E) :
    NoWitnessAtInv ℓ τ :=
  fun _ _ hM hn w => tau_inv_not_in_witness h hM hn w

/-- **Any τ whose checks pass at ℓ**: for every X and Q > 0 prime to ℓ, infinitely many primes
p ≡ τ (mod ℓ), p ≡ 1 (mod Q) have no witness of modulus ≤ X. -/
theorem TauOK.infinite_primes {τ ℓ : ℕ} {Zs E : List ℕ} (h : TauOK τ ℓ Zs E) {Q : ℕ}
    (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ τ [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  infinite_primes_no_small_witness h.prime h.notτ hQ hQℓ h.noWitnessAt X

theorem TauOK.infinite_primes_modulus {τ ℓ : ℕ} {Zs E : List ℕ} (h : TauOK τ ℓ Zs E) {Q : ℕ}
    (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ τ [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, witOK (p % M) M w = true → X < w.modulus}.Infinite :=
  infinite_primes_no_small_witness_modulus h.prime h.notτ hQ hQℓ h.noWitnessAt X

/-- The same for the inverse point: primes with τp ≡ 1 (mod ℓ). -/
theorem TauOK.infinite_primes_inv {τ ℓ : ℕ} {Zs E : List ℕ} (h : TauOK τ ℓ Zs E) {Q : ℕ}
    (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ τ * p ≡ 1 [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  infinite_primes_no_small_witness_inv h.prime h.notτ hQ hQℓ h.noWitnessAtInv X

/-- The case Q = 1. -/
theorem TauOK.infinite_primes' {τ ℓ : ℕ} {Zs E : List ℕ} (h : TauOK τ ℓ Zs E) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ τ [MOD ℓ] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  (h.infinite_primes one_pos h.prime.not_dvd_one X).mono <| by
    rintro p ⟨hp, h1, -, h3⟩; exact ⟨hp, h1, h3⟩

/-! ## Brief 37's corollaries for τ = 3, 5, 13 -/

theorem noWitnessAt_three {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) : NoWitnessAt ℓ 3 :=
  (tauOK3 hℓ h11).noWitnessAt
theorem noWitnessAtInv_three {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) : NoWitnessAtInv ℓ 3 :=
  (tauOK3 hℓ h11).noWitnessAtInv
theorem noWitnessAt_five {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) : NoWitnessAt ℓ 5 :=
  (tauOK5 hℓ h11).noWitnessAt
theorem noWitnessAtInv_five {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) : NoWitnessAtInv ℓ 5 :=
  (tauOK5 hℓ h11).noWitnessAtInv
theorem noWitnessAt_thirteen {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (h5 : ℓ ≠ 5) (h7 : ℓ ≠ 7)
    (h13 : ℓ ≠ 13) : NoWitnessAt ℓ 13 :=
  (tauOK13 hℓ h2 h5 h7 h13).noWitnessAt
theorem noWitnessAtInv_thirteen {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (h5 : ℓ ≠ 5) (h7 : ℓ ≠ 7)
    (h13 : ℓ ≠ 13) : NoWitnessAtInv ℓ 13 :=
  (tauOK13 hℓ h2 h5 h7 h13).noWitnessAtInv

/-- **For every prime ℓ ≥ 11, every X and every Q > 0 prime to ℓ, infinitely many primes
p ≡ 3 (mod ℓ), p ≡ 1 (mod Q) have no witness of modulus ≤ X.** -/
theorem three_infinite_primes_no_small_witness {ℓ Q : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ)
    (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ 3 [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  (tauOK3 hℓ h11).infinite_primes hQ hQℓ X

theorem three_infinite_primes_no_small_witness_modulus {ℓ Q : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ)
    (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ 3 [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, witOK (p % M) M w = true → X < w.modulus}.Infinite :=
  (tauOK3 hℓ h11).infinite_primes_modulus hQ hQℓ X

/-- **For every prime ℓ ≥ 11 and every X, infinitely many primes p ≡ 3 (mod ℓ) have no witness
of modulus ≤ X.** -/
theorem three_infinite_primes_no_small_witness' {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ 3 [MOD ℓ] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  (tauOK3 hℓ h11).infinite_primes' X

/-- The inverse point: primes p with 3p ≡ 1 (mod ℓ). -/
theorem three_inv_infinite_primes_no_small_witness {ℓ Q : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ)
    (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ 3 * p ≡ 1 [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  (tauOK3 hℓ h11).infinite_primes_inv hQ hQℓ X

/-- **For every prime ℓ ≥ 11, every X and every Q > 0 prime to ℓ, infinitely many primes
p ≡ 5 (mod ℓ), p ≡ 1 (mod Q) have no witness of modulus ≤ X.** -/
theorem five_infinite_primes_no_small_witness {ℓ Q : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ)
    (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ 5 [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  (tauOK5 hℓ h11).infinite_primes hQ hQℓ X

theorem five_infinite_primes_no_small_witness_modulus {ℓ Q : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ)
    (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ 5 [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, witOK (p % M) M w = true → X < w.modulus}.Infinite :=
  (tauOK5 hℓ h11).infinite_primes_modulus hQ hQℓ X

theorem five_infinite_primes_no_small_witness' {ℓ : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ 5 [MOD ℓ] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  (tauOK5 hℓ h11).infinite_primes' X

theorem five_inv_infinite_primes_no_small_witness {ℓ Q : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ)
    (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ 5 * p ≡ 1 [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  (tauOK5 hℓ h11).infinite_primes_inv hQ hQℓ X

/-- **For every prime ℓ ∉ {2, 5, 7, 13} (ℓ = 3 included), every X and every Q > 0 prime to ℓ,
infinitely many primes p ≡ 13 (mod ℓ), p ≡ 1 (mod Q) have no witness of modulus ≤ X.** -/
theorem thirteen_infinite_primes_no_small_witness {ℓ Q : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2)
    (h5 : ℓ ≠ 5) (h7 : ℓ ≠ 7) (h13 : ℓ ≠ 13) (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ 13 [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  (tauOK13 hℓ h2 h5 h7 h13).infinite_primes hQ hQℓ X

theorem thirteen_infinite_primes_no_small_witness_modulus {ℓ Q : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2)
    (h5 : ℓ ≠ 5) (h7 : ℓ ≠ 7) (h13 : ℓ ≠ 13) (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ 13 [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, witOK (p % M) M w = true → X < w.modulus}.Infinite :=
  (tauOK13 hℓ h2 h5 h7 h13).infinite_primes_modulus hQ hQℓ X

theorem thirteen_infinite_primes_no_small_witness' {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2)
    (h5 : ℓ ≠ 5) (h7 : ℓ ≠ 7) (h13 : ℓ ≠ 13) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ 13 [MOD ℓ] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  (tauOK13 hℓ h2 h5 h7 h13).infinite_primes' X

theorem thirteen_inv_infinite_primes_no_small_witness {ℓ Q : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2)
    (h5 : ℓ ≠ 5) (h7 : ℓ ≠ 7) (h13 : ℓ ≠ 13) (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ 13 * p ≡ 1 [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  (tauOK13 hℓ h2 h5 h7 h13).infinite_primes_inv hQ hQℓ X

/-! ## The other τ ≤ 13: Z-lists, exceptional lists, checks -/

def Zs1 : List ℕ := [2]
def Zs4 : List ℕ := []
def Zs6 : List ℕ := [7, 13, 14, 26]
def Zs7 : List ℕ := [2, 5, 10, 11, 15, 18, 22, 23, 30, 44]
def Zs8 : List ℕ := [3, 5, 11, 19]
def Zs9 : List ℕ := [2, 10, 14, 30]
def Zs10 : List ℕ := [7, 11, 17, 21, 23, 33, 63]
def Zs11 : List ℕ := [2, 3, 6, 12, 13, 14, 15, 17, 23, 26, 34, 47, 58, 69, 102]
def Zs12 : List ℕ := [5, 7, 17, 19]

/-- Exceptional primes: 2, the primes dividing τ, the primes with a power in the Z-list. -/
def Exc1 : List ℕ := [2]
def Exc4 : List ℕ := [2]
def Exc6 : List ℕ := [2, 3, 7, 13]
def Exc7 : List ℕ := [2, 5, 7, 11, 23]
def Exc8 : List ℕ := [2, 3, 5, 11, 19]
def Exc9 : List ℕ := [2, 3]
def Exc10 : List ℕ := [2, 5, 7, 11, 17, 23]
def Exc11 : List ℕ := [2, 3, 11, 13, 17, 23, 47]
def Exc12 : List ℕ := [2, 3, 5, 7, 17, 19]

theorem starZCheck1 : starZCheck 1 Zs1 = true := by decide +kernel
theorem starZCheck4 : starZCheck 4 Zs4 = true := by decide +kernel
theorem starZCheck6 : starZCheck 6 Zs6 = true := by decide +kernel
theorem starZCheck7 : starZCheck 7 Zs7 = true := by decide +kernel
theorem starZCheck8 : starZCheck 8 Zs8 = true := by decide +kernel
theorem starZCheck9 : starZCheck 9 Zs9 = true := by decide +kernel
theorem starZCheck10 : starZCheck 10 Zs10 = true := by decide +kernel
theorem starZCheck11 : starZCheck 11 Zs11 = true := by decide +kernel
theorem starZCheck12 : starZCheck 12 Zs12 = true := by decide +kernel

theorem exCheck1 : exCheck 128 Zs1 Exc1 = true := by decide +kernel
theorem exCheck4 : exCheck 128 Zs4 Exc4 = true := by decide +kernel
theorem exCheck6 : exCheck 128 Zs6 Exc6 = true := by decide +kernel
theorem exCheck7 : exCheck 128 Zs7 Exc7 = true := by decide +kernel
theorem exCheck8 : exCheck 128 Zs8 Exc8 = true := by decide +kernel
theorem exCheck9 : exCheck 128 Zs9 Exc9 = true := by decide +kernel
theorem exCheck10 : exCheck 128 Zs10 Exc10 = true := by decide +kernel
theorem exCheck11 : exCheck 128 Zs11 Exc11 = true := by decide +kernel
theorem exCheck12 : exCheck 128 Zs12 Exc12 = true := by decide +kernel

theorem divCheck1 : divCheck 1 Exc1 = true := by decide +kernel
theorem divCheck4 : divCheck 4 Exc4 = true := by decide +kernel
theorem divCheck6 : divCheck 6 Exc6 = true := by decide +kernel
theorem divCheck7 : divCheck 7 Exc7 = true := by decide +kernel
theorem divCheck8 : divCheck 8 Exc8 = true := by decide +kernel
theorem divCheck9 : divCheck 9 Exc9 = true := by decide +kernel
theorem divCheck10 : divCheck 10 Exc10 = true := by decide +kernel
theorem divCheck11 : divCheck 11 Exc11 = true := by decide +kernel
theorem divCheck12 : divCheck 12 Exc12 = true := by decide +kernel

/-- Each listed Z occurs (so the lists are exact): (μ, k, a, b, c, Z) solves (★) with
a + τc = Zμ. -/
theorem star_sols1 : ([(1,1,1,1,1,2)] : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)).all (isSol 1) = true := by
  decide
theorem star_sols6 : ([(1,2,1,2,1,7), (1,2,1,1,2,13), (1,1,2,2,2,14), (1,1,2,1,4,26)] :
    List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)).all (isSol 6) = true := by decide
theorem star_sols7 : ([(4,1,1,1,1,2), (3,1,1,1,2,5), (1,1,3,2,1,10), (1,1,4,1,1,11),
    (1,2,1,3,2,15), (2,1,1,3,5,18), (1,2,1,2,3,22), (1,1,2,5,3,23), (1,1,2,3,4,30),
    (1,1,2,2,6,44)] : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)).all (isSol 7) = true := by decide
theorem star_sols8 : ([(3,1,1,2,1,3), (2,1,2,1,1,5), (1,1,3,4,1,11), (1,1,3,1,2,19)] :
    List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)).all (isSol 8) = true := by decide
theorem star_sols9 : ([(5,1,1,1,1,2), (1,3,1,1,1,10), (1,1,5,1,1,14), (1,1,3,1,3,30)] :
    List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)).all (isSol 9) = true := by decide
theorem star_sols10 : ([(3,1,1,3,2,7), (1,3,1,2,1,11), (3,1,1,2,5,17), (1,3,1,1,2,21),
    (1,1,3,5,2,23), (1,1,3,2,3,33), (1,1,3,1,6,63)] :
    List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)).all (isSol 10) = true := by decide
theorem star_sols11 : ([(6,1,1,1,1,2), (4,1,1,2,1,3), (2,2,1,1,1,6), (2,1,2,1,2,12),
    (1,2,2,1,1,13), (4,1,1,1,5,14), (1,1,4,5,1,15), (1,1,6,1,1,17), (1,3,1,3,2,23),
    (1,1,4,1,2,26), (1,3,1,2,3,34), (1,1,3,7,4,47), (1,1,3,4,5,58), (1,1,3,3,6,69),
    (1,1,3,2,9,102)] : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)).all (isSol 11) = true := by decide
theorem star_sols12 : ([(5,1,1,1,2,5), (2,1,2,3,1,7), (1,1,5,2,1,17), (2,1,2,1,3,19)] :
    List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)).all (isSol 12) = true := by decide

theorem tauOK1 {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ Exc1) : TauOK 1 ℓ Zs1 Exc1 :=
  tauOK_of_checks (by norm_num) (by norm_num) starZCheck1 (by decide) exCheck1 divCheck1 hℓ hE
theorem tauOK4 {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ Exc4) : TauOK 4 ℓ Zs4 Exc4 :=
  tauOK_of_checks (by norm_num) (by norm_num) starZCheck4 (by decide) exCheck4 divCheck4 hℓ hE
theorem tauOK6 {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ Exc6) : TauOK 6 ℓ Zs6 Exc6 :=
  tauOK_of_checks (by norm_num) (by norm_num) starZCheck6 (by decide) exCheck6 divCheck6 hℓ hE
theorem tauOK7 {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ Exc7) : TauOK 7 ℓ Zs7 Exc7 :=
  tauOK_of_checks (by norm_num) (by norm_num) starZCheck7 (by decide) exCheck7 divCheck7 hℓ hE
theorem tauOK8 {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ Exc8) : TauOK 8 ℓ Zs8 Exc8 :=
  tauOK_of_checks (by norm_num) (by norm_num) starZCheck8 (by decide) exCheck8 divCheck8 hℓ hE
theorem tauOK9 {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ Exc9) : TauOK 9 ℓ Zs9 Exc9 :=
  tauOK_of_checks (by norm_num) (by norm_num) starZCheck9 (by decide) exCheck9 divCheck9 hℓ hE
theorem tauOK10 {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ Exc10) : TauOK 10 ℓ Zs10 Exc10 :=
  tauOK_of_checks (by norm_num) (by norm_num) starZCheck10 (by decide) exCheck10 divCheck10 hℓ hE
theorem tauOK11 {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ Exc11) : TauOK 11 ℓ Zs11 Exc11 :=
  tauOK_of_checks (by norm_num) (by norm_num) starZCheck11 (by decide) exCheck11 divCheck11 hℓ hE
theorem tauOK12 {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ Exc12) : TauOK 12 ℓ Zs12 Exc12 :=
  tauOK_of_checks (by norm_num) (by norm_num) starZCheck12 (by decide) exCheck12 divCheck12 hℓ hE

/-! ## The theorems: ξ_ℓ(τ) and ξ_ℓ(τ⁻¹) lie in no witness class, ℓ outside the list -/

/-- **1 at every odd prime**: no witness passes on the class of n ≡ 1 (mod M). (ξ_ℓ(1) is 1
everywhere; the hypotheses on ℓ are only there to share the general form.) -/
theorem one_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2]) {M n : ℕ} (hM : 0 < M)
    (hn : AgreesL ℓ 1 M n) (w : Wit) : witOK (n % M) M w = false :=
  tau_not_in_witness (tauOK1 hℓ hE) hM hn w
theorem one_inv_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2]) {M n : ℕ} (hM : 0 < M)
    (hn : AgreesInvL ℓ 1 M n) (w : Wit) : witOK (n % M) M w = false :=
  tau_inv_not_in_witness (tauOK1 hℓ hE) hM hn w

/-- **4 at every odd prime** (the Z-list is empty). -/
theorem four_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2]) {M n : ℕ} (hM : 0 < M)
    (hn : AgreesL ℓ 4 M n) (w : Wit) : witOK (n % M) M w = false :=
  tau_not_in_witness (tauOK4 hℓ hE) hM hn w
theorem four_inv_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2]) {M n : ℕ} (hM : 0 < M)
    (hn : AgreesInvL ℓ 4 M n) (w : Wit) : witOK (n % M) M w = false :=
  tau_inv_not_in_witness (tauOK4 hℓ hE) hM hn w

/-- **6 at every prime ℓ ∉ {2, 3, 7, 13}.** -/
theorem six_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 3, 7, 13]) {M n : ℕ}
    (hM : 0 < M) (hn : AgreesL ℓ 6 M n) (w : Wit) : witOK (n % M) M w = false :=
  tau_not_in_witness (tauOK6 hℓ hE) hM hn w
theorem six_inv_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 3, 7, 13]) {M n : ℕ}
    (hM : 0 < M) (hn : AgreesInvL ℓ 6 M n) (w : Wit) : witOK (n % M) M w = false :=
  tau_inv_not_in_witness (tauOK6 hℓ hE) hM hn w

/-- **7 at every prime ℓ ∉ {2, 5, 7, 11, 23}.** -/
theorem seven_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 5, 7, 11, 23]) {M n : ℕ}
    (hM : 0 < M) (hn : AgreesL ℓ 7 M n) (w : Wit) : witOK (n % M) M w = false :=
  tau_not_in_witness (tauOK7 hℓ hE) hM hn w
theorem seven_inv_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 5, 7, 11, 23]) {M n : ℕ}
    (hM : 0 < M) (hn : AgreesInvL ℓ 7 M n) (w : Wit) : witOK (n % M) M w = false :=
  tau_inv_not_in_witness (tauOK7 hℓ hE) hM hn w

/-- **8 at every prime ℓ ∉ {2, 3, 5, 11, 19}.** -/
theorem eight_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 3, 5, 11, 19]) {M n : ℕ}
    (hM : 0 < M) (hn : AgreesL ℓ 8 M n) (w : Wit) : witOK (n % M) M w = false :=
  tau_not_in_witness (tauOK8 hℓ hE) hM hn w
theorem eight_inv_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 3, 5, 11, 19]) {M n : ℕ}
    (hM : 0 < M) (hn : AgreesInvL ℓ 8 M n) (w : Wit) : witOK (n % M) M w = false :=
  tau_inv_not_in_witness (tauOK8 hℓ hE) hM hn w

/-- **9 at every prime ℓ ≥ 5.** -/
theorem nine_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 3]) {M n : ℕ}
    (hM : 0 < M) (hn : AgreesL ℓ 9 M n) (w : Wit) : witOK (n % M) M w = false :=
  tau_not_in_witness (tauOK9 hℓ hE) hM hn w
theorem nine_inv_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 3]) {M n : ℕ}
    (hM : 0 < M) (hn : AgreesInvL ℓ 9 M n) (w : Wit) : witOK (n % M) M w = false :=
  tau_inv_not_in_witness (tauOK9 hℓ hE) hM hn w

/-- **10 at every prime ℓ ∉ {2, 5, 7, 11, 17, 23}.** -/
theorem ten_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 5, 7, 11, 17, 23]) {M n : ℕ}
    (hM : 0 < M) (hn : AgreesL ℓ 10 M n) (w : Wit) : witOK (n % M) M w = false :=
  tau_not_in_witness (tauOK10 hℓ hE) hM hn w
theorem ten_inv_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 5, 7, 11, 17, 23])
    {M n : ℕ} (hM : 0 < M) (hn : AgreesInvL ℓ 10 M n) (w : Wit) :
    witOK (n % M) M w = false :=
  tau_inv_not_in_witness (tauOK10 hℓ hE) hM hn w

/-- **11 at every prime ℓ ∉ {2, 3, 11, 13, 17, 23, 47}.** -/
theorem eleven_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 3, 11, 13, 17, 23, 47])
    {M n : ℕ} (hM : 0 < M) (hn : AgreesL ℓ 11 M n) (w : Wit) : witOK (n % M) M w = false :=
  tau_not_in_witness (tauOK11 hℓ hE) hM hn w
theorem eleven_inv_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hE : ℓ ∉ [2, 3, 11, 13, 17, 23, 47]) {M n : ℕ} (hM : 0 < M) (hn : AgreesInvL ℓ 11 M n)
    (w : Wit) : witOK (n % M) M w = false :=
  tau_inv_not_in_witness (tauOK11 hℓ hE) hM hn w

/-- **12 at every prime ℓ ∉ {2, 3, 5, 7, 17, 19}.** -/
theorem twelve_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 3, 5, 7, 17, 19]) {M n : ℕ}
    (hM : 0 < M) (hn : AgreesL ℓ 12 M n) (w : Wit) : witOK (n % M) M w = false :=
  tau_not_in_witness (tauOK12 hℓ hE) hM hn w
theorem twelve_inv_not_in_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hE : ℓ ∉ [2, 3, 5, 7, 17, 19])
    {M n : ℕ} (hM : 0 < M) (hn : AgreesInvL ℓ 12 M n) (w : Wit) :
    witOK (n % M) M w = false :=
  tau_inv_not_in_witness (tauOK12 hℓ hE) hM hn w

end Xi5

#print axioms Xi5.tauOK_of_checks
#print axioms Xi5.TauOK.infinite_primes
#print axioms Xi5.TauOK.infinite_primes_modulus
#print axioms Xi5.TauOK.infinite_primes_inv
#print axioms Xi5.TauOK.infinite_primes'
#print axioms Xi5.noWitnessAt_three
#print axioms Xi5.noWitnessAtInv_three
#print axioms Xi5.three_infinite_primes_no_small_witness
#print axioms Xi5.three_infinite_primes_no_small_witness_modulus
#print axioms Xi5.three_infinite_primes_no_small_witness'
#print axioms Xi5.three_inv_infinite_primes_no_small_witness
#print axioms Xi5.noWitnessAt_five
#print axioms Xi5.noWitnessAtInv_five
#print axioms Xi5.five_infinite_primes_no_small_witness
#print axioms Xi5.five_infinite_primes_no_small_witness_modulus
#print axioms Xi5.five_infinite_primes_no_small_witness'
#print axioms Xi5.five_inv_infinite_primes_no_small_witness
#print axioms Xi5.noWitnessAt_thirteen
#print axioms Xi5.noWitnessAtInv_thirteen
#print axioms Xi5.thirteen_infinite_primes_no_small_witness
#print axioms Xi5.thirteen_infinite_primes_no_small_witness_modulus
#print axioms Xi5.thirteen_infinite_primes_no_small_witness'
#print axioms Xi5.thirteen_inv_infinite_primes_no_small_witness
#print axioms Xi5.one_not_in_witness
#print axioms Xi5.one_inv_not_in_witness
#print axioms Xi5.four_not_in_witness
#print axioms Xi5.four_inv_not_in_witness
#print axioms Xi5.six_not_in_witness
#print axioms Xi5.six_inv_not_in_witness
#print axioms Xi5.seven_not_in_witness
#print axioms Xi5.seven_inv_not_in_witness
#print axioms Xi5.eight_not_in_witness
#print axioms Xi5.eight_inv_not_in_witness
#print axioms Xi5.nine_not_in_witness
#print axioms Xi5.nine_inv_not_in_witness
#print axioms Xi5.ten_not_in_witness
#print axioms Xi5.ten_inv_not_in_witness
#print axioms Xi5.eleven_not_in_witness
#print axioms Xi5.eleven_inv_not_in_witness
#print axioms Xi5.twelve_not_in_witness
#print axioms Xi5.twelve_inv_not_in_witness
