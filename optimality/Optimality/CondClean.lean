import Optimality.HeAlmostAll

/-!
# Splitting (H_e) into a GRH part and a prime-factor part (Brief 85, `notes/cond-clean.md`)

For a bound function `B` and a hard prime `p` (`HalfSieve.Hard`: prime, in Mordell's classes mod 840):

* `Adm B p e`: `e` is a prime, `e ≡ 3 (mod 4)`, `e ≤ B p`, and `jacobiSym p e = −1`
  ("admissible `e`").
* `GoodQ p e`: `(p + e)/4` has a **prime** factor `q ≡ −1 (mod e)`.
* `HypE B`: every hard `p` has an admissible `e` (the part GRH controls, note §1).
* `HypQ B`: for every hard `p`, **every** admissible `e` is good (the brief's two-quantifier form).
* `HypEQ B`: every hard `p` has an admissible `e` that is good (one existential).

All are `Prop`s, not axioms. Results:

1. `hypHe_of_hypEQ`, `conjecture_of_hypEQ`: `HypEQ B → HypHe B → ErdosStrausConjecture`
   (via `condII_of_dvd_N` and `conjecture_of_hypHe`); `conjecture_of_hypE_hypQ` for the pair.
2. `hypEQ_iff_select`: `HypEQ B` is equivalent to the combination "`HypE` and `HypQ`" taken along one
   chosen `e = E p` per prime (a selector `E`); `hypEQ_of_hypE_hypQ`, `hypE_of_hypEQ`.
3. **`not_hypE_and_hypQ`: `HypE B ∧ HypQ B` is false for every `B`.** Witness `p = 1201`: `e = 3, 7`
   are residues, so `HypE` forces `B 1201 ≥ 11`; `(1201/11) = −1`, and `(1201 + 11)/4 = 303 = 3·101`
   has no prime factor (indeed no divisor) `≡ −1 (mod 11)`. So only the existential form `HypEQ` is a usable
   hypothesis. The same holds with divisors (`not_hypE_and_allD`).
4. Divisor form: `GoodD p e` (a divisor `d ≡ −1 (mod e)`), `HypED B`; `hypED_of_hypEQ`,
   `conjecture_of_hypED`. `HypED` is (H_e) restricted to kind II, prime `e` with `(p/e) = −1`.

Labels: everything here is **Lean**. Whether `HypEQ B` holds for any `B` is open; the data
(`notes/cond-clean.md` §3, computed) show it fails with `e ≤ 10⁵` for about half of the hard primes
near `10⁹`, and is heuristically false for every `B` (failure rate ≈ `exp(−(log log p)²/8)`); `HypED` fits
the data better but still needs `e` up to `7.5·10⁴` near `10⁹`. See the note.
-/

namespace ErdosStrausOptimality
namespace CondClean

open CondFamilies HalfSieve HeAlmostAll

/-- An admissible `e` for `p` under the bound `B`: prime, `≡ 3 (mod 4)`, `≤ B p`, `(p/e) = −1`. -/
def Adm (B : ℕ → ℕ) (p e : ℕ) : Prop :=
  e.Prime ∧ e % 4 = 3 ∧ e ≤ B p ∧ jacobiSym (p : ℤ) e = -1

/-- `(p + e)/4` has a prime factor `q ≡ −1 (mod e)`. -/
def GoodQ (p e : ℕ) : Prop := ∃ q, q.Prime ∧ q ∣ (p + e) / 4 ∧ e ∣ q + 1

/-- **HypE B**: every hard prime has an admissible `e`. -/
def HypE (B : ℕ → ℕ) : Prop := ∀ p, Hard p → ∃ e, Adm B p e

/-- **HypQ B**: for every hard prime, every admissible `e` is good. -/
def HypQ (B : ℕ → ℕ) : Prop := ∀ p, Hard p → ∀ e, Adm B p e → GoodQ p e

/-- **HypEQ B**: every hard prime has a good admissible `e`. -/
def HypEQ (B : ℕ → ℕ) : Prop := ∀ p, Hard p → ∃ e, Adm B p e ∧ GoodQ p e

/-- `(p + e)/4` has a divisor `d ≡ −1 (mod e)` (any divisor, not only a prime one). -/
def GoodD (p e : ℕ) : Prop := ∃ d, d ∣ (p + e) / 4 ∧ e ∣ d + 1

/-- **HypED B**: every hard prime has an admissible `e` with a divisor `≡ −1 (mod e)` of `(p + e)/4`.
This is (H_e) restricted to kind II, prime `e` and `(p/e) = −1`. -/
def HypED (B : ℕ → ℕ) : Prop := ∀ p, Hard p → ∃ e, Adm B p e ∧ GoodD p e

theorem goodD_of_goodQ {p e : ℕ} (h : GoodQ p e) : GoodD p e := by
  obtain ⟨q, -, hq, he⟩ := h
  exact ⟨q, hq, he⟩

theorem hypED_of_hypEQ {B : ℕ → ℕ} (h : HypEQ B) : HypED B := fun p hp => by
  obtain ⟨e, he, hq⟩ := h p hp
  exact ⟨e, he, goodD_of_goodQ hq⟩

/-- **`HypED B → HypHe B → ES`.** -/
theorem hypHe_of_hypED {B : ℕ → ℕ} (h : HypED B) : CondFamilies.HypHe B := fun p hp hexc => by
  obtain ⟨e, he, d, hd, hed⟩ := h p ⟨hp, hexc⟩
  exact ⟨e, he.1.pos, he.2.2.1,
    Or.inl (condII_of_dvd_N (four_dvd_II (hard_mod4 ⟨hp, hexc⟩) he.2.1) hed hd)⟩

theorem conjecture_of_hypED {B : ℕ → ℕ} (h : HypED B) : ErdosStrausConjecture :=
  conjecture_of_hypHe (hypHe_of_hypED h)

/-! ### 1. The implications -/

theorem hypEQ_of_hypE_hypQ {B : ℕ → ℕ} (hE : HypE B) (hQ : HypQ B) : HypEQ B := fun p hp => by
  obtain ⟨e, he⟩ := hE p hp
  exact ⟨e, he, hQ p hp e he⟩

theorem hypE_of_hypEQ {B : ℕ → ℕ} (h : HypEQ B) : HypE B := fun p hp => by
  obtain ⟨e, he, -⟩ := h p hp
  exact ⟨e, he⟩

/-- A good admissible `e` gives `C(II, e, 1)`. -/
theorem condII_of_adm_good {B : ℕ → ℕ} {p e : ℕ} (hp : Hard p) (he : Adm B p e) (hq : GoodQ p e) :
    CondII e 1 p := by
  obtain ⟨q, -, hqN, heq⟩ := hq
  exact condII_of_dvd_N (four_dvd_II (hard_mod4 hp) he.2.1) heq hqN

/-- **`HypEQ B → HypHe B`.** -/
theorem hypHe_of_hypEQ {B : ℕ → ℕ} (h : HypEQ B) : CondFamilies.HypHe B := fun p hp hexc => by
  obtain ⟨e, he, hq⟩ := h p ⟨hp, hexc⟩
  exact ⟨e, he.1.pos, he.2.2.1, Or.inl (condII_of_adm_good ⟨hp, hexc⟩ he hq)⟩

/-- **`HypEQ B` implies the Erdős–Straus conjecture**, for every bound function `B`. -/
theorem conjecture_of_hypEQ {B : ℕ → ℕ} (h : HypEQ B) : ErdosStrausConjecture :=
  conjecture_of_hypHe (hypHe_of_hypEQ h)

/-- **`HypE B → HypQ B → ES`** (the brief's form; but see `not_hypE_and_hypQ`). -/
theorem conjecture_of_hypE_hypQ {B : ℕ → ℕ} (hE : HypE B) (hQ : HypQ B) :
    ErdosStrausConjecture :=
  conjecture_of_hypEQ (hypEQ_of_hypE_hypQ hE hQ)

/-! ### 2. The existential form is the combination along a selector -/

/-- **`HypEQ B` ⟺ for some choice `E p` of one `e` per hard prime, `HypE` and `HypQ` hold at `E p`.** -/
theorem hypEQ_iff_select {B : ℕ → ℕ} :
    HypEQ B ↔ ∃ E : ℕ → ℕ, (∀ p, Hard p → Adm B p (E p)) ∧ (∀ p, Hard p → GoodQ p (E p)) := by
  classical
  constructor
  · intro h
    refine ⟨fun p => if hp : Hard p then (h p hp).choose else 0, fun p hp => ?_, fun p hp => ?_⟩
    · simpa [hp] using (h p hp).choose_spec.1
    · simpa [hp] using (h p hp).choose_spec.2
  · rintro ⟨E, hE, hQ⟩ p hp
    exact ⟨E p, hE p hp, hQ p hp⟩

/-! ### 3. The two-quantifier combination is inconsistent -/

theorem hard_1201 : Hard 1201 := ⟨by norm_num, by decide⟩

/-- `303 = (1201 + 11)/4 = 3·101` has no divisor `≡ −1 (mod 11)`. -/
theorem not_goodD_1201_11 : ¬ GoodD 1201 11 := by
  rintro ⟨q, hq, h11⟩
  have hmem : q ∈ Nat.divisors 303 := Nat.mem_divisors.2 ⟨by simpa using hq, by norm_num⟩
  have key : ∀ d ∈ Nat.divisors 303, ¬ 11 ∣ d + 1 := by decide
  exact key q hmem h11

theorem not_goodQ_1201_11 : ¬ GoodQ 1201 11 := fun h => not_goodD_1201_11 (goodD_of_goodQ h)

/-- For `p = 1201`, an admissible `e` is at least `11` (`3` and `7` are residues). -/
theorem adm_1201_ge {B : ℕ → ℕ} {e : ℕ} (h : Adm B 1201 e) : 11 ≤ e := by
  obtain ⟨hpr, h4, -, hj⟩ := h
  by_contra hlt
  have hlt : e < 11 := Nat.lt_of_not_le hlt
  interval_cases e <;> revert hpr h4 hj <;> norm_num

theorem adm_1201_11 {B : ℕ → ℕ} (hB : 11 ≤ B 1201) : Adm B 1201 11 :=
  ⟨by norm_num, by norm_num, hB, by norm_num⟩

/-- **`HypE B` and `HypQ B` never hold together.** -/
theorem not_hypE_and_hypQ (B : ℕ → ℕ) : ¬ (HypE B ∧ HypQ B) := by
  rintro ⟨hE, hQ⟩
  obtain ⟨e, he⟩ := hE 1201 hard_1201
  have hB : 11 ≤ B 1201 := (adm_1201_ge he).trans he.2.2.1
  exact not_goodQ_1201_11 (hQ 1201 hard_1201 11 (adm_1201_11 hB))

/-- The same with divisors: `HypE B` and "every admissible `e` has a divisor `≡ −1`" never hold together. -/
theorem not_hypE_and_allD (B : ℕ → ℕ) :
    ¬ (HypE B ∧ ∀ p, Hard p → ∀ e, Adm B p e → GoodD p e) := by
  rintro ⟨hE, hD⟩
  obtain ⟨e, he⟩ := hE 1201 hard_1201
  have hB : 11 ≤ B 1201 := (adm_1201_ge he).trans he.2.2.1
  exact not_goodD_1201_11 (hD 1201 hard_1201 11 (adm_1201_11 hB))

/-- Equivalently: `HypE B → ¬ HypQ B`. -/
theorem not_hypQ_of_hypE {B : ℕ → ℕ} (hE : HypE B) : ¬ HypQ B := fun hQ =>
  not_hypE_and_hypQ B ⟨hE, hQ⟩

end CondClean
end ErdosStrausOptimality
