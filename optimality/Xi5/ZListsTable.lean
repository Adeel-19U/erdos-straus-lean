import Xi5.ZListsData1
import Xi5.ZListsData2
import Xi5.ZListsData3
import Xi5.ZListsData4
import Xi5.ZListsData5

/-!
# The exact Z-lists and exceptional primes for every τ ≤ 100 (brief 58)

The table `zTable` has one row per τ = 1, …, 100: the Z-list and the exceptional primes E(τ) computed
by brief 46 (`notes/zlists-data/zlists.txt` on `research-notes`), one solution of (★) per Z, and one
certificate per Z for `exCheckC`. Every row passes `entryOK` (`decide +kernel`, in
`Xi5/ZListsData1..5.lean`, each under 30 s). Results, for 1 ≤ τ ≤ 100 (`zZs τ`, `zExc τ` are the
lists of row τ):

* `zlists_hard`: for every prime ℓ ∉ zExc τ, ℓ ∤ 4τ, and **ξ_ℓ(τ) and ξ_ℓ(τ⁻¹) lie in no witness
  class** (`NoWitnessAt ℓ τ ∧ NoWitnessAtInv ℓ τ`); `zlists_tauOKG` gives the `TauOKG` package, so
  brief 37's corollaries (`TauOKG.infinite_primes`, …) apply;
* `zlists_infinite_primes`: for every such ℓ, X and Q > 0 prime to ℓ, infinitely many primes
  p ≡ τ (mod ℓ), p ≡ 1 (mod Q) have no witness of modulus ≤ X;
* `zlists_zs_iff`: Z ∈ zZs τ ↔ Z is the value of some solution of (★) (the Z-lists are exact);
* `zlists_exc_iff`: for a prime ℓ, ℓ ∈ zExc τ ↔ ℓ ∣ 4τ ∨ some solution of (★) has Z = ℓ^t, t ≥ 1
  (the exceptional lists are exact: E(τ) = {2} ∪ {ℓ ∣ τ} ∪ {ℓ : some ℓ^t in the Z-list});
* `zZs_brief39`: for τ ≤ 13 the Z-lists agree with brief 39's (`Xi5/HardResidues.lean`).

"Exceptional" means only that the reduction (`abL_shape`) does not apply; at ℓ ∈ E(τ) nothing is
claimed either way. As everywhere in `Xi5`, this is about the covering method (the size of
witnesses), not about the conjecture itself.
-/

namespace Xi5

/-- The table, τ = 1, …, 100. -/
def zTable : List Entry := zTab1 ++ zTab2 ++ zTab3 ++ zTab4 ++ zTab5

theorem zTable_ok : ∀ e ∈ zTable, entryOK e = true := by
  intro e he
  simp only [zTable, List.mem_append] at he
  rcases he with (((h | h) | h) | h) | h
  · exact List.all_eq_true.mp zTab1_ok e h
  · exact List.all_eq_true.mp zTab2_ok e h
  · exact List.all_eq_true.mp zTab3_ok e h
  · exact List.all_eq_true.mp zTab4_ok e h
  · exact List.all_eq_true.mp zTab5_ok e h

/-- The rows are τ = 1, …, 100, in order. -/
theorem zTable_taus : zTable.map (fun e => e.1) = List.range' 1 100 := by decide +kernel

/-- The row of τ (a dummy row if τ is not in the table). -/
def zRow (τ : ℕ) : Entry := (zTable.find? (fun e => e.1 == τ)).getD (τ, [], [], [], [])

/-- The Z-list of τ. -/
def zZs (τ : ℕ) : List ℕ := (zRow τ).2.1

/-- The exceptional primes of τ. -/
def zExc (τ : ℕ) : List ℕ := (zRow τ).2.2.1

theorem zRow_mem {τ : ℕ} (h1 : 1 ≤ τ) (h100 : τ ≤ 100) : zRow τ ∈ zTable ∧ (zRow τ).1 = τ := by
  have hτ : τ ∈ zTable.map (fun e => e.1) := by
    rw [zTable_taus, List.mem_range'_1]; omega
  obtain ⟨e, he, heτ⟩ := List.mem_map.mp hτ
  have hsome : (zTable.find? (fun e => e.1 == τ)).isSome := by
    rw [List.find?_isSome]; exact ⟨e, he, by simp [heτ]⟩
  obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hsome
  have hrow : zRow τ = e' := by unfold zRow; rw [he']; rfl
  rw [hrow]
  exact ⟨List.mem_of_find?_eq_some he', by simpa using List.find?_some he'⟩

theorem zRow_ok {τ : ℕ} (h1 : 1 ≤ τ) (h100 : τ ≤ 100) :
    entryOK (τ, zZs τ, zExc τ, (zRow τ).2.2.2.1, (zRow τ).2.2.2.2) = true := by
  obtain ⟨hm, hτ⟩ := zRow_mem h1 h100
  have := zTable_ok _ hm
  have e : zRow τ = ((zRow τ).1, (zRow τ).2.1, (zRow τ).2.2.1, (zRow τ).2.2.2.1,
    (zRow τ).2.2.2.2) := rfl
  rw [e, hτ] at this
  exact this

/-- **Brief 58's table**: for 1 ≤ τ ≤ 100 and every prime ℓ ∉ E(τ) (the list `zExc τ`), the
`TauOKG` checks hold at ℓ. -/
theorem zlists_tauOKG {τ ℓ : ℕ} (h1 : 1 ≤ τ) (h100 : τ ≤ 100) (hℓ : ℓ.Prime)
    (hE : ℓ ∉ zExc τ) : TauOKG τ ℓ (zZs τ) (zExc τ) :=
  tauOKG_of_entryOK (zRow_ok h1 h100) hℓ hE

/-- **Every τ ≤ 100 is hard at every prime outside its exact exceptional list**: for 1 ≤ τ ≤ 100
and every prime ℓ ∉ zExc τ, ℓ ∤ 4τ and both ξ_ℓ(τ) and ξ_ℓ(τ⁻¹) lie in no witness class. -/
theorem zlists_hard {τ ℓ : ℕ} (h1 : 1 ≤ τ) (h100 : τ ≤ 100) (hℓ : ℓ.Prime)
    (hE : ℓ ∉ zExc τ) : ¬ ℓ ∣ 4 * τ ∧ NoWitnessAt ℓ τ ∧ NoWitnessAtInv ℓ τ :=
  have h := zlists_tauOKG h1 h100 hℓ hE
  ⟨h.not_dvd, h.noWitnessAt, h.noWitnessAtInv⟩

/-- In the form of brief 39's `…_not_in_witness`: no witness passes on the class of a number
agreeing with ξ_ℓ(τ) modulo M. -/
theorem zlists_not_in_witness {τ ℓ : ℕ} (h1 : 1 ≤ τ) (h100 : τ ≤ 100) (hℓ : ℓ.Prime)
    (hE : ℓ ∉ zExc τ) {M n : ℕ} (hM : 0 < M) (hn : AgreesL ℓ τ M n) (w : Wit) :
    witOK (n % M) M w = false :=
  tauG_not_in_witness (zlists_tauOKG h1 h100 hℓ hE) hM hn w

theorem zlists_inv_not_in_witness {τ ℓ : ℕ} (h1 : 1 ≤ τ) (h100 : τ ≤ 100) (hℓ : ℓ.Prime)
    (hE : ℓ ∉ zExc τ) {M n : ℕ} (hM : 0 < M) (hn : AgreesInvL ℓ τ M n) (w : Wit) :
    witOK (n % M) M w = false :=
  tauG_inv_not_in_witness (zlists_tauOKG h1 h100 hℓ hE) hM hn w

/-- **Brief 37's corollary for every τ ≤ 100 and ℓ ∉ E(τ)**: for every X and Q > 0 prime to ℓ,
infinitely many primes p ≡ τ (mod ℓ), p ≡ 1 (mod Q) have no witness of modulus ≤ X. -/
theorem zlists_infinite_primes {τ ℓ Q : ℕ} (h1 : 1 ≤ τ) (h100 : τ ≤ 100) (hℓ : ℓ.Prime)
    (hE : ℓ ∉ zExc τ) (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ τ [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  (zlists_tauOKG h1 h100 hℓ hE).infinite_primes hQ hQℓ X

/-- The same for the inverse point (τp ≡ 1 mod ℓ). -/
theorem zlists_inv_infinite_primes {τ ℓ Q : ℕ} (h1 : 1 ≤ τ) (h100 : τ ≤ 100) (hℓ : ℓ.Prime)
    (hE : ℓ ∉ zExc τ) (hQ : 0 < Q) (hQℓ : ¬ ℓ ∣ Q) (X : ℕ) :
    {p : ℕ | p.Prime ∧ τ * p ≡ 1 [MOD ℓ] ∧ p ≡ 1 [MOD Q] ∧
      ∀ M w, 0 < M → M ≤ X → witOK (p % M) M w = false}.Infinite :=
  (zlists_tauOKG h1 h100 hℓ hE).infinite_primes_inv hQ hQℓ X

/-- **The Z-lists are exact** (τ ≤ 100): Z is listed iff it is the value of a solution of (★). -/
theorem zlists_zs_iff {τ : ℕ} (h1 : 1 ≤ τ) (h100 : τ ≤ 100) (Z : ℕ) :
    Z ∈ zZs τ ↔ StarZ τ Z :=
  Entry.zs_iff (zRow_ok h1 h100) Z

/-- **The exceptional lists are exact** (τ ≤ 100): a prime ℓ is listed iff ℓ ∣ 4τ or some
solution of (★) has Z a positive power of ℓ. -/
theorem zlists_exc_iff {τ ℓ : ℕ} (h1 : 1 ≤ τ) (h100 : τ ≤ 100) (hℓ : ℓ.Prime) :
    ℓ ∈ zExc τ ↔ ℓ ∣ 4 * τ ∨ ∃ t, 1 ≤ t ∧ StarZ τ (ℓ ^ t) :=
  Entry.exc_iff (zRow_ok h1 h100) hℓ

/-- For τ ≤ 13 the table agrees with brief 39 (`HardResidues.lean`, `ThreeFiveHard.lean`). -/
theorem zZs_brief39 : zZs 1 = Zs1 ∧ zZs 3 = Zs3 ∧ zZs 4 = Zs4 ∧ zZs 5 = Zs5 ∧ zZs 6 = Zs6 ∧
    zZs 7 = Zs7 ∧ zZs 8 = Zs8 ∧ zZs 9 = Zs9 ∧ zZs 10 = Zs10 ∧ zZs 11 = Zs11 ∧ zZs 12 = Zs12 ∧
    zZs 13 = Zs13 ∧ zZs 2 = [3, 5] := by decide +kernel

theorem zExc_brief39 : zExc 1 = Exc1 ∧ zExc 4 = Exc4 ∧ zExc 6 = Exc6 ∧ zExc 7 = Exc7 ∧
    zExc 8 = Exc8 ∧ zExc 9 = Exc9 ∧ zExc 10 = Exc10 ∧ zExc 11 = Exc11 ∧ zExc 12 = Exc12 :=
  by decide +kernel

end Xi5

#print axioms Xi5.zlists_hard
#print axioms Xi5.zlists_tauOKG
#print axioms Xi5.zlists_not_in_witness
#print axioms Xi5.zlists_inv_not_in_witness
#print axioms Xi5.zlists_infinite_primes
#print axioms Xi5.zlists_inv_infinite_primes
#print axioms Xi5.zlists_zs_iff
#print axioms Xi5.zlists_exc_iff
#print axioms Xi5.zZs_brief39
#print axioms Xi5.zExc_brief39
