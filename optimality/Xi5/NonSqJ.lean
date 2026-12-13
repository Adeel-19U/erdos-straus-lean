import Xi5.NonSqB
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# Brief 74's conditions as Jacobi symbols (brief 81)

`Xi5/NonSqB.lean` (Brief 74) and `Xi5/NonSq.lean` (Brief 67) state their quadratic-character
conditions as explicit residue classes. This file restates them with Mathlib's `jacobiSym`, as the
notes `notes/nonsq.md` and `notes/nonsq-b.md` write them, and proves that the two forms agree.
Nothing here changes an existing statement; every theorem is new.

* **Symbol ↔ classes.** For odd m: (−1/m) = −1 ⟺ m ≡ 3 (4); (−4/m) = −1 ⟺ m ≡ 3 (4);
  (−2/m) = −1 ⟺ m ≡ 5, 7 (8); (−3/m) = −1 ⟺ m ≡ 5 (6); (−7/m) = −1 ⟺ m ≡ 3, 5, 6 (7);
  (−15/m) = −1 ⟺ m ≡ 7, 11, 13, 14 (15) (`jac_neg_one_iff`, …, `jac_neg_fifteen_iff`). And for
  every τ: (τ/3) = −1 ⟺ τ ≡ 2 (3), (τ/7) = −1 ⟺ τ ≡ 3, 5, 6 (7), (τ/15) = −1 ⟺ τ ≡ 7, 11, 13, 14 (15)
  (`jac_three_iff`, `jac_seven_iff`, `jac_fifteen_iff`).
  The proofs reduce m mod 4|a| with Mathlib's `jacobiSym.mod_right` (quadratic reciprocity is
  inside it) and τ mod b with `jacobiSym.mod_left`, then check the finitely many residues with
  `norm_num`'s Jacobi-symbol extension (on odd moduli only; see the note at `jac_table_neg_one`).
* **The eleven full residues** in symbol form (`fullJ_one`, …, `fullJ_fifteen_inv`): an odd prime ℓ
  with (−pq/ℓ) = −1 dividing qτ + p has `ExcCov τ ℓ`. For prime ℓ, `jacobiSym a ℓ` is Legendre's
  symbol (`legendreSym.to_jacobiSym`).
* **Theorem 4** (`theorem4_jacobi`): `Thm4HypJ τ m` says m is odd, divides one of the eleven forms
  qτ + p, and (−pq/m) = −1. `thm4HypJ_iff`: this is exactly `m` odd together with Brief 74's
  `Thm4Hyp τ m`.
* **Corollary 5** (`cor5_classB_jacobi`, and `cor5_seven_jacobi`, `cor5_fifteen_jacobi` for every
  τ): the hypotheses (τ/3) = −1, (τ/7) = −1, (τ/15) = −1 or τ ≡ 20 (32); `cor5_hyp_iff` shows they
  are the residue-class hypotheses of `cor5_classB`.
* **Theorem 2** (`nonsq_classA_jacobi`, Brief 64): if an odd m with (−1/m) = −1 divides τ + 1, or an
  odd m with (−2/m) = −1 divides 2τ + 1 or τ + 2, then τ has an exceptional covered prime
  (`ExcCovered`, with ℓ ≤ 2τ + 1). `classA_symbol` shows the class-A residue classes of
  `nonsq_classA` give such an m (the odd part of τ + 1, 2τ + 1, or τ/2 + 1).

As everywhere in `Xi5`, this is about the covering method, not about the conjecture itself.
-/

namespace Xi5

/-! ## Finite tables -/

/-- For odd m, J(a | m) depends only on m mod 4|a| (Mathlib's `jacobiSym.mod_right`). -/
theorem jac_reduce (a : ℤ) {m : ℕ} (hm : m % 2 = 1) :
    jacobiSym a m = jacobiSym a (m % (4 * a.natAbs)) :=
  jacobiSym.mod_right a (Nat.odd_iff.mpr hm)

/- The tables below check every odd residue. Even residues are discharged by `omega` *before*
`norm_num` sees them: at this Mathlib revision, `norm_num`'s Jacobi-symbol extension can build a
proof term that the kernel rejects when the second argument is even. -/

theorem jac_table_neg_one : ∀ r < 4, r % 2 = 1 → (jacobiSym (-1) r = -1 ↔ r % 4 = 3) := by
  intro r hr ho; interval_cases r <;> first | omega | norm_num

theorem jac_table_neg_four : ∀ r < 16, r % 2 = 1 → (jacobiSym (-4) r = -1 ↔ r % 4 = 3) := by
  intro r hr ho; interval_cases r <;> first | omega | norm_num

theorem jac_table_neg_two :
    ∀ r < 8, r % 2 = 1 → (jacobiSym (-2) r = -1 ↔ (r % 8 = 5 ∨ r % 8 = 7)) := by
  intro r hr ho; interval_cases r <;> first | omega | norm_num

theorem jac_table_neg_three : ∀ r < 12, r % 2 = 1 → (jacobiSym (-3) r = -1 ↔ r % 6 = 5) := by
  intro r hr ho; interval_cases r <;> first | omega | norm_num

theorem jac_table_neg_seven : ∀ r < 28, r % 2 = 1 →
    (jacobiSym (-7) r = -1 ↔ (r % 7 = 3 ∨ r % 7 = 5 ∨ r % 7 = 6)) := by
  intro r hr ho; interval_cases r <;> first | omega | norm_num

theorem jac_table_neg_fifteen : ∀ r < 60, r % 2 = 1 →
    (jacobiSym (-15) r = -1 ↔ (r % 15 = 7 ∨ r % 15 = 11 ∨ r % 15 = 13 ∨ r % 15 = 14)) := by
  intro r hr ho; interval_cases r <;> first | omega | norm_num

/-! ## (−pq/m) as residue classes, for odd m -/

/-- (−1/m) = −1 ⟺ m ≡ 3 (mod 4), for odd m. -/
theorem jac_neg_one_iff {m : ℕ} (hm : m % 2 = 1) : jacobiSym (-1) m = -1 ↔ m % 4 = 3 := by
  rw [jac_reduce _ hm, show (4 * (-1 : ℤ).natAbs) = 4 by rfl,
    jac_table_neg_one _ (Nat.mod_lt _ (by norm_num)) (by omega)]
  omega

/-- (−4/m) = −1 ⟺ m ≡ 3 (mod 4), for odd m. -/
theorem jac_neg_four_iff {m : ℕ} (hm : m % 2 = 1) : jacobiSym (-4) m = -1 ↔ m % 4 = 3 := by
  rw [jac_reduce _ hm, show (4 * (-4 : ℤ).natAbs) = 16 by rfl,
    jac_table_neg_four _ (Nat.mod_lt _ (by norm_num)) (by omega)]
  omega

/-- (−2/m) = −1 ⟺ m ≡ 5, 7 (mod 8), for odd m. -/
theorem jac_neg_two_iff {m : ℕ} (hm : m % 2 = 1) :
    jacobiSym (-2) m = -1 ↔ (m % 8 = 5 ∨ m % 8 = 7) := by
  rw [jac_reduce _ hm, show (4 * (-2 : ℤ).natAbs) = 8 by rfl,
    jac_table_neg_two _ (Nat.mod_lt _ (by norm_num)) (by omega)]
  omega

/-- (−3/m) = −1 ⟺ m ≡ 5 (mod 6) (i.e. m ≡ 2 mod 3), for odd m. -/
theorem jac_neg_three_iff {m : ℕ} (hm : m % 2 = 1) : jacobiSym (-3) m = -1 ↔ m % 6 = 5 := by
  rw [jac_reduce _ hm, show (4 * (-3 : ℤ).natAbs) = 12 by rfl,
    jac_table_neg_three _ (Nat.mod_lt _ (by norm_num)) (by omega)]
  omega

/-- (−7/m) = −1 ⟺ m ≡ 3, 5, 6 (mod 7), for odd m. -/
theorem jac_neg_seven_iff {m : ℕ} (hm : m % 2 = 1) :
    jacobiSym (-7) m = -1 ↔ (m % 7 = 3 ∨ m % 7 = 5 ∨ m % 7 = 6) := by
  rw [jac_reduce _ hm, show (4 * (-7 : ℤ).natAbs) = 28 by rfl,
    jac_table_neg_seven _ (Nat.mod_lt _ (by norm_num)) (by omega)]
  omega

/-- (−15/m) = −1 ⟺ m ≡ 7, 11, 13, 14 (mod 15), for odd m. -/
theorem jac_neg_fifteen_iff {m : ℕ} (hm : m % 2 = 1) :
    jacobiSym (-15) m = -1 ↔ (m % 15 = 7 ∨ m % 15 = 11 ∨ m % 15 = 13 ∨ m % 15 = 14) := by
  rw [jac_reduce _ hm, show (4 * (-15 : ℤ).natAbs) = 60 by rfl,
    jac_table_neg_fifteen _ (Nat.mod_lt _ (by norm_num)) (by omega)]
  omega

/-! ## (τ/b) as residue classes -/

/-- J(τ | b) depends only on τ mod b. -/
theorem jac_mod_left_nat (τ b : ℕ) : jacobiSym (τ : ℤ) b = jacobiSym ((τ % b : ℕ) : ℤ) b := by
  rw [jacobiSym.mod_left, Int.natCast_mod]

/-- (τ/3) = −1 ⟺ τ ≡ 2 (mod 3). -/
theorem jac_three_iff (τ : ℕ) : jacobiSym (τ : ℤ) 3 = -1 ↔ τ % 3 = 2 := by
  rw [jac_mod_left_nat]
  have h : τ % 3 < 3 := Nat.mod_lt _ (by norm_num)
  generalize τ % 3 = r at h ⊢
  interval_cases r <;> norm_num

/-- (τ/7) = −1 ⟺ τ ≡ 3, 5, 6 (mod 7). -/
theorem jac_seven_iff (τ : ℕ) :
    jacobiSym (τ : ℤ) 7 = -1 ↔ (τ % 7 = 3 ∨ τ % 7 = 5 ∨ τ % 7 = 6) := by
  rw [jac_mod_left_nat]
  have h : τ % 7 < 7 := Nat.mod_lt _ (by norm_num)
  generalize τ % 7 = r at h ⊢
  interval_cases r <;> norm_num

/-- (τ/15) = −1 ⟺ τ ≡ 7, 11, 13, 14 (mod 15). -/
theorem jac_fifteen_iff (τ : ℕ) :
    jacobiSym (τ : ℤ) 15 = -1 ↔ (τ % 15 = 7 ∨ τ % 15 = 11 ∨ τ % 15 = 13 ∨ τ % 15 = 14) := by
  rw [jac_mod_left_nat]
  have h : τ % 15 < 15 := Nat.mod_lt _ (by norm_num)
  generalize τ % 15 = r at h ⊢
  interval_cases r <;> norm_num

/-! ## The eleven full residues in symbol form -/

theorem fullJ_one {τ ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ % 2 = 1) (hJ : jacobiSym (-1) ℓ = -1)
    (hd : ℓ ∣ τ + 1) : ExcCov τ ℓ :=
  full_one hℓ ((jac_neg_one_iff hodd).mp hJ) hd

theorem fullJ_two {τ ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ % 2 = 1) (hJ : jacobiSym (-2) ℓ = -1)
    (hd : ℓ ∣ τ + 2) : ExcCov τ ℓ :=
  full_two hℓ ((jac_neg_two_iff hodd).mp hJ) hd

theorem fullJ_half {τ ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ % 2 = 1) (hJ : jacobiSym (-2) ℓ = -1)
    (hd : ℓ ∣ 2 * τ + 1) : ExcCov τ ℓ :=
  full_half hℓ ((jac_neg_two_iff hodd).mp hJ) hd

theorem fullJ_four {τ ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ % 2 = 1) (hJ : jacobiSym (-4) ℓ = -1)
    (hd : ℓ ∣ τ + 4) : ExcCov τ ℓ :=
  full_four hℓ ((jac_neg_four_iff hodd).mp hJ) hd

theorem fullJ_four_inv {τ ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ % 2 = 1) (hJ : jacobiSym (-4) ℓ = -1)
    (hd : ℓ ∣ 4 * τ + 1) : ExcCov τ ℓ :=
  full_four_inv hℓ ((jac_neg_four_iff hodd).mp hJ) hd

theorem fullJ_three {τ ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ % 2 = 1) (hJ : jacobiSym (-3) ℓ = -1)
    (hd : ℓ ∣ τ + 3) : ExcCov τ ℓ :=
  full_three hℓ hodd (by have := (jac_neg_three_iff hodd).mp hJ; omega) hd

theorem fullJ_three_inv {τ ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ % 2 = 1) (hJ : jacobiSym (-3) ℓ = -1)
    (hd : ℓ ∣ 3 * τ + 1) : ExcCov τ ℓ :=
  full_three_inv hℓ hodd (by have := (jac_neg_three_iff hodd).mp hJ; omega) hd

theorem fullJ_seven {τ ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ % 2 = 1) (hJ : jacobiSym (-7) ℓ = -1)
    (hd : ℓ ∣ τ + 7) : ExcCov τ ℓ :=
  full_seven hℓ hodd ((jac_neg_seven_iff hodd).mp hJ) hd

theorem fullJ_seven_inv {τ ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ % 2 = 1) (hJ : jacobiSym (-7) ℓ = -1)
    (hd : ℓ ∣ 7 * τ + 1) : ExcCov τ ℓ :=
  full_seven_inv hℓ hodd ((jac_neg_seven_iff hodd).mp hJ) hd

theorem fullJ_fifteen {τ ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ % 2 = 1)
    (hJ : jacobiSym (-15) ℓ = -1) (hd : ℓ ∣ τ + 15) : ExcCov τ ℓ :=
  full_fifteen hℓ hodd ((jac_neg_fifteen_iff hodd).mp hJ) hd

theorem fullJ_fifteen_inv {τ ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ % 2 = 1)
    (hJ : jacobiSym (-15) ℓ = -1) (hd : ℓ ∣ 15 * τ + 1) : ExcCov τ ℓ :=
  full_fifteen_inv hℓ hodd ((jac_neg_fifteen_iff hodd).mp hJ) hd

/-! ## Theorem 4 in symbol form -/

/-- The hypothesis of Theorem 4 as the note writes it: m is odd, divides one of the eleven forms
qτ + p (r = p/q ∈ {1, 2, 1/2, 4, 1/4, 3, 1/3, 7, 1/7, 15, 1/15}), and (−pq/m) = −1. -/
def Thm4HypJ (τ m : ℕ) : Prop :=
  m % 2 = 1 ∧
  ((m ∣ τ + 1 ∧ jacobiSym (-1) m = -1) ∨ (m ∣ τ + 2 ∧ jacobiSym (-2) m = -1) ∨
   (m ∣ 2 * τ + 1 ∧ jacobiSym (-2) m = -1) ∨ (m ∣ τ + 4 ∧ jacobiSym (-4) m = -1) ∨
   (m ∣ 4 * τ + 1 ∧ jacobiSym (-4) m = -1) ∨ (m ∣ τ + 3 ∧ jacobiSym (-3) m = -1) ∨
   (m ∣ 3 * τ + 1 ∧ jacobiSym (-3) m = -1) ∨ (m ∣ τ + 7 ∧ jacobiSym (-7) m = -1) ∨
   (m ∣ 7 * τ + 1 ∧ jacobiSym (-7) m = -1) ∨ (m ∣ τ + 15 ∧ jacobiSym (-15) m = -1) ∨
   (m ∣ 15 * τ + 1 ∧ jacobiSym (-15) m = -1))

/-- The symbol form of Theorem 4's hypothesis is exactly Brief 74's residue-class form `Thm4Hyp`
for odd m. (`Thm4Hyp` itself does not ask m to be odd in its r = 7, 15 cases.) -/
theorem thm4HypJ_iff {τ m : ℕ} : Thm4HypJ τ m ↔ m % 2 = 1 ∧ Thm4Hyp τ m := by
  unfold Thm4HypJ Thm4Hyp
  constructor
  · rintro ⟨ho, h⟩
    refine ⟨ho, ?_⟩
    rw [jac_neg_one_iff ho, jac_neg_two_iff ho, jac_neg_four_iff ho, jac_neg_three_iff ho,
      jac_neg_seven_iff ho, jac_neg_fifteen_iff ho] at h
    exact h
  · rintro ⟨ho, h⟩
    refine ⟨ho, ?_⟩
    rw [jac_neg_one_iff ho, jac_neg_two_iff ho, jac_neg_four_iff ho, jac_neg_three_iff ho,
      jac_neg_seven_iff ho, jac_neg_fifteen_iff ho]
    exact h

/-- **Theorem 4** (Brief 68) in symbol form: if an odd m divides qτ + p for one of the eleven full
residues p/q and (−pq/m) = −1, then m has a prime factor ℓ with `ExcCov τ ℓ`. -/
theorem theorem4_jacobi {τ m : ℕ} (h : Thm4HypJ τ m) : ∃ ℓ, ℓ ∣ m ∧ ExcCov τ ℓ :=
  theorem4 (thm4HypJ_iff.mp h).2

/-! ## Corollary 5 in symbol form -/

/-- Corollary 5.2 in symbol form (every τ): (τ/7) = −1 gives a prime ℓ ∣ τ + 7 with `ExcCov τ ℓ`. -/
theorem cor5_seven_jacobi {τ : ℕ} (h : jacobiSym (τ : ℤ) 7 = -1) :
    ∃ ℓ, ℓ ∣ τ + 7 ∧ ExcCov τ ℓ :=
  cor5_seven ((jac_seven_iff τ).mp h)

/-- Corollary 5.3 in symbol form (every τ): (τ/15) = −1 gives a prime ℓ ∣ τ + 15 with
`ExcCov τ ℓ`. -/
theorem cor5_fifteen_jacobi {τ : ℕ} (h : jacobiSym (τ : ℤ) 15 = -1) :
    ∃ ℓ, ℓ ∣ τ + 15 ∧ ExcCov τ ℓ :=
  cor5_fifteen ((jac_fifteen_iff τ).mp h)

/-- Corollary 5's hypothesis in symbol form is exactly `cor5_classB`'s residue classes. -/
theorem cor5_hyp_iff (τ : ℕ) :
    (jacobiSym (τ : ℤ) 3 = -1 ∨ jacobiSym (τ : ℤ) 7 = -1 ∨ jacobiSym (τ : ℤ) 15 = -1 ∨
      τ % 32 = 20) ↔
    (τ % 3 = 2 ∨ (τ % 7 = 3 ∨ τ % 7 = 5 ∨ τ % 7 = 6) ∨
      (τ % 15 = 7 ∨ τ % 15 = 11 ∨ τ % 15 = 13 ∨ τ % 15 = 14) ∨ τ % 32 = 20) := by
  rw [jac_three_iff, jac_seven_iff, jac_fifteen_iff]

/-- **Corollary 5** (Brief 68) in symbol form: every class-B τ with (τ/3) = −1, (τ/7) = −1,
(τ/15) = −1 or τ ≡ 20 (mod 32) has an odd prime ℓ ≤ τ + 15 with `ExcCov τ ℓ`. -/
theorem cor5_classB_jacobi {τ : ℕ} (hB : ClassB τ)
    (h : jacobiSym (τ : ℤ) 3 = -1 ∨ jacobiSym (τ : ℤ) 7 = -1 ∨ jacobiSym (τ : ℤ) 15 = -1 ∨
      τ % 32 = 20) :
    ∃ ℓ, ℓ ≤ τ + 15 ∧ ExcCov τ ℓ :=
  cor5_classB hB ((cor5_hyp_iff τ).mp h)

/-! ## Theorem 2 (Brief 64) in symbol form -/

/-- `ExcCov` plus the size bound gives `ExcCovered`. -/
theorem ExcCov.excCovered {τ ℓ : ℕ} (h : ExcCov τ ℓ) (hle : ℓ ≤ 2 * τ + 1) : ExcCovered τ ℓ :=
  ⟨h.1, h.2.1, hle, h.2.2⟩

/-- **Theorem 2** (Brief 64) in the note's symbol form: if an odd m with (−1/m) = −1 divides τ + 1,
or an odd m with (−2/m) = −1 divides 2τ + 1 or τ + 2, then τ (≥ 1) has a prime ℓ ∣ m with
`ExcCovered τ ℓ` (so ℓ ≤ 2τ + 1). -/
theorem nonsq_classA_jacobi {τ m : ℕ} (hτ : 1 ≤ τ) (ho : m % 2 = 1)
    (h : (m ∣ τ + 1 ∧ jacobiSym (-1) m = -1) ∨ (m ∣ 2 * τ + 1 ∧ jacobiSym (-2) m = -1) ∨
      (m ∣ τ + 2 ∧ jacobiSym (-2) m = -1)) :
    ∃ ℓ, ℓ ∣ m ∧ ExcCovered τ ℓ := by
  have hm : Thm4HypJ τ m := by
    refine ⟨ho, ?_⟩
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
  obtain ⟨ℓ, hℓm, hc⟩ := theorem4_jacobi hm
  have hle : ℓ ≤ 2 * τ + 1 := by
    rcases h with ⟨hd, -⟩ | ⟨hd, -⟩ | ⟨hd, -⟩
    · have := Nat.le_of_dvd (by omega) (hℓm.trans hd); omega
    · exact Nat.le_of_dvd (by omega) (hℓm.trans hd)
    · have := Nat.le_of_dvd (by omega) (hℓm.trans hd); omega
  exact ⟨ℓ, hℓm, hc.excCovered hle⟩

/-- The class-A residue classes of `nonsq_classA` give the symbol hypothesis of
`nonsq_classA_jacobi`, with m the odd part of τ + 1 (τ ≡ 2 (4), 5 (8)), 2τ + 1 (τ ≡ 3 (4)), or
τ/2 + 1 (τ ≡ 8, 12 (16)). -/
theorem classA_symbol {τ : ℕ}
    (hτ : τ % 4 = 2 ∨ τ % 4 = 3 ∨ τ % 8 = 5 ∨ τ % 16 = 8 ∨ τ % 16 = 12) :
    ∃ m, m % 2 = 1 ∧
      ((m ∣ τ + 1 ∧ jacobiSym (-1) m = -1) ∨ (m ∣ 2 * τ + 1 ∧ jacobiSym (-2) m = -1) ∨
        (m ∣ τ + 2 ∧ jacobiSym (-2) m = -1)) := by
  rcases hτ with h | h | h | h | h
  · -- τ + 1 ≡ 3 (mod 4)
    have ho : (τ + 1) % 2 = 1 := by omega
    exact ⟨τ + 1, ho, Or.inl ⟨dvd_refl _, (jac_neg_one_iff ho).mpr (by omega)⟩⟩
  · -- 2τ + 1 ≡ 7 (mod 8)
    have ho : (2 * τ + 1) % 2 = 1 := by omega
    exact ⟨2 * τ + 1, ho, Or.inr (Or.inl ⟨dvd_refl _, (jac_neg_two_iff ho).mpr (by omega)⟩)⟩
  · -- τ + 1 = 2(4j + 3)
    have ho : ((τ + 1) / 2) % 2 = 1 := by omega
    exact ⟨(τ + 1) / 2, ho, Or.inl ⟨⟨2, by omega⟩, (jac_neg_one_iff ho).mpr (by omega)⟩⟩
  · -- τ/2 + 1 ≡ 5 (mod 8)
    have ho : (τ / 2 + 1) % 2 = 1 := by omega
    exact ⟨τ / 2 + 1, ho,
      Or.inr (Or.inr ⟨⟨2, by omega⟩, (jac_neg_two_iff ho).mpr (by omega)⟩)⟩
  · -- τ/2 + 1 ≡ 7 (mod 8)
    have ho : (τ / 2 + 1) % 2 = 1 := by omega
    exact ⟨τ / 2 + 1, ho,
      Or.inr (Or.inr ⟨⟨2, by omega⟩, (jac_neg_two_iff ho).mpr (by omega)⟩)⟩

/-- `nonsq_classA` recovered from the symbol form (a consistency check of the restatement):
class-A τ ≥ 1 have a prime ℓ with `ExcCovered τ ℓ`. -/
theorem nonsq_classA_of_jacobi {τ : ℕ} (hτ1 : 1 ≤ τ)
    (hτ : τ % 4 = 2 ∨ τ % 4 = 3 ∨ τ % 8 = 5 ∨ τ % 16 = 8 ∨ τ % 16 = 12) :
    ∃ ℓ, ExcCovered τ ℓ := by
  obtain ⟨m, ho, h⟩ := classA_symbol hτ
  obtain ⟨ℓ, -, hc⟩ := nonsq_classA_jacobi hτ1 ho h
  exact ⟨ℓ, hc⟩

end Xi5
