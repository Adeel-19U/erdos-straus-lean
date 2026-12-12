import Density.Count
import Density.Zero
import ErdosStraus.Salez7

/-!
# An explicit density bound for possible counterexamples

From `ES_salez7` (main project, `ErdosStraus/Salez7.lean`): every n ≥ 2 that is neither the
square of a unit mod G₇ = 892,371,480 nor in one of the 2,720 classes of `salez7Listed` has a
solution. There are 142,560 squares of units mod G₇, so at most 145,280 classes mod G₇ can
contain an n without a solution, and counting gives the bound below.

That possible counterexamples have density zero is classical (Vaughan 1970, with much
stronger bounds since, e.g. Elsholtz–Tao 2013). What is new here is only that this explicit
bound, with an explicit constant, is checked by the Lean kernel from the certificate. It says
that at most a fraction 145,280 / 892,371,480 ≈ 1.63·10⁻⁴ of the integers can fail, which is far
weaker than the known analytic bounds.

This is a separate library (`Density`) of the `optimality` project, not part of `Optimality`:
the main project's `Poly` would clash with Mathlib's if `Mathlib.NumberTheory.Dioph` were
imported alongside it, so this library imports only the small part of Mathlib it needs.
-/

namespace ErdosStrausDensity

/-- **Explicit density bound.** For every X, at most 145,280 · (⌊X / 892,371,480⌋ + 1) positive
integers n ≤ X have no solution of 4/n = 1/x + 1/y + 1/z (`ES n`, the division-free form; see
`ES_iff_rat`). Proved from `ES_salez7`: such n lie in the 142,560 classes of squares of units
mod 892,371,480 or in the 2,720 classes of `salez7Listed` (this includes n = 1). Density zero is
classical (Vaughan 1970); what is new is this explicit, formally checked bound. -/
theorem card_not_ES_le (X : ℕ) :
    open Classical in
    ((Finset.Icc 1 X).filter (fun n => ¬ ES n)).card ≤ 145280 * (X / 892371480 + 1) := by
  classical
  have hlen : salez7Listed.length = 2720 := by decide +kernel
  have h := card_fail_le ES salez7Listed (fun n h1 hn => by
    by_cases h2 : 2 ≤ n
    · by_contra hc
      simp only [not_or, not_exists, not_and] at hc
      exact hn (ES_salez7 n h2 (fun a ha e => hc.2 a ha e) hc.1)
    · have : n = 1 := by omega
      subst this
      exact Or.inr ⟨1, by decide, rfl⟩) X
  rw [hlen] at h
  convert h using 2

/-- The same bound for all n ≤ X, counting n = 0 (which has no solution) as one more. -/
theorem card_not_ES_le' (X : ℕ) :
    open Classical in
    ((Finset.range (X + 1)).filter (fun n => ¬ ES n)).card ≤ 145280 * (X / 892371480 + 1) + 1 := by
  classical
  have e : Finset.range (X + 1) = insert 0 (Finset.Icc 1 X) := by
    ext n; simp [Finset.mem_Icc]; omega
  rw [e, Finset.filter_insert]
  split_ifs
  · exact (card_not_ES_le X).trans (Nat.le_succ _)
  · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (card_not_ES_le X) 1)

end ErdosStrausDensity

#print axioms ErdosStrausDensity.card_not_ES_le
#print axioms ErdosStrausDensity.card_not_ES_le'
#print axioms ErdosStrausDensity.density_not_ES_zero
