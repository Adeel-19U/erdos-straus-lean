module

public import ErdosStraus.Basic

@[expose] public section

/-!
# Polynomial families as data

A polynomial in k is a list of coefficients, constant first. `famOK M r x y z` checks, as an
identity of polynomials, that 4·x·y·z = n·(y·z + x·z + x·y) with n = M·k + r, and that the
constant terms of x, y, z are positive. `famOK_sound` turns that check into `ES (M·k + r)`
for every k, so a family is plain data checked by `decide`.
-/

/-- A polynomial in one variable k, as its list of coefficients, constant term first. -/
abbrev Poly := List Nat

namespace Poly

/-- Evaluate a polynomial at k (Horner). -/
def eval : Poly → Nat → Nat
  | [], _ => 0
  | c :: p, k => c + k * eval p k

/-- Sum of two polynomials. -/
def add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

/-- A polynomial times a constant. -/
def smul (a : Nat) (p : Poly) : Poly := p.map (a * ·)

/-- Product of two polynomials. -/
def mul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => add (smul a q) (0 :: mul p q)

/-- `eval` respects `add`. -/
theorem eval_add : ∀ p q k, eval (add p q) k = eval p k + eval q k
  | [], q, k => by simp [add, eval]
  | _ :: _, [], k => by simp [add, eval]
  | a :: p, b :: q, k => by simp only [add, eval, eval_add p q k]; grind

/-- `eval` respects `smul`. -/
theorem eval_smul (a : Nat) : ∀ p k, eval (smul a p) k = a * eval p k
  | [], k => by simp [smul, eval]
  | c :: p, k => by
    have := eval_smul a p k
    simp only [smul, List.map_cons, eval] at this ⊢; rw [this]; grind

/-- `eval` respects `mul`. -/
theorem eval_mul : ∀ p q k, eval (mul p q) k = eval p k * eval q k
  | [], q, k => by simp [mul, eval]
  | a :: p, q, k => by
    simp only [mul, eval_add, eval_smul, eval, eval_mul p q k]; grind

/-- A polynomial with positive constant term is positive at every k ≥ 0. -/
theorem eval_pos {c : Nat} {p : Poly} (k : Nat) (h : 0 < c) : 0 < eval (c :: p) k := by
  simp only [eval]; omega

end Poly

open Poly in
/-- The polynomial identity for 4/(Mk + r) = 1/x + 1/y + 1/z, plus positive constant terms. -/
def famOK (M r : Nat) (x y z : Poly) : Bool :=
  0 < x.headD 0 && 0 < y.headD 0 && 0 < z.headD 0 &&
    smul 4 (mul (mul x y) z) == mul [r, M] (add (add (mul y z) (mul x z)) (mul x y))

open Poly in
/-- A checked family gives a solution for every n = M·k + r. -/
theorem famOK_sound {M r : Nat} {x y z : Poly} (h : famOK M r x y z = true) (k : Nat) :
    ES (M * k + r) := by
  simp only [famOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hx, hy⟩, hz⟩, he⟩ := h
  have pos : ∀ p : Poly, 0 < p.headD 0 → 0 < eval p k := by
    intro p hp; cases p with
    | nil => simp at hp
    | cons c p => exact eval_pos k (by simpa using hp)
  refine ⟨eval x k, eval y k, eval z k, pos x hx, pos y hy, pos z hz, ?_⟩
  have := congrArg (eval · k) he
  simp only [eval_smul, eval_mul, eval_add, eval] at this
  rw [show M * k + r = r + k * (M + k * 0) by grind]
  grind
