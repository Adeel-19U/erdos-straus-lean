# Hub fibres made rigorous, and why they do not exclude 4,583,103,525 with hub 3 (Brief 138, E7)

Branch `delegate/e7-fibres` (from `research-notes`), 14 Dec 2026. **Erdős Problem 7 is open; nothing here proves it.**
Labels: **paper** (proved here), **computed-float** (floating point; a guide only), **heuristic**. No Lean. Scripts in
`fibres-data/`. The bound is unchanged: **lcm ≥ 4,583,103,525** (Brief 127, paper + computed).

## Summary

* **Theorem F (paper, §2):** a valid hub-fibre theorem. The adversary must make *every* surviving hub fibre fail the
  per-fibre Theorem B. Theorem F turns this into a budget problem: if some w ≥ 0 has w·c ≥ 1 for every integer bad
  fibre vector c and w·α_h < y_h, no covering exists. This is the brief's route (i)/(ii) in exact form: a linear
  minorant is exactly such a w.
* **Hub 3 at 4,583,103,525 (computed-float): no such w exists.** Column generation over integer bad fibres reaches
  an LP value of **41.049 ≥ y_h = 41**. A distribution over bad fibres therefore fits inside the budgets, so no linear
  or LP certificate can exist, with Brief 130's best φ. The integer adversary found by MILP makes **40 of 41**
  fibres bad (heuristic pool). The one-fibre "spread" value +0.116 is real, but its margin is small: a fibre at the
  spread point is good only up to a scale of 1.18. Concentration is cheap. Moving 14 of the 19 values of the
  5-coordinate into one fibre's slabs ({3,5} pairs) kills that fibre at a cost of 14/240 of the {3,5} budget.
  The spread point spends 1/41 of every budget per fibre.
* **Hub 5: open (computed-float, not converged).** LP lower bounds are 18.10 (heuristic pool) and 16.30
  (column generation stopped by its time limit), against y_h = 19. Hub 7 was not run.
* Items 2 (soundness on the 421 small N), 3 (the other open n, exact pass, N₂) and 4 (exact sub-product minU,
  Janson) were **not done** in the time box.
* **Kill criterion met for hub 3.** Best values per method at 4,583,103,525: Theorem B with any φ gives Z(1) = −0.0105
  (Brief 130). For Theorem F with hub 3, the adversary LP reaches ≥ 41.05 against a target below 41, and the MILP
  makes 40 of 41 fibres bad. Theorem F with hub 5 is undecided (≥ 18.10 against 19).

## 1. Setting

Notation as in `beyond-bff.md` §1–4: N = ∏ p_i^{s_i}, an enlargement φ, block budgets α(I), y_i = p_i^{s_i} − α({i}).
Fix a hub h. Write O = [n] ∖ {h}. For a nonempty K ⊆ O, let β_K = α(K ∪ {h}): the blocks whose index set contains h,
by what is left after removing h.

## 2. Theorem F (paper)

**Theorem B′ (block-count form; paper).** Let X = ∏_{j∈O} X_j be finite, with a family of blocks (cylinders over a
single point of ∏_{j∈J} X_j, J ≠ ∅). Suppose there are at most b_J blocks with index set J. Put y_j = |X_j| − b_{{j}}.
If every y_j > 0, put u_J = b_J/∏_{j∈J} y_j. If Z(λu) > 0 on [0,1], the blocks do not cover X.
*Proof.* This is exactly the proof of Theorem B (`beyond-bff.md` §2–4, audited in `thmB-audit.md` §1b–1f). That proof
uses only the block counts, never the moduli. ∎

Call c ∈ ℤ_{≥0}^{2^{|O|}−1} **bad** if Theorem B′ fails for the fibre data b_J = α(J)·[|J| ≥ 2] + c_J, |X_j| = p_j^{s_j}.
"Fails" means some y_j − c_{{j}} ≤ 0, or Z(λu) ≤ 0 for some λ ∈ [0,1]. Otherwise c is **good**.
**Lemma F1 (paper).** Good is down-closed and bad is up-closed. *Proof.* Increasing c lowers each y_j and raises
each u_J. The region {Z(λu) > 0 on [0,1]} is down-closed in u (`thmB-audit.md` §1e). ∎

**Theorem F (paper).** Suppose y_i > 0 for all i, and some w ∈ ℝ_{≥0}^{2^{|O|}−1} satisfies (a) w·c ≥ 1 for every bad
integer c ≤ β, and (b) w·β < y_h. Then no family with distinct moduli > 1 dividing N covers ℤ.
*Proof.* Suppose a covering exists and enlarge by φ. Let S_h be the hub values with no slab {x_h = a}, so
|S_h| ≥ y_h. Take a ∈ S_h. The fibre {x_h = a} ≅ ∏_{j∈O} ℤ/p_j^{s_j} is covered by the traces of the blocks. A block
with index set I ∌ h traces to a block with the same index set. That gives α(I) of them, and for |I| = 1 they are the
slabs. A block with index set I ∋ h, I ≠ {h}, and h-coordinate a traces to a block with index set I ∖ {h}. Call
their number c_{I∖h}(a). No hub slab meets the fibre, since a ∈ S_h. So the fibre is covered, and by Theorem B′ the
vector c(a) is bad. Also c(a) ≤ β, and Σ_{a∈S_h} c(a) ≤ β, since each block has one h-coordinate. By (a),
y_h ≤ |S_h| ≤ Σ_a w·c(a) = w·Σ_a c(a) ≤ w·β < y_h. This is a contradiction. ∎

Remarks. (1) Theorem F needs no convexity. The adversary's concentration is exactly the question of whether
β ∈ y_h·conv(bad) + ℝ_{≥0}. By LP duality, a w as in Theorem F exists iff the LP max Σ x_c s.t. Σ x_c c ≤ β, x ≥ 0
(over bad integer c) has value < y_h. (2) Theorem B′ may be replaced fibre by fibre by any certificate that is
monotone in c (Lemma F1 is all that Theorem F uses).
(3) Restricting the LP to any subset of bad vectors gives a **lower bound** on its value. So "LP ≥ y_h on a pool"
proves (computed) that no w exists.

## 3. 4,583,103,525, φ = Brief 130's best (computed-float)

Here n = 3⁴·5²·7²·11·13·17·19, and y = (41, 19, 33, 9, 9, 12, 12).

| hub | y_h | spread Z(1) | spread margin (scale) | LP over a pool of integer bad fibres | MILP (pool) |
|---|---|---|---|---|---|
| 3 | 41 | +0.1158 | 1.179 | **≥ 41.049** (column generation, B&B pricing) | 40 |
| 5 | 19 | +0.1020 | 1.158 | ≥ 18.10 (random pool); CG stopped at 16.30 | 17 |
| 7 | 33 | +0.0715 | 1.216 | not run | — |

The fractional adversary over *real* bad points (`colgen.py`) needs only 0.981 of the budgets for hub 3.
An example of the integer adversary's cheap fibre types: {slab 5: 14, {5,7}: 6} (8 fibres). These kill the fibre
through y_5(a) = 5. The goodness test is a float λ-grid. Bad vectors in the pools are not re-checked exactly. So the
hub-3 negative is computed-float, not proved, but it holds by a margin (41.05 vs 41) that rounding at 1e-9 does not
explain.

**Obstruction.** Per-fibre Shearer has a small margin (scale 1.16–1.22) at the spread point. Killing a fibre by
concentrating its slab coordinate is much cheaper than spreading. So conditioning on one hub, with Theorem B per
fibre, cannot beat Shearer here, whatever the minorant. A proof would need a per-fibre certificate that does not
collapse when one coordinate loses most of its values, or a different φ chosen for the fibre problem. Theorem F
allows the latter (φ enters through α), but it was not searched.

## 4. Not done (left for a follow-up)

* φ optimised for Theorem F rather than Theorem B. Converged column generation for hubs 5 and 7. Exact (Fraction)
  re-checks of the pool vectors.
* Item 2: the soundness check of Theorem F on Brief 132's 421 N. Theorem F is a paper theorem, but the harness was
  not run.
* Items 3 and 4.

## Files (`fibres-data/`)

`thm.py` (copied from Brief 130), `phi_4583103525.txt` (Brief 130's best φ), `explore.py` (fibre goodness,
thresholds), `colgen.py` (fractional adversary, real points), `advmilp.py` (random integer pool, LP and MILP),
`advcg.py` (heuristic pricing; superseded), `cg_exact.py` (column generation with branch-and-bound pricing),
`price_bb.py`, `primal.py`, `adv_h3.out`, `adv_h5.out`.
