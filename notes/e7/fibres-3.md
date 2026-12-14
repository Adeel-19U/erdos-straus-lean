# Theorem F′ (integer packing) at 4,583,103,525: stated, proved, certificate form, soundness; not decided (Brief 145, E7)

Branch `delegate/e7-fibres-3` (from `research-notes`), 14 Dec 2026. **Erdős Problem 7 is open; nothing here proves it.**
Labels: **paper** (proved here), **computed** (exact arithmetic: Fractions, Bernstein/Sturm), **heuristic** (float
search; a guide only). No Lean. Scripts and outputs in `fibres-3-data/`. The bound is unchanged:
**odd covering ⇒ lcm ≥ 4,583,103,525** (Brief 127, paper + computed).

## Summary

| item | result |
|---|---|
| 1. Theorem F′ | **stated and proved** (paper, §1). "Bad" is exactly the negation of the per-fibre Theorem B′ hypothesis; reduction to minimal bad vectors is valid. |
| 2. Exact certificate form | **Theorem F″** (paper, §2): any monotone superadditive F with F ≥ 1 on bad vectors and F(β) < y_h excludes N. Chvátal–Gomory functions F(v) = Σ μ⌊u·v/t⌋ are such F, and iterated CG functions are complete in principle (Chvátal 1973). Exact checkers: `thmFp.py` (small N, complete minimal-bad list), `certF.py` (any n, box branch-and-bound with exact goodness). |
| 3. Soundness on the 421 N | **0 violations** (computed, `harnessFp_noclimb.out`): 19,908 (N, φ, hub) triples, 12,309 claims on 359 N, none on the 50 covering N. On these small N the rank-1 F″ certificate adds **no** claim beyond Theorem F. |
| 4. 4,583,103,525 | **not excluded, not killed.** The complete rank-1 single-coordinate CG family **cannot certify** hub 5 (Brief 130 φ and Brief 143's tuned φ) or hub 7: exactly checked pools give a feasible strengthened-LP value **19.00007, 19.00012 ≥ 19** and **33.057 ≥ 33** (computed). Best integer packing found: **17 of 19** at hub 5 (exactly checked, `packcheck_h1.out`); an upper bound below 19 is not proved. Hub 3 not run. |

**Kill criterion: not met, and not passed.** No packing of y_h bad fibres was found at any hub, so Theorem F′ is not
dead at this n. But the obvious exact certificate (single-coordinate CG cuts) is dead at hubs 5 and 7, and an exact
integer bound needs a stronger certificate (multi-coordinate CG cuts or branch-and-price, §4). Nothing new is proved
about 4,583,103,525; the larger n and N₂ were not attempted.

## 1. Theorem F′ (paper)

Notation as in `fibres.md` §1–2: n = ∏ p_i^{s_i}, an enlargement φ, block budgets α(I), y_i = p_i^{s_i} − α({i}), hub
h, O = [n] ∖ {h}, β_K = α(K ∪ {h}) for nonempty K ⊆ O. For c ∈ ℤ_{≥0}^{2^{|O|}−1}, c is **good** if Theorem B′
(`fibres.md` §2) holds for the fibre data b_J = α(J)·[|J| ≥ 2] + c_J, |X_j| = p_j^{s_j}, b_{{j}} = α({j}) + c_{{j}}:
y′_j = p_j^{s_j} − α({j}) − c_{{j}} > 0 for every j ∈ O, and Z(λu) > 0 on [0, 1] with u_J = (α(J) + c_J)/∏_{j∈J} y′_j
(|J| ≥ 2). Otherwise c is **bad**. So "bad" is word for word the negation of the Theorem B′ hypothesis.

**Theorem F′.** Suppose y_i > 0 for every i, and there are **no** y_h bad integer vectors c(1), …, c(y_h) with
Σ_a c(a) ≤ β (coordinatewise). Then no family of congruences with distinct moduli > 1 dividing n covers ℤ.

*Proof.* Suppose one does, and enlarge by φ (`beyond-bff.md` §1). Let S_h be the hub values carrying no hub slab;
there are at most α({h}) hub slabs, so |S_h| ≥ y_h. For a ∈ S_h, the fibre {x_h = a} ≅ ∏_{j∈O} ℤ/p_j^{s_j} is covered by
traces: a block with index set I ∌ h gives a block with index set I (α(I) of them, slabs for |I| = 1); a block with
index set K ∪ {h} and h-coordinate a gives a block with index set K. Let c_K(a) be the number of the latter. No
hub slab meets the fibre. So the fibre is covered by at most b_J = α(J)[|J|≥2] + c_J(a) blocks of index set J
(|J| ≥ 2) and α({j}) + c_{{j}}(a) slabs in coordinate j; by Theorem B′ (contrapositive) c(a) is bad. Each block has a
single h-coordinate, so Σ_{a∈S_h} c_K(a) ≤ β_K. Any y_h of the a ∈ S_h give a family the hypothesis forbids. ∎

**Lemma (minimal vectors; paper).** If such a family exists, one exists with every c(a) a minimal bad vector.
*Proof.* Bad is up-closed (Lemma F1, `fibres.md` §2). Below every bad c ≤ β there is a minimal bad c′ ≤ c (finite
poset). Replacing c(a) by c′(a) keeps each vector bad and lowers the sum. ∎

Theorem F (`fibres.md`) is the LP relaxation of F′: a w as in Theorem F gives y_h ≤ Σ w·c(a) ≤ w·β < y_h.

## 2. Exact certificates: Theorem F″ (paper)

**Theorem F″.** Let F: {v ∈ ℤ^D : 0 ≤ v ≤ β} → ℝ be nondecreasing and superadditive (F(u + v) ≥ F(u) + F(v)
whenever u + v ≤ β, F(0) ≥ 0). If F(c) ≥ 1 for every bad c ≤ β and F(β) < y_h, the hypothesis of Theorem F′ holds,
so no covering with lcm | n exists.
*Proof.* For a family as in F′: y_h ≤ Σ_a F(c(a)) ≤ F(Σ_a c(a)) ≤ F(β) < y_h. ∎

*Certificate class.* For μ ≥ 0, u ∈ ℚ_{≥0}^D, t > 0, v ↦ μ⌊u·v/t⌋ is nondecreasing and superadditive
(⌊x + y⌋ ≥ ⌊x⌋ + ⌊y⌋), and so is a nonnegative sum of such terms. A linear F(v) = w·v (w ≥ 0) is also allowed and recovers
Theorem F. Nested floors (rank-k Chvátal–Gomory functions) are also monotone and
superadditive; by Chvátal's theorem (1973) the CG closure of finite rank of the packing program
max Σ x_c s.t. Σ x_c c ≤ β, x ∈ ℤ_{≥0} is its integer hull, so **some** F″ certificate exists whenever the integer
packing is < y_h (completeness in principle; the rank may be large).

*Checking (computed, exact).* (1) F(β) < y_h in Fractions. (2) F ≥ 1 on all bad c ≤ β. For small N,
`thmFp.py` enumerates every minimal bad vector exactly (`thmF.minimal_bad`) and checks F ≥ 1 on each; monotonicity
of F and up-closure of bad give the rest. For large n, `certF.check` runs a box branch-and-bound on [0, β]: a box
[lo, hi] is closed if F(lo) ≥ 1, or if hi is good (exact `thmF.Fibre.good`; good is down-closed). A bad point box
with F < 1 is returned as a counterexample, which makes it an **exact pricing oracle** for column generation.

## 3. Soundness on Brief 132's 421 N (computed)

`harnessFp.py` is Brief 143's `harnessF.py` with Theorem F replaced by the rank-1 single-coordinate F″ certificate
(`thmFp.certify_Fp`: rows Σ_c x_c ⌊c_k/t⌋ ≤ ⌊β_k/t⌋ for every coordinate k and every t in the complete set
{⌊β_k/(q+1)⌋ + 1}, solved over the complete minimal-bad list; the dual is rationalised and normalised, then checked
exactly). Same maps as Brief 143 (identity, BFF per hub, 20 random per N, every hub). Result (`harnessFp_noclimb.out`,
107 s): **19,908 triples, 12,309 exact claims on 359 N, 0 on the 50 N with a covering.** Every claimed N has minU > 0
as in Brief 143 (the same 12 N without a Brief 132 CP-SAT proof are covered by Theorem B or by Brief 143's CP-SAT
run at 330). **On these N, F″ (rank 1, single-coordinate) excludes nothing Theorem F does not** (0 extra claims).
The adversarial φ-climb was not re-run.

## 4. 4,583,103,525 (computed + heuristic)

n = 3⁴·5²·7²·11·13·17·19, y = (41, 19, 33, 9, 9, 12, 12). All 63 fibre coordinates have β > 0, and several are tiny
(hub 5: β = 1 for {13}, {17}, {19}, {17,19}; β = 6 for {11} and the {11,·} pairs).

**4a. Single-coordinate CG certificates fail (computed).** `cgcert.py` runs column generation on the strengthened LP
(complete single-coordinate CG rows), with heuristic pricing first and `certF.check` as exact pricing. At each
(φ, hub) below the heuristic pricing alone pushes the pool value to ≥ y_h. `cglpcheck.py` then rechecks: every
pool column is bad exactly, and the rationalised, scaled primal satisfies every strengthened row exactly. By LP
duality, a feasible value ≥ y_h means **no** F(v) = Σ λ_{kt}⌊v_k/t⌋ certificate exists.

| φ | hub | y_h | plain LP (Brief 143) | strengthened LP, exact feasible value | pool |
|---|---|---|---|---|---|
| Brief 130 | 5 | 19 | 19.0018 | **19.000066** | 1,722 (`cgpool_h1_phi130.npy`) |
| Brief 143 tuned (r2) | 5 | 19 | 19.0517 | **19.000115** | 645 (`cgpool_h1_tuned_r2.npy`) |
| Brief 130 | 7 | 33 | 33.3455 | **33.0567** | 1,956 (`cgpool_h2_phi130.npy`) |

The cuts do bite (hub 7: 33.35 → 33.06; on the old pools the strengthened value is 18.99 and 32.73), but column
generation closes the gap again. The exact pricing (`certF.check`) was never reached: heuristic pricing kept finding
columns until the value passed y_h.

**4b. Integer adversary (heuristic search, exact check).** `dive.py` (residual diving: CG on the residual budget,
round down, subtract) packs **17** bad fibres at hub 5 (Brief 130 φ); `packcheck.py` confirms all 17 are bad and sum
≤ β exactly. The diving residual bound sat at 18.4–18.9 throughout, which suggests (heuristic) an integer optimum of
17 or 18. Hub 7 keeps Brief 143's pool value 30 (bound 31 on the pool). No packing reaches y_h anywhere.

**Where the integer gap lives (heuristic reading of the LP solution).** Many LP columns use most of one budget
({3,11}: 238/240 at x = 0.895; {3,13}: 238/240 at 0.31; {3,7,11,13,17}: 1897/1920; …). Each can be used at most once
in an integer packing, and they conflict pairwise across *different* coordinates. Single-coordinate CG rows cannot see
that; cuts on sums of coordinates (u = e_k + e_l + …, t ≈ half the combined budget) or rank-2 cuts can.

## 5. What is left

1. **Multi-coordinate CG separation**: given the LP point x*, find u ∈ {0,1}^D (or small integers) and t with
   Σ_c ⌊u·c/t⌋ x*_c > ⌊u·β/t⌋ (a small MIP, or greedy over pairs/triples of scarce coordinates). Then iterate CG with
   `certF.check` as the exact pricing oracle (`certF` already accepts general u).
2. Or **branch-and-price** on the integer program, branching on the near-full-budget column types, with exact pricing
   by `certF.check`.
3. If 1–2 certify hub 5 or 7: 13,749,310,575, 15,058,768,725, 16,643,902,275, then the exact pass to N₂.
   A Lean certificate would need: the minimal-bad enumeration (or the box B&B) as a decidable kernel computation
   with exact Z positivity (Bernstein, as in the `gCheck` certificates), plus the F″ inequalities as rational data.
   The 63-dimensional box B&B is likely too large for the kernel; a reflected checker would be needed.

## Files (`fibres-3-data/`)

`thmFp.py` + `harnessFp.py` + `harnessFp_noclimb.out` (§3); `certF.py` (certificate checker, exact pricing),
`cgcert.py` + `cgcert_h1.out`, `cgcert_h1_tuned.out`, `cgcert_h2.out`, `cgpool_*.npy` (§4a);
`cglpcheck.py` + `cglpcheck_h1.out`, `cglpcheck_h1_tuned.out`, `cglpcheck_h2.out` (exact negatives);
`dive.py`, `pack_h1_s1.npy`, `packcheck.py`, `packcheck_h1.out` (§4b). Pool layout as in Brief 143 (63 × P, row
k = fibre index set K = k+1 as bits over the non-hub primes).

Reproduce: `python3 harnessFp.py 20 none` (~2 min); `python3 cglpcheck.py 4583103525 ../fibres-2-data/phi_4583103525.txt 1
cgpool_h1_phi130.npy` (also h = 2 with `cgpool_h2_phi130.npy`; tuned: `../fibres-2-data/phi_tuned_h1_r2.txt 1
cgpool_h1_tuned_r2.npy`); `python3 packcheck.py 4583103525 ../fibres-2-data/phi_4583103525.txt 1 pack_h1_s1.npy`.
