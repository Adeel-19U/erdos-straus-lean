# Theorem F audited, hubs 5 and 7, φ tuned for F, exact sub-products — 4,583,103,525 stands (Brief 143, E7)

Branch `delegate/e7-fibres-2` (from `research-notes`), 14 Dec 2026. **Erdős Problem 7 is open; nothing here proves it.**
Labels: **paper** (proved here), **computed** (exact arithmetic: Fractions, Bernstein/Sturm; a guide until in Lean),
**computed-bounded**, **heuristic** (float search; a guide only). No Lean. Scripts and outputs in `fibres-2-data/`.
The bound is unchanged: **odd covering ⇒ lcm ≥ 4,583,103,525** (Brief 127, paper + computed).

## Summary

| item | result |
|---|---|
| 1. Soundness of Theorem F | **0 violations** on Brief 132's 421 N (computed). 19,908 (N, φ, hub) triples, 12,309 exact exclusion claims on 359 N; every excluded N has minU > 0. Adversarial φ-climbs on 47 of the 50 covering N never make the LP drop below y_h. Theorem F excludes N = 330 (minU = 3, CP-SAT OPTIMAL), which Theorem B does not exclude with any φ tried here or in Brief 132. |
| 2. Hubs 5, 7 at 4,583,103,525 (Brief 130's φ) | **no certificate exists** (computed). Exactly-checked pools of bad fibres give a feasible LP value of **19.0018 ≥ y₅ = 19** and **33.345 ≥ y₇ = 33**. |
| 3. φ tuned for Theorem F | **no certificate** (computed). Hub 5: two rounds of tuning, then re-converged CG: 19.007 and 19.052 ≥ 19. Hub 3: 41.90 ≥ 41. Tuning moves the pool value, but the adversary re-adapts each time. |
| 4. Exact sub-products (Theorem S, paper) | **fails by far** (computed). It needs minU(3⁴5²) ≥ 797 or minU(3⁴7²) ≥ 2195. The exact values are **minU(2025) = 539** and **minU(3969) = 1361**, exactly Theorem B's guarantees. |
| 5. Next n / N₂ | not applicable (4,583,103,525 does not fall). |

**Kill criterion met:** items 2–4 all fail. Margins: see §6. The LP form of this family cannot work at this n. The
**integer** form (Theorem F′, §5) is not excluded: over the same pools, the integer adversary packs only 17 bad fibres
for hub 5 (needs 19) and 30–31 for hub 7 (needs 33). That integrality gap is the one opening left (heuristic).

## 1. Soundness harness for Theorem F (computed; `thmF.py`, `harnessF.py`)

`thmF.py` checks Theorem F (`fibres.md` §2) exactly, for an arbitrary φ and hub h. It uses only Brief 132's
independent `thmB.py` (α, Z, Sturm).

1. All y_i > 0.
2. Enumerate **every minimal bad c ≤ β** exactly. For each prefix (c₁..c_{d−1}), bisect the least bad value of the
   last coordinate. Badness is up-closed (Lemma F1), so this threshold describes the bad set completely, and a
   vector is minimal iff lowering any earlier coordinate by one raises the threshold. Goodness is decided exactly:
   y′_j > 0, plus Bernstein positivity, with Sturm as the fallback.
3. Solve the LP max Σx s.t. Σ x_c c ≤ β (HiGHS). Rationalise the dual w (w ≥ 0), rescale so that min w·c = 1 over the
   minimal bad c, and accept only if **w·β < y_h exactly**. By up-closure, w·c ≥ 1 on the minimal bad vectors
   gives w·c ≥ 1 on all bad c ≤ β.

Run (`harnessF_noclimb.out`): 421 N with minU from `falsify_2_400.out`. The maps φ were the identity, BFF's φ for
every hub and 20 random arbitrary maps per N, each with every hub. Totals: 19,908 triples, **12,309 exact exclusion
claims on 359 N, 0 on the 50 N with a covering.** 137 of the claims (on 16 N) are for a φ under which Theorem B
fails. 12 of the claimed N have no CP-SAT proof of minU > 0 in Brief 132. For 11 of them Theorem B certifies
minU > 0. For the twelfth, **330 = 2·3·5·11**, a new CP-SAT run proves **minU = 3 (OPTIMAL)**. So every claim is
correct, and at 330 Theorem F is strictly stronger than every Theorem B certificate known.

Adversarial climb (`harnessF_climb.out`, identity and BFF starts). For each covering N and each hub, a hill climb over
arbitrary φ **maximises y_h − LP**; a positive value would be a claim. It covered 47 of the 50 covering N; 840, 1080
and 1260 were cut by the time limit and are covered only by the 23-map pass. The maximum reached is **0.0000** (at
372, where LP = y_h). It is never positive, so there are 0 violations.

*A bug the harness caught (fixed).* The first version returned "no bad fibre" when β = 0, without testing c = 0. That
gave a false claim at N = 84 (hub 7, a random φ where every block avoids the hub, but the fibre with c = 0 is already
covered). The fix: when β = 0, test c = 0. The theorem was not at fault: c = 0 is bad, so condition (a) cannot hold.
A first climb that optimised in the wrong direction was discarded and re-run.

## 2. Hubs 5 and 7 at 4,583,103,525, Brief 130's φ (computed)

n = 3⁴·5²·7²·11·13·17·19 and y = (41, 19, 33, 9, 9, 12, 12). `cgfast.py` is column generation with randomised greedy
pricing on min_λ Z (float), followed by bisection to a minimal bad vector. Pricing is heuristic. That does not matter
for the negative direction: **any** set of bad vectors gives a lower bound on the LP value (`fibres.md` §2, Remark 3).
`exactcheck.py` then makes this exact:

* It recomputes α and β from an explicit map m ↦ φ(m) with Brief 132's code and asserts agreement with the float
  setup.
* It checks each pool vector **bad and ≤ β exactly**.
* It rationalises the LP primal x and scales it to satisfy Σ x_c c ≤ β exactly.

| hub | y_h | pool (all exactly bad) | exact feasible LP value | certificate |
|---|---|---|---|---|
| 5 | 19 | 1,673 (`pool_h1_phi130.npy`) | **19.0018** | impossible |
| 7 | 33 | 1,762 (`pool_h2_phi130.npy`) | **33.3455** | impossible |
| 3 | 41 | Brief 138's saved pool (1,013) | 40.784 (this pool only; Brief 138's float CG reached 41.049) | see §3 |

By LP duality, an LP value ≥ y_h means no w satisfies (a) and (b) of Theorem F. The hub-5 margin is tiny (0.002),
which is why item 3 was tried.

## 3. φ tuned for Theorem F (heuristic search, computed verdicts)

`tunephi.py` does a local search over φ (one divisor's target mask at a time). The proxy score is the pool LP minus
y_h(φ), using the previous pool re-filtered for the new φ plus one pricing round. `cgfast.py` then re-converges.

| hub | φ | proxy after tuning | re-converged pool, exact | verdict |
|---|---|---|---|---|
| 5 | `phi_tuned_h1_r1.txt` (10 moves) | −0.194 | 19.0074 ≥ 19 (878 vectors; pool not kept, log `cg_tuned_h1.out`) | impossible |
| 5 | `phi_tuned_h1_r2.txt` (+7 moves) | −0.121 | **19.0517 ≥ 19** (804 vectors, `pool_h1_tuned_r2.npy`) | impossible |
| 3 | `phi_tuned_h0.txt` (5 moves) | −2.73 | **41.902 ≥ 41** (216 vectors, `pool_h0_tuned.npy`) | impossible |

Pattern: each φ change opens a gap against the *old* pool. A few dozen new columns close it again, with the LP value
landing at y_h + 0.01 to 0.9. The adversary's cheap kills (concentrating one slab coordinate into a fibre, as found
in `fibres.md` §3) survive every φ tried. This is a search, not a proof that no φ works.

## 4. Exact sub-products: Theorem S (paper) and its numbers (computed)

**Theorem S (paper).** Let n = A·B with gcd(A, B) = 1, and G the primes of A. Let φ be an enlargement with
φ(m) | A ⇔ m | A. Let U ≤ minU(A), the least number of residues mod A left uncovered by a system with one class per
divisor > 1 of A. For j ∈ B put y_j = p_j^{s_j} − α({j}). Take super-coordinates {G} ∪ B and, for a class with
φ(m) = d_G·d_B (d_B > 1), the weight

  q = min(1, (A/d_G)/U)^{[d_G>1]} · ∏_{j | d_B} p_j^{s_j−v_j}/y_j.

Let u_K be the sum of q over the classes with super-index set K, where |K| ≥ 2 and K = {G, j} counts. If all y_j > 0
and Z(λu) > 0 on [0,1], there is no covering with moduli dividing n.

*Proof.* The moduli dividing A are distinct divisors of A. The points of ℤ/A they leave uncovered form T, with
|T| ≥ minU(A) ≥ U, because extra classes only cover more. By the condition on φ, no other class becomes a block
inside A. Take the uniform measure on T × ∏_{j∈B} S_j (slab survivors, |S_j| ≥ y_j). Its coordinates x_G, x_j are
independent. Split the class mod φ(m) into its blocks. Their G-parts lie in one class mod d_G of ℤ/A, which has
A/d_G points, so P(x_G in it) ≤ min(1, (A/d_G)/|T|). The B-parts number ∏ p^{s−v}, each of probability ∏ 1/σ_j.
So P(class hit) ≤ q. Events on disjoint super-index sets are independent, so Shearer applies as in `thmB-audit.md`
§1c–1f. ∎

At 4,583,103,525 with Brief 130's φ, made to fix the moduli of A (`thmS.py`):

| A | Theorem S needs U ≥ | minU(A) exact | how |
|---|---|---|---|
| 3⁴·5² = 2025 | 797 | **539** | Theorem B (identity φ) certifies ≥ 539 exactly; CP-SAT finds a system leaving 539 |
| 3⁴·7² = 3969 | 2195 | **1361** | Theorem B ≥ 1361 exactly; CP-SAT system leaving 1361 |

So exact minU equals Theorem B's guarantee on both sub-products (as Brief 132 found for most two-prime N). Even exact
values are far below the thresholds. The loss is structural. A cross block whose G-part lies in a small class
mod d_G (d_G = 3: 675 points of 2025) gets weight min(1, 675/539) = 1, while Theorem B/C pays about 27/41 on the
slab-product scale. Using T as a hub (Theorem F with the sub-product as hub) loses the same way: its trace budgets
scale with A/d_G against y_G = minU(A). **Sub-products are not a route at this n.**

## 5. What is left: the integer form (Theorem F′)

**Theorem F′ (paper; same proof as Theorem F).** If all y_i > 0 and there is no family of y_h bad integer vectors
c(1..y_h) ≤ β with Σ c(a) ≤ β, then no covering with lcm | n exists. Proof: the fibres a ∈ S_h give such a family
(`fibres.md` §2).

Theorem F is the LP relaxation of F′. Over the pools of §2, the integer adversary (`milppool.py`, HiGHS) gives:

| hub | y_h | LP over pool | integer adversary over pool |
|---|---|---|---|
| 5 | 19 | 19.00 | **17** (optimal on the pool) |
| 7 | 33 | 33.35 | **30** (bound 31 on the pool, time limit) |
| 3 | 41 | 41.05 | 40 (Brief 138) |

This is **heuristic**: a pool-restricted MILP is a lower bound for the adversary, not an upper bound. Certifying F′
needs an exact bound on the integer packing over *all* bad vectors, for example branch-and-price with exact pricing
plus a proven dual bound. It was not attempted. The gap of 2–3 fibres at hubs 5 and 7 is the only signal from this
family that 4,583,103,525 might be within reach.

## 6. Margins at 4,583,103,525 (kill-criterion report)

* Theorem B, any φ: Z(1) ≈ −0.0105 (Brief 130).
* Theorem F (LP), Brief 130's φ: hub 3 ≥ 41.05/41 (float, Brief 138); hub 5 ≥ 19.0018/19; hub 7 ≥ 33.35/33 (exact).
* Theorem F (LP), tuned φ: hub 5 ≥ 19.05/19; hub 3 ≥ 41.90/41 (exact pools).
* Theorem S: needs minU ≥ 797 / 2195; exact 539 / 1361.
* **Can any variant of this family work here?** The LP version (any linear minorant, any φ found) cannot: the LP
  sits at y_h + 0.002 to 0.9 every time. Sub-products cannot. The integer version F′ is the only variant not ruled
  out, and it needs an exact integer-packing bound (§5).

## Files (`fibres-2-data/`)

`thmF.py` (exact Theorem F certificate), `harnessF.py` + `harnessF_noclimb.out`, `harnessF_climb.out` (item 1);
`cgfast.py`, `exactcheck.py`, `cg_h1.out`, `cg_h2.out`, `pool_h1_phi130.npy`, `pool_h2_phi130.npy` (item 2);
`tunephi.py`, `phi_tuned_h1_r1.txt`, `phi_tuned_h1_r2.txt`, `phi_tuned_h0.txt`, `tune_*.out`, `cg_tuned_*.out`,
`pool_h1_tuned_r2.npy`, `pool_h0_tuned.npy`, `pool_tuned_h*.npy` (item 3); `thmS.py`, `minu2025.py` (item 4);
`milppool.py` (§5); `phi_4583103525.txt` (Brief 130's φ, copied). Pools are 63 × P arrays. Row k is fibre index set
K = k+1, as bits over the non-hub primes in increasing order.

Reproduce: `python3 harnessF.py 20 none` (~2 min); `python3 exactcheck.py 4583103525 phi_4583103525.txt 1
pool_h1_phi130.npy` (and h = 2 with `pool_h2_phi130.npy`); `python3 exactcheck.py 4583103525 phi_tuned_h1_r2.txt 1
pool_h1_tuned_r2.npy`; `python3 exactcheck.py 4583103525 phi_tuned_h0.txt 0 pool_h0_tuned.npy`;
`python3 thmS.py 4583103525 phi_4583103525.txt 0,1 797`.
