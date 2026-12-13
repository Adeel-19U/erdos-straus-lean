# Past 4,583,103,525? General enlargements, grouped coordinates, hub fibres (Brief 130, E7)

Branch `delegate/e7-beyond-2` (from `research-notes`), 14 Dec 2026. **Erdős Problem 7 is open; nothing here proves
it.** Labels: **paper** (proved here by hand), **computed** (exact rationals + Bernstein positivity), **computed-screen**
(floating point), **heuristic**. No Lean. Data and scripts: `beyond-bff-2-data/`.

## Summary

* **Kill criterion met: 4,583,103,525 = 3⁴·5²·7²·11·13·17·19 is NOT excluded.** The bound stays
  **lcm ≥ 4,583,103,525** (Brief 127, paper + computed). Best Z(1) per method at that n:

  | method | best Z(1) |
  |---|---|
  | Brief 127, "drop one prime" rules (heuristic search) | −0.0259 |
  | Theorem B, **any** enlargement φ (§1; descent + annealing, exact value) | **−785819/74961612 ≈ −0.01048** |
  | Theorem C, two primes merged into one coordinate (§2; every pair) | best −0.0195 (17·19), all worse |
  | hub-fibre conditioning, *optimistic spread case only* (§3; **not a proof**) | +0.116 (hub 3) |

* **New exact exclusions (computed): 6 of Brief 127's 10 float survivors below 2·10¹⁰** — 5,547,967,425,
  7,638,505,875, 16,804,712,925, 18,602,008,425, 18,987,143,175, 19,860,115,275 — by Theorem B with a general φ
  (Z(1) from 0.0023 to 0.0134, all Bernstein-certified). Left: 4,583,103,525, 13,749,310,575 (= 3·that),
  15,058,768,725, 16,643,902,275 (best Z(1) −0.0105, −0.0236, −0.0056, −0.0025).
* General φ also raises Z(1) at N₀ = 218,243,025 from 0.0770 (Brief 127) to **0.0954**.
* **Structural stall (computed-screen):** along 3^a·5^b·7^c·11·13·17·19 the best Theorem B value falls monotonically:
  0.0954 (3,2,1), 0.0573 (4,2,1), 0.0279 (3,2,2), −0.0105 (4,2,2), −0.0236 (5,2,2), −0.0280 (6,2,2), −0.0365 (4,3,2),
  −0.0641 (6,3,3), −0.0713 (8,4,3); adding 23 (and 29) to 3⁴5²7²·11·13·17·19 gives −0.070 (−0.063). So Theorem B,
  with any enlargement, cannot pass 4,583,103,525: every multiple in this family fails too. Progress needs a theorem
  that beats Shearer on the full dependency graph; §3 says where the slack is.

## 1. Theorem B with a general enlargement (paper)

Notation as in `beyond-bff.md` §1–4. Theorem B's proof uses only φ(m) ∣ m and φ(m) > 1 (the enlarged class is a
superset), so **any** such φ is allowed, chosen per modulus (per exponent vector), not per support.

**Lemma 1 (lowering an exponent without dropping a prime never helps).** Let φ, φ′ agree except at one modulus m, where
supp φ′(m) = supp φ(m) = I and φ′(m) ∣ φ(m). Then every α′ ≥ α, hence y′ ≤ y and ū′ ≥ ū coordinatewise, and
Z′(λ) ≤ Z(λ) whenever φ′ satisfies the hypothesis of Theorem B. *Proof.* Only α(I) changes, by the factor-of-blocks
∏_{i∈I} p_i^{s_i − v_i(φ′(m))} ≥ ∏_{i∈I} p_i^{s_i − v_i(φ(m))}. In the Shearer region Z is decreasing in each weight
(`l410.md` §2 (ii): Z_{T∪v} ≤ Z_T, and the derivative of Z in q_v is −Z_{V∖N[v]} < 0). ∎

So the search space is complete: for every divisor d > 1 of N choose a nonempty T(d) ⊆ supp(d) and keep the exponents
on T(d) (this covers dropping several primes, several hubs, and exponent-dependent choices). `opt.c` does coordinate
descent over all 2^{|supp d|} − 1 choices per divisor, then simulated annealing; its objective is the smallest Bernstein
coefficient of Z(λū) at degree 24 (a lower bound for min_{[0,1]} Z; a plain λ grid let the search exploit narrow
negative dips outside the Shearer region). Annealing never beat the descent at 4,583,103,525 (12 runs, T₀ from 10⁻⁴
to 4·10⁻³). `thm.py` recomputes everything exactly (Fractions) and certifies Z > 0 on [0,1] by positive Bernstein
coefficients (with degree elevation).

## 2. Theorem C: grouped coordinates (paper; computed: it does not help)

Partition the primes into groups G. Remove every block whose index set lies inside one group (for |G| = 1 these are
BFF's slabs). Let R_G ⊆ ∏_{i∈G} S_i be the surviving part of the group coordinate and x uniform on ∏_G R_G.

**Theorem C.** Let ζ_G = Z_G(1), the in-group Theorem B polynomial at λ = 1 (sets I ⊆ G, |I| ≥ 2, weights ū_I), and
suppose each Z_G(λ) > 0 on [0,1]. For index sets I meeting ≥ 2 groups put ū′_I = ū_I / ∏_{G∩I≠∅} ζ_G, and
W_K = Σ_{I : groups(I) = K} ū′_I. If all y_i > 0 and the independence polynomial of the groups with weights W
is positive on [0,1], no covering exists. *Proof.* |R_G| ≥ ζ_G ∏_{i∈G} σ_i by Theorem B inside G (the in-group events
have probability ≤ α/∏σ ≤ ū). Given x_{I∩G} = c, at most ∏_{i∈G∖I} σ_i points of R_G remain, so
P(x_{I∩G} = c) ≤ 1/(ζ_G ∏_{i∈I∩G} y_i), and P(A_I) ≤ ū′_I. A_I is a function of the groups it meets; events whose
group sets are disjoint are independent; events with the same group set merge into one event (union bound, weight W_K).
Shearer (Theorem A with P ≤ q) on the groups finishes. ∎

At 4,583,103,525 (with the §1 optimum, all 21 pairs merged one at a time) every merge is worse: best −0.0195, worst
−0.0996. Merging removes one Shearer vertex but inflates every crossing weight by 1/ζ_G and joins sets that were disjoint.

## 3. Hub fibres: where the slack is (heuristic; not a proof)

Condition on the coordinate x_h = a of one prime h. In the fibre, a block with index set I ∋ h becomes a block with
index set I ∖ {h}: pairs {h, j} become **slabs** (removed exactly) and sets {h,2,3}, {h,4,5}, adjacent in Theorem B,
become disjoint. If the c_I(a) blocks through h were spread evenly over the y_h fibres, the fibre version of Theorem B
would give Z(1) = +0.116 (h = 3), +0.102 (h = 5), +0.071 (h = 7) at 4,583,103,525 (`fibre_spread.py`).

**The gap.** The adversary chooses how the blocks through h are distributed over the fibres. The fibre bound
F(c) = ∏_j y_j(c)·Z(ū(c)) is multilinear in the counts c(a), and total uncovered ≥ Σ_a max(0, F(c(a))) only where the
fibre is in the Shearer region. A proof needs a linear minorant F ≥ μ₀ − μ·c on the whole box of per-fibre counts
(then uncovered ≥ y_h μ₀ − μ·α), or a convexity argument; neither is done. Without it, concentration can zero out the
pair terms Σ_a c_I(a)c_J(a) that make the gain. This is the most promising route found; it is open.

## 4. Checks (computed)

* `thm.py` reproduces Brief 127 at N₀ exactly (BFF's φ: Z(1) = 105124/3828825).
* `cross127.py`: on 96 of Brief 127's recorded rule sets (all S and T entries below 4,583,103,525, every 50th II
  entry) thm.py's exact Z(1) equals general.py's; 0 mismatches; opt.c's descent is never worse.
* `sanity.py`: on Brief 97's 14 small N with exact minU, the best certified ∏y·Z(1) over opt.c's choices and 200 random
  per-divisor φ never exceeds minU (0 violations; equality at 105, 135, 165, 189, 375, 525, 735).
* `certify.py` → `certify.out`: exact values for all 10 survivors (6 certified, 4 not).
* Not done: re-running the exact pass on [2·10⁹, 2·10¹⁰] (Brief 127's 16,997 + 51 + 65 float exclusions there are
  computed-screen only; with 4,583,103,525 open they do not move the bound).

## 5. For Lean (Brief 129's `slabCheck`)

Brief 129's rule format ("support S and v_a = 1 drops p_a") cannot express the new certificates. Lean needs φ as a list
of (exponent vector e, kept mask T) pairs, identity elsewhere, checked by `T ≠ 0 ∧ T ⊆ supp e`; Theorem B's proof is
unchanged (it uses only φ(m) ∣ m, φ(m) > 1). Files `cert/<n>.txt`: lines `D e_1 … e_k T mask` (exponents in the order
of the primes of n, mask bit i = i-th prime kept). All six new certificates have degree-3 or degree-4 Z.

## Files (`beyond-bff-2-data/`)

`opt.c` (search; guide only), `thm.py` (exact Theorems B and C, Bernstein), `certify.py`/`certify.out`, `cert/`
(per-n choices; `best_notcertified_*` are the best found where it fails), `cross127.py`, `sanity.py`,
`fibre_spread.py`.
