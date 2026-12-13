# Theorem B, audited by a hostile referee (Brief 132, E7)

Branch `delegate/e7-thmB-audit` (from `research-notes`), 14 Dec 2026. **Erdős Problem 7 is open; nothing here
proves it.** Subject: `beyond-bff.md` §1–4 (Theorem B) and §6 (the lcm ≥ 4,583,103,525 claim). Labels: **paper**,
**computed** (exact arithmetic; a guide until certified in Lean), **computed-bounded**. Scripts in
`notes/e7/thmB-audit-data/`; none of them imports Brief 127's code except where stated (`recert.py` regenerates
the recorded *template* rule list with `scan2.template`).

**Verdict: no counterexample, no gap that changes the result.** Every step is verified. Two points need a
sentence more than the note gives (G1, G2 below; both repaired here). The kill criterion is not met.

| Step | Verdict |
|---|---|
| §2 enlargement, block counting α_φ(I) | verified (paper) |
| §2 slabs, σ_i ≥ y_i, 𝒮 ≠ ∅ | verified (paper) |
| §3 independence on 𝒮, P(A_I) ≤ ū_I, dependency graph | verified (paper) |
| §4 Shearer with P(A) ≤ q | verified (paper); citation made precise (G1) |
| §4 Z(λ) > 0 on [0,1] suffices | verified (paper); the subset-positivity step made explicit (G2) |
| §5 N₀ numbers | reproduced exactly by independent code |
| §6 4,148 certificates | all re-certified by independent code (computed) |
| §6 enumeration | the list of 4,148 reproduced by two independent enumerators (computed) |
| brute-force falsification | 421 N, 0 violations; the guarantee is attained in 357 of them (computed-bounded) |

## 1. Proof audit (paper)

**1a. Block counting under an arbitrary φ.** A covering has one class per modulus, and the moduli are distinct
divisors m > 1 of N. Enlarging a (mod m) to a (mod φ(m)) gives a superset. The class mod φ(m) is a disjoint union of
exactly ∏_{i∈I} p_i^{s_i − v_i(φ(m))} blocks with index set I = supp φ(m). So the number of distinct blocks with
index set I is at most the sum of this quantity over the moduli m with supp φ(m) = I. α_φ(I) sums over **all**
divisors m > 1, used or not, so it is an upper bound. The two cases in the brief:

* *several m with the same φ(m)*: each contributes its own term; coinciding blocks are counted twice. That only
  makes α larger, so the upper bound is unaffected.
* *φ(m) with smaller support*: its blocks have index set supp φ(m) and are counted in α_φ(supp φ(m)), which is where
  the definition puts them. Nothing is lost. If this pushes α({i}) ≥ p_i^{s_i}, then y_i ≤ 0, and Theorem B
  assumes y_i > 0; `thmB.weights` returns "no bound" in that case.

Checked on explicit systems: `events.py` lists the actual blocks of 864 systems (greedy and random) under 12 maps φ
each, on 12 values of N. The count never exceeds α_φ(I).

**1b. Slabs.** Each slab value c at coordinate i comes from at least one block with I = {i}, so at most α_φ({i})
values are removed, and σ_i ≥ p_i^{s_i} − α_φ({i}) = y_i. If all y_i > 0, then 𝒮 = ∏ S_i ≠ ∅. A point of 𝒮 is in
no slab, so if the family covers, the blocks with |I| ≥ 2 cover 𝒮. ✔ (`events.py` checks σ_i ≥ y_i.)

**1c. Independence, P(A_I) ≤ ū_I, dependency graph.** Uniform measure on a product set: the coordinates are
independent. A_I = {x_I ∈ D_I} depends on x_I only. P(A_I) = |D_I ∩ ∏_I S_i| / ∏_I σ_i ≤ α_φ(I)/∏_I y_i, using
|D_I| ≤ α_φ(I) and σ_i ≥ y_i > 0. If every J in 𝒥 is disjoint from I, then σ(A_J : J ∈ 𝒥) ⊆ σ(x_{[n]∖I}), which is
independent of x_I. So A_I is independent of the σ-algebra of its non-neighbours. This is the strong
(mutual-independence) dependency graph that Shearer needs, not only pairwise independence. ✔

**1d. Shearer, the version used (G1).** The statement needed is:

> Let G be a dependency graph for events (A_v) in the strong sense of 1c, with P(A_v) ≤ q_v. If Z_W(−q) > 0 for
> every W ⊆ V, then P(⋂ Ā_v) ≥ Z_V(−q).

This is Shearer, *On a problem of Spencer*, Combinatorica 5 (1985) 241–245. A. D. Scott and A. D. Sokal, J. Stat.
Phys. 118 (2005) 1151–1261, state it in this form, with the polynomial Z_G(−p). (I do not cite theorem numbers:
I did not check them against the paper.) The note relies instead on the self-contained proof in `l410.md` §2 (iii),
which I checked line by line with the inequality:

* P(B_{W∪v}) = P(B_W) − P(A_v ∩ B_W) ≥ P(B_W) − P(A_v ∩ B_{W∖N}), since B_W ⊆ B_{W∖N};
* = P(B_W) − P(A_v)·P(B_{W∖N}) (independence, 1c) **≥ P(B_W) − q_v·P(B_{W∖N})**, since P(A_v) ≤ q_v and
  P(B_{W∖N}) ≥ 0. The direction is right: a smaller event probability can only help;
* the induction gives P(B_{W∖N})/P(B_W) ≤ Z_{W∖N}/Z_W. This needs Z_W > 0 and Z_{W∖N} > 0 for subsets;
* so P(B_{W∪v}) ≥ P(B_W)(1 − q_v Z_{W∖N}/Z_W) = P(B_W)·Z_{W∪v}/Z_W, by the recurrence
  Z_{W∪v} = Z_W − q_v Z_{W∖N(v)}. The sign is right: independent sets containing v avoid N(v).

Theorem B's one-line change ("P(A_v) ≤ q_v instead of equality") is therefore correct. ✔

**1e. Segment versus box (G2).** Shearer needs positivity of Z_W(−q) for **every vertex subset W**, at the one
point q = ū. It does not need positivity on the full box [0, ū], and it does not need it only for the whole graph.
The note tests the whole graph on the segment, λ ↦ Z_V(−λū), λ ∈ [0,1]. That suffices. `l410.md` §2 (ii) proves:
if Z_V(−λq) > 0 on [0,1], then Z_W(−q) ≥ Z_V(−q) > 0 for all W.
Proof, re-checked: on any initial interval where all Z_T(−λq) ≥ 0, we have Z_{T∪v} = Z_T − λq_v Z_{T∖N(v)} ≤ Z_T,
so Z_V ≤ Z_W. A first λ* at which some Z_W vanishes would force Z_V(−λ*q) ≤ 0, which is a contradiction. ✔
The point is that "Z(λ) > 0 on [0,1]" is a statement about the whole graph along the ray. It is not a statement
about one polynomial at λ = 1. The note's certificates test exactly the ray (Sturm count on [0,1] plus Z(1) > 0).
`subsets.py` checks the conclusion directly: 92,952 vertex subsets on 7 values of N, all W exhaustively where
there are ≤ 12 vertices, plus 400 random W at N₀. Z_W ≥ Z_V > 0 every time, 0 failures.

(Scott–Sokal also show that the region is down-closed, so segment and box positivity are equivalent. That is not
needed here.)

**1f. Conclusion of Theorem B.** P(no A_I) ≥ Z_V(−ū) = Z(1). Such points of 𝒮 are uncovered. There are at least
|𝒮|·Z(1) ≥ (∏ y_i)·Z(1) of them, using Z(1) > 0. ✔ `events.py` checks both inequalities on the 864 explicit
systems: uncovered points in 𝒮 ≥ |𝒮|·Z(1), and total uncovered ≥ ∏y·Z(1). 0 failures.

**1g. Assembling lcm ≥ 4,583,103,525.** Take an odd covering with lcm L; all moduli divide L. If L < 218,243,025,
Lean (`odd_covering_lcm_ge_218243025`) excludes it. Otherwise:
* if L is deficient, Σ1/m ≤ σ(L)/L − 1 < 1 (density, Lean);
* if ψ(L) < 1, BFF I excludes it (`bff1`, Lean);
* otherwise L is in the list of 4,148, and Theorem B with the recorded φ excludes it.

(σ(L) = 2L is inside the list's condition σ ≥ 2L, so it is covered.) ✔ The step that remains computed is
"the list is complete and every entry is certified"; see §3.

## 2. Brute-force falsification (computed-bounded; `falsify.py`, output `falsify_2_400.out`)

For **every N from 2 to 400** (odd and even, prime powers included), plus 105–735 and 945, 1575, 4725 from Brief 97,
plus 480, 504, 540, 600, 720, 840, 1080, 1260: 421 values in all.

* **minU** by CP-SAT (`minu.py`). Status OPTIMAL for 405 of the N. For the other 16 N there are two cases. Some
  have only the value of a system actually found, which is an upper bound on minU, so a guarantee above it would
  still be a real counterexample. For 945, 1575 and 4725 I used Brief 97's exact values.
* **Maps φ:** identity; BFF's φ for every choice of hub; 150 random **arbitrary** maps per N (each m sent to a random
  divisor > 1 of m, so not only rule sets); then an adversarial hill climb that **maximises** the guarantee over
  arbitrary φ. The best φ is re-certified exactly (Fractions + Sturm).
* **Result: 0 violations.** For all 50 N with a real covering (12, 24, 36, 40, 48, 60, …, 360, 480, …, 1260), the
  hypothesis fails for every φ tried, so no guarantee is claimed, as it must be. In 357 of 421 N the best guarantee
  **equals** minU exactly. Examples: all prime powers and most two-prime N, 375 (157 = 157), 525 (155), 735 (231).
  So the inequality is often tight but never crossed. Examples where it is not tight: 945 gives 179 against 191;
  1575 gives 296 against 314.

## 3. Enumeration completeness (computed; `enum3.c`, `brute.c`, `exact_list.py`)

Two new enumerators, written from the definitions:

* `enum3.c`: a DFS over factorisations with sound pruning. Extensions use only primes above the current largest
  prime, and the bound adds consecutive primes with infinite exponent. Consecutive primes dominate any other set of
  extra primes coordinatewise (larger x and abundancy each, smaller product). Both ψ and σ(n)/n increase in every
  coordinate, so the bound is an upper bound. The bound decreases in the next prime q, which justifies the `break`.
  The program aborts if the prime table runs out.
* `brute.c`: **no pruning**. A segmented sieve computes σ(n) (exact, 64-bit) and ψ(n) for **every odd n < 4,583,103,525**
  (4 min 9 s).

Both list n with σ(n) ≥ 2n and ψ ≥ 1 − 10⁻⁹ (long double). Then `exact_list.py` re-tests every listed n with
Fractions and integer σ.

* The DFS list and the brute list are **identical** on [1, 4,583,103,525): 4,352 n.
* Of these, 4,148 are in [218,243,025, 4,583,103,525). All have exactly ψ ≥ 1 (the minimum is ψ = 1.000003), and
  the list is **identical to Brief 127's 4,148**.
* The other 204 lie below N₀. That is exactly the number of leaves Lean's `go2_sound` closes by BFF II.
* The sieve also counts the odd non-deficient n below 4,583,103,525: there are 9,387,339. Every other odd n below
  the bound is deficient.

So every odd n < 4,583,103,525 falls into one of four cases: deficient, ψ < 1, one of the 204 below N₀, or one of
the 4,148. The only floating-point step is the 10⁻⁹ screen. Long double has relative error about 10⁻¹⁸ over at most
about 30 operations, so no n with ψ ≥ 1 can drop below 1 − 10⁻⁹.

**Re-certification** (`recert.py`): all 4,148 pass this audit's own Theorem B code, with the φ built from Brief 127's
recorded rules (4,134 BFF, 5 template, 9 explicit). **0 failures.** The smallest guarantee is
∏y·Z(1) ≈ 28,247 uncovered residues, at 2,492,565,075. At N₀, `thmB.py` reproduces Z exactly:
1 − (74978/69615)λ + (404674/3828825)λ² − (131/109395)λ³, with Z(1) = 105124/3828825.

## 4. Remarks for the coordinating chat

* The proof is sound as written. For a referee or Lean, add two sentences to `beyond-bff.md` §4: state Shearer
  in the ≤ form (1d) and point to `l410.md` §2 (ii) for subset positivity (1e).
* The guarantee is often attained exactly (357/421 small N). A sharper lower-bound method for small N would have to
  come from outside this family.
* Lean, item 1 of `beyond-bff.md` §9: the induction in 1d needs only P(A_v) ≤ q_v, the strong independence of 1c,
  and subset positivity, which comes from the ray via 1e. Nothing else.

## Files (`notes/e7/thmB-audit-data/`)

`thmB.py` (Theorem B for an arbitrary φ, exact), `minu.py` (CP-SAT minU), `falsify.py` + `falsify_2_400.out`,
`events.py` (explicit systems), `subsets.py` (subset positivity), `enum3.c`, `brute.c`, `exact_list.py`,
`recert.py`, `list_exact.txt` (the 4,148), `dfs_full_sorted.txt`, `brute_full.log`. Reproduce:

```
python3 falsify.py 2 400 15 150 105 135 165 189 315 375 495 525 585 693 735 945 1575 4725 480 504 540 600 720 840 1080 1260
python3 events.py 105 135 165 189 195 225 231 315 375 495 525 945 ; python3 subsets.py
gcc -O3 -o enum3 enum3.c && ./enum3 1 4583103525 200000000 d.txt && sort -n d.txt > dfs_full_sorted.txt
gcc -O3 -o brute brute.c -lm && ./brute 1 4583103525 b.txt && cmp b.txt dfs_full_sorted.txt
python3 exact_list.py dfs_full_sorted.txt 218243025 4583103525 ; python3 recert.py
```
