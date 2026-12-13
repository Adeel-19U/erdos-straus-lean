# BFF 1987 condition II, checked independently (Brief 105, E7)

Branch `delegate/e7-bff` (from `research-notes` 30029cd), 13 Dec 2026. **Erdős Problem 7 is open; nothing here
proves anything about it.** Labels: **paper** (argued here, by hand), **lit** (stated in a paper), **computed**
(exact rational arithmetic, a guide not a proof), **heuristic**. No Lean in this brief.

Sources, read from the page images today:

* [BFF I] M. A. Berger, A. Felzenbaum, A. S. Fraenkel, *Necessary condition for the existence of an incongruent
  covering system with odd moduli*, Acta Arith. 45 (1986) 375–379 (matwbn `aa4549.pdf`).
* [BFF II] same authors, *… with odd moduli II*, Acta Arith. 48 (1987) 73–79 (matwbn `aa4816.pdf`). Statement §1
  (eqs. 1.8–1.11), Lemma, Proposition and proof §2, Figure 1, Corollary.

Equation numbers "(II.2.17)" refer to BFF II §2 eq. (17), etc.

**Verdict.** The proof is correct, with one step that is stated without justification (the "Assumption", gap G1
below). I fill it for every labelling with 3 ∉ {p₂, …, p₅}, which covers p₁ = 3 and so every case used in the lcm
scan. Two further points (G2, G3) are presentation only. The computation of Brief 103 is reproduced by a fresh
implementation: **no odd lcm below 218,243,025 survives** and **g(11,486,475) = 2713/1430 ≈ 1.8972** (computed).

---

## 0. Statement

Let an odd covering have distinct moduli m_j > 1 and lcm N = ∏_{i=1}^n p_i^{s_i} (distinct odd primes, any
labelling, n ≥ 5). Put

* w̄ = (p₁^{s₁} − 1)/((p₁−2)p₁^{s₁} + 1), z̄₁ = (p₁^{s₁−1} − 1)/((p₁−2)p₁^{s₁} + 1),
* z̄_i = (p_i^{s_i} − 1)/((p_i−3)p_i^{s_i} + 2) for i ≥ 2,
* g₁(w,z) = (1+w)∏_{i≥2}(1+z_i) − w − (1+w−z₁)Σ_{i≥2} z_i,
* g(w,z) = g₁(w,z) − z₁z₂z₃z₄z₅(z₂⁻¹ + 2z₃⁻¹ + 3z₄⁻¹ + 3z₅⁻¹).

**Theorem (BFF II, with G1 filled).** If 3 ∉ {p₂,…,p₅}, then g(w̄, z̄) ≥ 2. *(lit + paper)*

BFF I is the same scheme without steps 2 and 6–7 below: ψ(N) = ∏(1+x̄_i) − Σx̄_i − 1 ≥ 1 with
x̄_i = (p_i^{s_i}−1)/((p_i−2)p_i^{s_i}+1). I re-checked BFF I's proof too (§8).

## 1. From residue classes to product sets *(paper)*

By CRT, ℤ/N ≅ ∏_i ℤ/p_i^{s_i}; write x ↦ (x mod p_i^{s_i})_i and 𝒫 = ∏ ℤ/p_i^{s_i}, |𝒫| = N. A class a (mod m),
m ∣ N, m = ∏ p_i^{t_i}, is the product set R = ∏_i {c ∈ ℤ/p_i^{s_i} : c ≡ a mod p_i^{t_i}}, with
|π_i(R)| = p_i^{s_i−t_i} and |R| = N/m. Hence:

* the covering gives a family Γ of product sets covering 𝒫;
* distinct moduli ⇔ distinct cardinalities (|R| = N/m determines m); m > 1 ⇔ R ≠ 𝒫;
* ind(R) := {i : π_i(R) ≠ π_i(𝒫)} = {i : t_i ≥ 1} = the primes dividing m.

BFF state the Proposition for "aligned boxes" Φ(n; p) in ℤⁿ and pass to cyclic groups in the Corollary ("exactly as
in [1]"). The proof below never uses alignment, only that each set is a product set whose i-th projection has size
a power of p_i. So it applies to the CRT picture directly (this is BFF I's class Λ). **(G3: presentation only.)**

## 2. Enlargement Γ → Γ* *(paper; BFF II eq. 2.7)*

For each R ∈ Γ with modulus p₁·p_i^k (i ≥ 2, 1 ≤ k ≤ s_i) replace π₁(R) by π₁(𝒫). The new set R* is the class
a (mod p_i^k): still proper, contains R, so Γ* still covers. Moduli of Γ*:

* modulus p_i^k (i ≥ 2): at most **two** sets (the original and one enlarged);
* modulus p₁p_i^k: **none**;
* any other modulus: at most one.

(R* may coincide with a set already in Γ; then there is one fewer. Only upper bounds are used.)

## 3. Blocks and α(I) *(paper; eq. 2.9)*

Split a set R ∈ Γ* with ind(R) = I into **blocks** {c}×∏_{i∉I}π_i(𝒫), c ∈ ∏_{i∈I}π_i(R). Each block B has
ind(B) = I (since s_i ≥ 1) and |B| = ∏_{i∉I} p_i^{s_i}. Blocks of the same I are equal or disjoint. R with modulus
∏_{i∈I} p_i^{k_i} (1 ≤ k_i ≤ s_i) gives ∏_{i∈I} p_i^{s_i−k_i} blocks. Summing over the moduli allowed by §2:

* I = {i}, i ≥ 2: α = 2·Σ_{k=1}^{s_i} p_i^{s_i−k} = 2(p_i^{s_i}−1)/(p_i−1);
* I = {1, i}, i ≥ 2: k₁ ≥ 2 only, α = (p₁^{s₁−1}−1)/(p₁−1) · (p_i^{s_i}−1)/(p_i−1);
* every other I (including {1}): α = ∏_{i∈I}(p_i^{s_i}−1)/(p_i−1).

So the set Γ** of distinct blocks has at most α(I) blocks with each index set I. ✔ (matches eq. 2.9 exactly)

## 4. The slab complement 𝒮 *(paper; eqs. 2.10–2.14)*

Blocks with |I| = 1 are slabs {x_i = c}. Remove them all: 𝒮 = ∏_i σ_i-sets, a product set with
|π_i(𝒮)| =: σ_i ≥ p_i^{s_i} − α({i}) =: y_i, where

* y₁ = ((p₁−2)p₁^{s₁}+1)/(p₁−1) > 0,
* y_i = ((p_i−3)p_i^{s_i}+2)/(p_i−1) > 0 for i ≥ 2 (uses p_i ≥ 3).

So 𝒮 ≠ ∅. BFF write σ_i = y_i (eq. 2.13); only σ_i ≥ y_i is true in general, and only that is needed. Γ** covers
𝒫, so the blocks with |I| ≥ 2 cover 𝒮.

## 5. One index set *(paper; eqs. 2.15–2.19)*

For |I| ≥ 2 let R(I) = union of the blocks with index set I, and C_I ⊆ ∏_{i∈I}π_i(𝒮) the set of their I-coordinates
that lie in 𝒮; c_I = |C_I| ≤ α(I). Since 𝒮 is a product set,

  |R(I) ∩ 𝒮| = |𝒮| · u_I,  u_I := c_I / ∏_{i∈I} σ_i ≤ ū_I := α(I) / ∏_{i∈I} y_i.  (★)

Per prime, α/y gives exactly the paper's variables: (p^s−1)/(p−1) / y_i = z̄_i (i ≥ 2), for prime 1
(p₁^{s₁}−1)/(p₁−1) / y₁ = w̄, and in the I = {1,i} case (p₁^{s₁−1}−1)/(p₁−1) / y₁ = z̄₁. So
ū_I = ∏_{i∈I} z̄_i if 1 ∉ I or |I| = 2, and w̄ ∏_{i∈I∖1} z̄_i if 1 ∈ I, |I| ≥ 3. ✔ (eq. 2.17)

Summing over |I| ≥ 2 (J ranges over subsets of {2..n}):
Σ = Σ_{|J|≥2} z̄_J + z̄₁Σ_{i≥2} z̄_i + w̄Σ_{|J|≥2} z̄_J = (1+w̄)(∏(1+z̄_i) − 1 − Σz̄_i) + z̄₁Σz̄_i = g₁(w̄,z̄) − 1. ✔
(Also checked against the explicit 2ⁿ-term sum on 3000 random n: computed.)

The union bound alone gives: g₁(w̄, z̄) < 2 ⇒ no covering.

## 6. The forest lemma *(paper; BFF II Lemma)*

**Lemma.** For a forest G on V and sets S_v: |⋃S_v| ≤ Σ|S_v| − Σ_{uv∈E}|S_u ∩ S_v|.

Proof (BFF's, checked): enough for a tree; induct on |V|. Take a leaf v with neighbour u, G' = G − v. Since
S_u ⊆ ⋃_{V'} S, |⋃_V S| = |⋃_{V'} S ∪ S_v| = |⋃_{V'}S| + |S_v| − |⋃_{V'}S ∩ S_v| ≤ |⋃_{V'}S| + |S_v| − |S_u ∩ S_v|,
then the induction hypothesis. (BFF write this via S_u ∪ S_v; same inequality.) ✔ Forests: sum over components,
and the union bound between components. ✔

Apply it to S_I = R(I) ∩ 𝒮 over the 2-subsets I, with a forest G whose edges join **disjoint** pairs. For disjoint
I₁, I₂, again because 𝒮 is a product set: |R(I₁) ∩ R(I₂) ∩ 𝒮| = |𝒮| u_{I₁} u_{I₂} (exact). With the union bound for
|I| ≥ 3,

  |⋃_{|I|≥2} (R(I)∩𝒮)| ≤ |𝒮| · F(u),  F(u) = Σ_{|I|≥2} u_I − Σ_{I₁I₂∈E} u_{I₁}u_{I₂}.  (†)

## 7. The step BFF call "Assumption", and gap G1 *(paper)*

BFF now assume each |I| = 2 block meets 𝒮 and (implicitly) σ_i = y_i, i.e. u = ū, calling it "worst possible
regarding (20)". That is not automatic: F is **not** increasing in u in general, because of the −u_{I₁}u_{I₂}
terms. What is true: F is multilinear (G has no loops), each u_I ranges over [0, ū_I], and

  ∂F/∂u_I = 1 − Σ_{J ∼ I} u_J ≥ 1 − Σ_{J∼I} ū_J  (I a pair-vertex), ∂F/∂u_I = 1 (|I| ≥ 3).

So **if every pair-vertex I has Σ_{J∼I} ū_J ≤ 1, then F(u) ≤ F(ū)** on the box (move one coordinate at a time up
to ū). **(G1: the missing condition.)** It holds whenever 3 ∉ {p₂,…,p₅}:

* only pairs inside {1..5} have edges; ū_{{1,a}} = z̄₁z̄_a, ū_{{b,c}} = z̄_bz̄_c;
* z̄₁ < 1/(p₁(p₁−2)) ≤ 1/3 and z̄_i < 1/(p_i−3) for i ≥ 2 (eq. 1.13–1.14);
* with p₂..p₅ ≥ 5 distinct, the four values 1/(p_i−3) are at most 1/2, 1/4, 1/8, 1/10 in some order;
* a vertex {1,a} has ≤ 3 neighbours {b,c}: sum < 3·(1/2)(1/4) = 3/8; a vertex {b,c} has ≤ 3 neighbours {1,a}:
  sum < (1/3)(1/2 + 1/4 + 1/8) < 1. ✔

If p_i = 3 for some i ∈ {2..5}, then z̄_i = (3^{s_i}−1)/2 ≥ 1 and the condition can fail; BFF's eq. (1.12)–(1.15)
(z₂, z₃ < 1) show they had p₁ = 3 in mind, but the Theorem as printed allows any labelling. In practice this
does not matter: on 218,243,025 and 241,215,975 the smallest g over labelings with 3 in slots 2–5 is 12.8 and 34.8
(computed), far above 2. **Every odd non-deficient n below 5,391,411,025 is divisible by 3** (lit: OEIS A047802, the least odd
abundant number prime to 3; no odd perfect numbers that small), so p₁ = 3 is always
available in the range of interest.

Index sets with an index ≥ 6 are isolated vertices or have |I| ≥ 3: derivative 1, fine.

## 8. Figure 1 and the final inequality *(paper + computed)*

With u = ū and the edges of Figure 1, read from the 400-dpi page image:

  {1,2}–{4,5}, {1,2}–{3,4}, {1,2}–{3,5}, {1,3}–{4,5}, {1,3}–{2,4}, {1,3}–{2,5}, {1,4}–{2,3}, {1,5}–{2,4}, {1,5}–{2,3}.

Checks: every edge joins disjoint pairs ✔; the 9 edges on 10 vertices are acyclic (a spanning tree) ✔ (computed,
union–find; it is one of the 6 forests with this edge profile); each edge {1,a}–{b,c} gives z̄₁z̄_az̄_bz̄_c, i.e.
z̄₁z̄₂z̄₃z̄₄z̄₅ / z̄_d for the missing index d; the profile (missing 5: 3 edges, 4: 3, 3: 2, 2: 1) gives
Σ_E = z₁(3z₂z₃z₄ + 3z₂z₃z₅ + 2z₂z₄z₅ + z₃z₄z₅) ✔ (eq. 2.25). So g = g₁ − Σ_E = 1 + F(ū).

Conclusion: the |I| ≥ 2 blocks cover 𝒮 and |𝒮| > 0, so 1 ≤ F(u) ≤ F(ū) = g(w̄,z̄) − 1, i.e. g ≥ 2. ✔

**BFF I (re-checked):** same §1, no enlargement (α({i}) = (p^s−1)/(p−1) for all i, y_i = ((p−2)p^s+1)/(p−1)),
§5's union bound gives ψ ≥ 1 with x̄_i = α({i})/y_i ✔. (BFF I's "(4) y_i ≥ p_i^{s_i−1}" is only used for
|π_i(R)| ≥ y_i ≥ 1; fine.)

**G2 (presentation):** the Proposition is stated for Γ ⊂ Φ (aligned boxes), the Theorem for residue classes via the
Corollary "exactly as in [1]"; BFF I's corollary is for nilpotent groups. The direct CRT reduction of §1 is the
cleanest bridge; no gap.

## 9. Independent computation *(computed, exact)*

`bff-data/` (fresh code; `lit3/bff_funcs.py` was consulted only after, for the agreement check):

* `enum_odd.c` — DFS over increasing odd primes, every odd n ≤ L with σ(n) ≥ 2n (128-bit). Counts: 1,996 to 10⁶
  (= brute σ-sieve), 205,366 to 10⁸, 450,566 to 2.2·10⁸ (= Briefs 100–103).
* `bffcheck.py` — ψ, and F(ū) built from α(I), y_i as in §3–5; the forest of Figure 1; the G1 neighbour test.
  `python3 bffcheck.py nd.txt 218243025` (7 s):

  > tested 446,955 odd non-deficient n < 218,243,025: BFF I excludes 446,751, BFF II 204, G1 never fails,
  > **survivors 0**.

  To 2.2·10⁸: one survivor, **218,243,025 = 3³5²7·11·13·17·19**, g = 2.0578 (BFF I: ψ+1 = 2.2443).
* Spot values: **g(11,486,475) = 2713/1430 = 1.89720…** ✔; g(4,729,725) = 1.8051; BFF I alone first fails at
  6,891,885 (ψ+1 = 2.0098; g = 1.7655 excludes it).
* Agreement with Brief 103: all 353,275 g values (ω ≥ 5) and all 450,566 f values identical as rationals.
* **Best forest** (`bestforest.py`, extension): the Lemma allows any forest on the 2-subsets of {1..n}; the
  max-weight one (Kruskal, weights ū_{I₁}ū_{I₂}) never fails G1 to 2·10⁹ but moves nothing: 218,243,025 still
  survives (g = 2.0437), and there are 32 survivors in [2.18·10⁸, 2·10⁹), the same first ones as Brief 103's
  heuristic list (241,215,975, 264,188,925, …). So the frontier is a property of the method, not of Figure 1.

## 10. Cost of a Lean proof, compared with the Shearer route (Brief 104) *(heuristic estimates)*

**Proof side (one-time).** Lemmas, roughly in order, with what main already has:

1. Coordinates: for m ∣ N, the class a (mod m) is {x < N : ∀i, x ≡ a mod p_i^{t_i}}, and counts of such sets
   factor over i. Main's Shearer.lean has `card_filter_and_crt`, `card_inAll_prod`, `card_inter_classes`:
   most of this exists.
2. Enlargement (§2): trivial set inclusion plus "≤ 2 per modulus p_i^k".
3. Block counts α(I) (§3): a counting argument over moduli with support I; the only non-trivial bookkeeping
   (geometric sums, the k₁ ≥ 2 case).
4. 𝒮 is a product set, σ_i ≥ y_i, |𝒮| = ∏σ_i (§4).
5. (★) and the exact pair-intersection formula (§5–6).
6. Forest lemma (§6): a 30-line induction; or just the fixed 9-edge tree.
7. G1 monotonicity of the multilinear F (§7): an one-coordinate step per vertex (10 pair-vertices), or a general
   multilinear lemma.
8. Algebra Σ_{|I|≥2} ū_I = g₁ − 1 via `Finset.prod_add` (or avoid it: certify F(ū) < 1 numerically from the
   subset sum, see below).

Estimate: BFF I is items 1, 3 (simplified), 4, 5 + union bound: **~400–700 lines**, comparable to Brief 102's
Shearer.lean. BFF II adds 2, 6, 7 and the edge sum: **another ~500–900 lines**. No analysis (no reals needed: all
quantities are rationals; ℚ throughout).

**Per-n certificate.** One rational inequality per n (ψ < 1 or g < 2), no polynomial positivity. The
enumeration need not visit every odd n: ψ is increasing in each x_i, x̄_i increases with s_i to 1/(p_i−2), and
extra primes only increase ψ. So a DFS over factorizations with a **range prune** ("all children whose next prime
is ≥ q are excluded", checked with x = 1/(q−2) and consecutive odd numbers standing in for primes, which keeps it a
valid upper bound and needs no primality) gives, to B = 218,243,025: **~113k range checks + ~39k direct n-tests**
(`treesize2.c`, double precision, an estimate). Direct tests know the factorization, so deficiency is σ by
multiplicativity, not a divisor sum (this also answers Brief 99's `sdiv` cost for Brief 104). In kernel terms,
~150k small rational comparisons, which should split into chunks of a few minutes; untested. To 11,486,476:
~5k + ~2.5k.

**Shearer route (Brief 104).** Needs SZ's closed form of Z_{D(n)} (or the prime-by-prime recursion) as a theorem,
a positivity certificate on [0,1] per n (Bernstein coefficients, degree elevation), and its best possible
reach is **11,486,475** (Brief 101: first n where the Shearer condition fails). BFF I alone reaches 6,891,885 with a
simpler per-n check, and BFF II reaches 218,243,025.

**Recommendation (heuristic).** In Lean, BFF I first (short proof, one rational per n, already 6.9·10⁶ ≫ 10⁴),
then BFF II for 2.18·10⁸. Shearer's machinery stays useful for minU bounds, not for the lcm frontier. Credit
BFF 1986/1987 and Churchhouse 1968 in docstrings.

## Files

`notes/e7/bff-data/`: `enum_odd.c`, `bffcheck.py`, `forest.py`, `bestforest.py`, `treesize.c`, `treesize2.c`,
`run.out` (outputs of the runs quoted above). The non-deficient lists are regenerated by `enum_odd` (1 s).
