# Report: Fable 5.2 prompt — first-digit fibres for Erdős Problem 7 (new bound; ω(lcm) ≥ 7); the a = 1 surface for Erdős–Straus (dead, with the reason)

**Date:** 2026-12-14. **Prompt:** `claude/prompts/fable-breakthrough.md` (not a numbered brief).
**Code, notes, sample certificate:** git bundle `claude/reports/fable-breakthrough.bundle.b64`
(branch `fable/digit-fibres`, one commit on top of `research-notes` 2ddb53e; apply with
`base64 -d … > b.bundle && git fetch b.bundle fable/digit-fibres:fable/digit-fibres`). Nothing was pushed (this session
has no push access), nothing was published or sent to anyone. **Both problems remain open.**

**Labels:** **proved** (full proof below), **computed** (exact integer/rational arithmetic, code in the bundle),
**heuristic**, **literature** (reference given). Where a claim rests on a project result I name its project status
(Lean / paper / computed-screen).

---

## 0. Summary

**Erdős Problem 7 — positive.**

1. **Theorem D (proved, §1.3).** Condition on x mod 3. Once the class mod 3 is put at 0, a class whose modulus is
   divisible by 3 lies in exactly one of the two fibres x ≡ 1, 2 (mod 3), and inside it is a class mod m/3. If for
   *every* way of distributing those classes over the two fibres one fibre's load is in the Shearer region, there is
   no covering with distinct moduli dividing N. The certificate is a binary decision tree whose leaves are closed
   by a new **tangent lemma (Lemma L, proved, §1.2)**: Shearer's polynomial lies above its tangent planes inside the
   Shearer region. Every leaf is one exact integer inequality.
2. **4,583,103,525 is excluded (computed, exact).** Tree with 843 nodes (422 leaves), found in 0.1 s, re-verified by
   an independent checker. The other three numbers ≤ 2·10¹⁰ that survive Theorem B (13,749,310,575; 15,058,768,725;
   16,643,902,275) are excluded too (6,509; 270,595; 731 nodes).
3. **New bound (computed, exact): every odd covering has lcm ≥ 105,411,381,075 = 23 · 4,583,103,525.** All 99,684
   candidates in [218,243,025, 105,411,381,075) are excluded: 98,942 by Theorem B, 729 by Theorem D, 13 by Theorem D
   with enlargements. All 742 tree certificates passed independent checkers; all 98,942 Theorem B verdicts were
   re-computed with Fractions + Sturm (0 mismatches). Status: paper + computed, **not Lean**.
4. **Infinite families (proved reduction + computed certificates).** No covering with distinct moduli has all
   moduli {3,5,7,11,13,17}-smooth (limit certificate, 1,270,983 nodes, checked independently). By domination this
   closes the three 6-prime sets that Brief 133 left open, so **ω(lcm) ≥ 7 for every odd covering**. (ω ≥ 6 is BFF
   1987; in Brief 133 the best Theorem B limit found at six primes was negative, Z^∞(1) = −0.0487.) For seven primes, the three
   infinite families (3,5,7,11,13,q,·), q ∈ {17, 19, 23}, that Brief 133 left open become finite, and with that
   brief's list **an odd covering with ω(lcm) = 7 has one of 1,285 explicit prime sets** (§2.3).
5. **Where it stops.** 105,411,381,075 = 3⁴·5²·7²·11·13·17·19·23 is not settled (search stopped after 900 s; no
   counter-assignment found either). Seven-prime limits with a small seventh prime, in particular {3,…,19}^∞, are
   out of reach of the first-digit method.

**Erdős–Straus — negative.**

6. The idea was a Zagier/Smith-type involution argument on the finite a = 1 surface T_p = {xyz = p + x + y}. **It is
   dead (proved + computed, §7):** |T_p| is odd by a one-line involution, but the fixed point lies in the part that
   gives no solution, prime squares have exactly the same parity structure with no good point at all, and no refined
   count has a parity law. Nothing new about Erdős–Straus is proved.
7. A correction to the prompt's target (a): "a non-residue prime factor of some p + e, e ≤ p^{1/2}" is **already a
   theorem** (§7.1, it is CORE §7 plus two lines); the open part is only the residue class of the divisor mod e.

---

## 1. E7: the method

### 1.1 Blocks, the block polynomial, the Shearer region

N = ∏_{i∈V} p_i^{s_i}, X = ℤ/N = ∏ X_i with X_i = ℤ/p_i^{s_i}, q_i = |X_i|. A class a (mod m), m | N, m > 1, has
**index set** B = {i : p_i | m} and is a cylinder over **blocks(m) = ∏_{i∈B} q_i / p_i^{e_i}** points of ∏_{i∈B} X_i
(m = ∏ p_i^{e_i}). The **load** of a system is α = (α_B), α_B = total blocks of its classes with index set B.

**Block polynomial.** For S ⊆ V,

    G[S](α) = Σ_π (−1)^{|π|} ∏_{B∈π} α_B · ∏_{i ∈ S∖∪π} q_i ,

π running over all sets of pairwise disjoint nonempty subsets of S; F := G[V]. With lo = min S:
G[S] = (q_lo − α_{{lo}})·G[S∖{lo}] − Σ_{B∋lo, B⊆S, |B|≥2} α_B·G[S∖B] (this is how every program computes it).

* **(A1) affine steps.** G[S](α + x·e_B) = G[S](α) − x·G[S∖B](α) if B ⊆ S, and G[S](α) otherwise. (G[S∖B] does not
  involve α_B.)

Let Γ be the graph on the nonempty subsets of V with B ~ B′ iff B ∩ B′ ≠ ∅, w_B = α_B/∏_{i∈B} q_i, and for a set H of
vertices Z_H = Σ_{I ⊆ H independent} ∏_{B∈I} (−w_B). Then G[S] = ∏_{i∈S} q_i · Z_{H(S)} with H(S) = {B ⊆ S}.
**Shearer region:** SR = {α ≥ 0 : Z_H(α) > 0 for every H}. For B ∈ H, Z_H = Z_{H∖{B}} − w_B·Z_{H∖N[B]}, and neither
term on the right involves w_B. Four standard facts, with their short proofs because Lemma L uses them:

* **(R1)** SR is open in the orthant, contains 0, and is down-closed. *Proof of the last:* lower one coordinate α_B;
  for every H the two coefficients above are unchanged and positive, so Z_H does not decrease. ∎
* **(R2)** On SR, Z_H ≤ Z_{H′} for H′ ⊆ H (drop one vertex: the subtracted term is ≥ 0); by continuity also on the
  closure, where all Z_H ≥ 0. So **a point of the closure of SR that is not in SR has F = 0.**
* **(R3) path lemma.** If γ : [0,1] → orthant is continuous, γ(0) ∈ SR and F(γ(t)) > 0 for all t, then γ(1) ∈ SR.
  *Proof.* T = sup{t : γ([0,t]) ⊆ SR}; γ(T) is in the closure and has F > 0, so by (R2) it is in SR; by openness
  T = 1. ∎
* **(R4) exact membership test.** Add the entries α_B one index set at a time, in any order. α ∈ SR ⟺ F > 0 after
  every step. (⇐: each step is affine by (A1), so F > 0 on the whole path; use (R3). ⇒: (R1).) On SR every G[S] > 0.

**Shearer's theorem in block form [literature + two lines].** If the load of a system of classes is in SR, the
system leaves at least F(α) > 0 points of ℤ/N uncovered. *Proof.* E_B = union of the classes with index set B
depends only on the coordinates in B, so under the uniform measure Γ is a dependency graph for (E_B), and
P(E_B) ≤ w_B. Shearer's theorem (Combinatorica 5 (1985), Thm 1) and the monotonicity of Z_Γ on SR give
P(no E_B) ≥ Z_Γ(w) = F(α)/N. ∎

**Remark (proved): this is the project's Theorem B.** Splitting off the singletons,
F(α) = ∏_i y_i · Σ_{π, all |I| ≥ 2} (−1)^{|π|} ∏_{I∈π} ū_I with y_i = q_i − α_{{i}}, ū_I = α_I/∏_{i∈I} y_i, i.e.
F = ∏ y_i · Z(ū) in Brief 127's notation; and "y_i > 0 and Z(λū) > 0 on [0,1]" ⟺ α ∈ SR (⇒ by (R3) along "add the
singletons, then scale"; ⇐ by (R1)). So Theorem B with enlargement φ is exactly "the φ-enlarged load is in SR", and
(R4) is an exact integer test for it (no Sturm sequence needed).

### 1.2 Lemma L (tangent lemma) [proved; new as far as I know]

> **Lemma L.** Let u ∈ SR and let extra blocks x_1, …, x_r ≥ 0 be added on index sets B_1, …, B_r (repetitions
> allowed). Put L = F(u) − Σ_j x_j · G[V∖B_j](u). If L > 0, then u + Σ_j x_j e_{B_j} ∈ SR and F(u + Σ_j x_j e_{B_j}) ≥ L.

*Proof.* **(M)** If u ≤ β and β ∈ SR, then G[S](β) ≤ G[S](u) for every S: go from u to β one coordinate at a time; all
intermediate points are ≤ β, hence in SR by (R1), and each step changes G[S] by −x·G[S∖B] ≤ 0 by (A1) and (R4).
Now let α⁰ = u, α^j = α^{j−1} + x_j e_{B_j}, L_j = F(u) − Σ_{i≤j} x_i G[V∖B_i](u) ≥ L > 0. Induction on j: α^{j−1} ∈ SR and
F(α^{j−1}) ≥ L_{j−1}. By (A1) and (M),
F(α^j) = F(α^{j−1}) − x_j G[V∖B_j](α^{j−1}) ≥ L_{j−1} − x_j G[V∖B_j](u) = L_j > 0.
F is affine on the segment from α^{j−1} to α^j and positive at both ends, so α^j ∈ SR by (R3). ∎

Meaning: −G[V∖B](u) = ∂F/∂α_B, so L is the tangent plane of F at u; inside SR the mixed second derivatives
∂²F/∂α_B∂α_{B′} = G[V∖(B∪B′)] are ≥ 0 for disjoint B, B′ and 0 otherwise, so F is convex along nonnegative
directions and lies above its tangents. The lemma turns "this fibre stays uncovered whatever is added from the set
U" into a *linear* condition on what is added.

### 1.3 Theorem D (first-digit fibres) [proved]

Let N = 3^s·M, 3 ∤ M, s ≥ 1. For v ∈ {0,1,2} the fibre X^v = {x ≡ v (mod 3)} is identified with ℤ/(N/3) by
x = v + 3x′; its coordinates are **hub′** = x′ mod 3^{s−1} (absent if s = 1) and x′ mod p_i^{s_i} (p_i | M).

* **(D1)** A class a (mod m) with 3 ∤ m (**base**) meets each fibre in a class mod m.
* **(D2)** A class a (mod m) with 3 | m, m ≠ 3 (**splittable**) lies in the single fibre v = a mod 3, where it is a
  class mod m/3: for m = 3^t·d its index set in the fibre is supp(d) ∪ {hub′ if t ≥ 2} — **for t = 1 the hub has
  disappeared from the index set.**

Let β be the load, in a fibre, of one class for every divisor d > 1 of M, and ℓ(m) the load of the class mod m/3.

> **Theorem D.** Suppose that for every map σ from the splittable divisors of N to {1, 2}, at least one of the loads
> β + Σ_{σ(m)=1} ℓ(m), β + Σ_{σ(m)=2} ℓ(m) lies in the Shearer region of ℤ/(N/3). Then no system of congruence classes
> with distinct moduli > 1, all dividing N, covers ℤ.

*Proof.* Take such a covering. Adding the class 0 (mod 3) if 3 is not used, and translating, the modulus 3 is used
with residue 0. It covers X⁰ and misses X¹, X². Define σ(m) = v if m is used with a residue ≡ v ∈ {1,2} (mod 3), and
σ(m) = 1 for the splittable m that are unused or lie in X⁰. By (D1), (D2) the classes meeting X^v have, inside X^v,
a load ≤ β + Σ_{σ(m)=v} ℓ(m) entrywise. For some v the right side is in SR, so by (R1) the actual load is, and by
Shearer's theorem (applied to X^v ≅ ℤ/(N/3)) X^v is not covered. Contradiction. ∎

**Certificates.** A node is a partial assignment: loads a¹, a² (base + assigned classes) and the multiset U of
undecided classes, U_B = their blocks per index set. Write F_v, G_v for F, G evaluated at a^v. Leaf rules:

* **(T) θ-leaf.** a¹, a² ∈ SR and for some integers 0 ≤ a ≤ b, b > 0:

      Σ_B U_B · max( a·G₁[V∖B], (b−a)·G₂[V∖B] )  <  a·F₁ + (b−a)·F₂ .

* **(A) one-fibre leaf.** a^v + (all of U) ∈ SR for one v (exact test (R4)).
* otherwise **branch** on an undecided class c: child "c → fibre 1", child "c → fibre 2".

> **Proposition (leaves are sound) [proved].** At a (T) or (A) leaf, every completion σ of the partial assignment
> leaves a fibre in SR. Hence a finite tree whose leaves are all (T) or (A) proves the hypothesis of Theorem D.

*Proof.* (A): (R1). (T): a completion adds X^v ⊆ U to fibre v, with X¹ ⊔ X² = U as multisets of classes. If neither
fibre ends in SR, Lemma L gives F_v ≤ Σ_{c∈X^v} blocks(c)·G_v[V∖B_c] for v = 1, 2. Multiply by a and b − a and add:
a·F₁ + (b−a)·F₂ ≤ Σ_{c∈U} blocks(c)·max(a·G₁[V∖B_c], (b−a)·G₂[V∖B_c]) = Σ_B U_B·max(…), contradicting (T). ∎

A class is never split: that integrality is what the branching uses. The search (`bb2.c`) picks θ = a/b with
b = 2¹⁶ from a float scan and then checks (T) in exact `__int128`; it branches on the class with the largest
"contested" amount blocks·min(θG₁, (1−θ)G₂). If it reaches a node where no fibre can stay in SR it reports
NOT-CERTIFIED: that is an explicit σ refuting the *hypothesis* of Theorem D for this N (it says nothing about
coverings). In all certificates found so far every leaf is of type (T).

### 1.4 Enlargements, the limit, domination [proved]

**Theorem D⁺.** Inside a fibre, a class mod ∏_{i∈B} p_i^{t_i} may be replaced by the same residue mod ∏_{i∈T} p_i^{t_i}
for any nonempty T ⊆ B (a superset; index set T; blocks_T = ∏_{i∈T} q_i/p_i^{t_i}). If the enlarged system does not
cover the fibre, neither does the original. So Theorem D holds with "…lies in SR *after some choice of
enlargements*". In the tree an assigned class is enlarged once and for all (the T minimising its cost at that
moment), and rule (T) becomes Σ_{c∈U} max(a·cost₁(c), (b−a)·cost₂(c)) < a·F₁ + (b−a)·F₂ with
cost_v(c) = min_T blocks_T(c)·G_v[V∖T]. Same proof (apply Lemma L to the cheapest enlargement of each class).

**Theorem D^∞ (all exponents at once).** This is Brief 133's scheme (Theorem C: limit weights, then domination by
larger primes) transplanted from Theorem B to Theorem D. Fix primes P = (3; p_1 < … < p_k). Work with densities
instead of blocks (G is homogeneous of degree 1 in each coordinate): scaled units q′_hub′ = 2·3^a,
q′_i = (p_i − 1)·p_i^{c_i} for caps a, c_i. A **real** class has all exponents within the caps; all other classes with a
given index set are lumped into a **tail** whose total scaled weight is an integer:

    index set K (hub′ ∉ K):   ∏_{i∈K} p_i^{c_i} − ∏_{i∈K} (p_i^{c_i} − 1)          (once in the base, once splittable)
    index set {hub′} ∪ K:     3^a ∏ p_i^{c_i} − (3^a − 1) ∏ (p_i^{c_i} − 1)          (splittable)

(geometric series: all classes with index set K have total density ∏ 1/(p_i − 1)). Base tails are put into both
fibres from the start; splittable tails stay in U for ever (rule (T) only needs an upper bound for the total weight
of the undecided classes of each index set, however they are split). A tree with (T)/(A) leaves then proves

> **St(P):** for every finite set of P-smooth moduli and every σ, one of the two fibre loads is in SR,

because for a concrete N the actual loads are entrywise ≤ the nominal ones (R1), and the contradiction in the proof
of the Proposition only uses upper bounds on the weights added. St(P) implies: **no covering with distinct moduli
has all moduli P-smooth.**

**Domination lemma.** If P′ = (3; p′_1 < … < p′_k) with p′_i ≥ p_i for all i, then St(P) ⟹ St(P′). *Proof.* The
bijection 3^t ∏ p′_i^{e_i} ↦ 3^t ∏ p_i^{e_i} preserves base/splittable and index sets and does not decrease densities;
transport σ; the fibre that is in SR for P is in SR for P′ by (R1). ∎

**Corollary (ω ≥ 7), given St(3; 5,7,11,13,17).** Let an odd covering have lcm L with ω(L) ≤ 6. If 3 ∤ L:
Σ_{m | L, m > 1} 1/m < (5·7·11·13·17·19)/(4·6·10·12·16·18) − 1 = 0.949 < 1, impossible. If 3 | L: pad the primes of L
with larger primes to (3; p′_1 < … < p′_5); then p′_i ≥ (5,7,11,13,17)_i, so St holds for it — contradiction. ∎
(Self-contained: neither Hough–Nielsen nor Brief 133's six generators are needed, though they agree.)

---

## 2. E7: results [computed, exact]

### 2.1 The four numbers left by Theorem B below 2·10¹⁰

| n | factorisation | nodes | θ-leaves | depth | search | independent check |
|---|---|---|---|---|---|---|
| 4,583,103,525 | 3⁴·5²·7²·11·13·17·19 | 843 | 422 | 15 | 0.1 s | VERIFIED |
| 13,749,310,575 | 3⁵·5²·7²·11·13·17·19 | 6,509 | 3,255 | 42 | < 1 s | VERIFIED |
| 15,058,768,725 | 3⁴·5²·7·11·13·17·19·23 | 270,595 | 135,298 | 99 | 1.5 min | VERIFIED (116 s) |
| 16,643,902,275 | 3⁵·5²·7²·11·13·17·23 | 731 | 366 | 17 | 0.1 s | VERIFIED |

All plain Theorem D (no enlargement). With the project's own audited pass ("exactly these four survive to 2·10¹⁰")
this alone gives lcm > 2·10¹⁰.

### 2.2 Exact pass to 2·10¹¹; the new bound

Candidates = odd n with σ(n) ≥ 2n and ψ(n) ≥ 1 (density; union bound after slab removal). My enumerator (`enum.c`)
reproduces the project's counts (1,726 in [218,243,025, 2·10⁹); 17,123 in [2·10⁹, 2·10¹⁰], 2,422 of them below
4,583,103,525). Each candidate is tried in this order (`scanD.c`, exact): Theorem B with φ = id; Theorem B with
BFF's φ (3·p^j ↦ p^j); Theorem D (≤ 20,000 nodes); Theorem D⁺ (`bb3.c`).

| range | candidates | B, φ = id | B, BFF φ | D | D⁺ | unsettled |
|---|---|---|---|---|---|---|
| [218,243,025, 2·10⁹) | 1,726 | 1,322 | 398 | 6 | 0 | 0 |
| [2·10⁹, 2·10¹⁰] | 17,123 | 12,611 | 4,386 | 126 | 0 | 0 |
| (2·10¹⁰, 105,411,381,075) | 80,835 | 59,549 | 20,676 | 597 | 13 | 0 |
| **all below 105,411,381,075** | **99,684** | **73,482** | **25,460** | **729** | **13** | **0** |
| [105,411,381,075, 2·10¹¹] (search verdicts only) | 89,629 | 66,691 | 22,188 | 721 | 4 | 25 |

> **Result (paper + computed exact).** Every covering system with distinct odd moduli > 1 has
> lcm ≥ **105,411,381,075** = 3⁴·5²·7²·11·13·17·19·23.

It rests on: the project's Lean theorem below the first candidate 218,243,025 (`e7/STATUS.md`; Brief 145 quotes Lean
up to 1,673,196,525); density and the union bound for non-candidates (the enumerator keeps every n with
ψ(n) ≥ 1 − 10⁻⁹); Theorem B (paper, audited in Brief 132) for 98,942 candidates; Theorem D / D⁺ (this report) for 742.

The 729 plain D trees below the bound have median 63 nodes and 415,339 nodes in total (largest: 270,595). The 13 n
that need enlargements (plain D is *refuted* at 22,915,517,625 — an explicit σ, found after 10,884 nodes — and did
not finish within the scan's limits at the other twelve):

| n | factorisation | nodes (D⁺) |
|---|---|---|
| 22,915,517,625 | 3⁴·5³·7²·11·13·17·19 | 21,443 |
| 35,137,127,025 | 3³·5²·7²·11·13·17·19·23 | 75,959 |
| 41,247,931,725 | 3⁶·5²·7²·11·13·17·19 | 6,279 |
| 44,303,334,075 | 3³·5²·7²·11·13·17·19·29 | 7,683 |
| 45,176,306,175 | 3⁵·5²·7·11·13·17·19·23 | 91,283 |
| 50,414,138,775 | 3⁴·5²·7²·11²·13·17·19 | 6,803 |
| 56,961,429,525 | 3⁵·5²·7·11·13·17·19·29 | 8,283 |
| 68,746,552,875 | 3⁵·5³·7²·11·13·17·19 | 355,651 |
| 75,293,843,625 | 3⁴·5³·7·11·13·17·19·23 | 1,083,979 |
| 83,219,511,375 | 3⁵·5³·7²·11·13·17·23 | 16,255 |
| 94,935,715,875 | 3⁴·5³·7·11·13·17·19·29 | 63,111 |
| 96,245,174,025 | 3⁵·5²·7³·11·13·17·19 | 10,443 |
| 101,483,006,625 | 3⁴·5³·7·11·13·17·19·31 | 32,407 |

Above the bound the pass is a search log, not a result: the 721 + 4 tree verdicts there were not re-checked. The 25
unsettled n up to 2·10¹¹ are **105,411,381,075** (D⁺ search stopped after 900 s, no verdict) and 24 numbers on which
plain D hit the 20,000-node limit and D⁺ was not run: 132,910,002,225; 138,699,185,625; 142,076,209,275;
145,568,097,675; 151,242,416,325; 155,607,276,825; 160,408,623,375; 160,891,055,325; 165,646,455,975;
169,574,830,425; 170,884,288,575; 171,986,990,175; 175,685,635,125; 178,741,037,475; 179,819,414,775;
182,669,411,925; 183,082,925,025; 185,724,814,275; 187,907,244,525; 192,220,753,725; 194,178,859,875;
195,763,993,425; 196,200,479,475; 197,073,451,575. (`results_D.txt` in the bundle lists all 1,492 candidates that
Theorem B does not exclude, with verdicts.)

### 2.3 Infinite families

Limit certificates (every exponent infinite), each accepted by the independent checker `checkL.py`:

| prime tuple | caps (hub′; others) | nodes | θ-leaves | search | check |
|---|---|---|---|---|---|
| (3; 5,7,11,13) | (7; 4,3,2,2) | 7 | 4 | 0 s | VERIFIED |
| **(3; 5,7,11,13,17)** | (7; 4,3,2,2,2) | **1,270,983** | 635,492 | 48 s | VERIFIED (43 s) |
| (3; 5,7,11,13,19) | (7; 4,3,2,2,2) | 519 | 260 | 0 s | VERIFIED |
| (3; 5,7,11,13,23) | (7; 4,3,2,2,2) | 139 | 70 | 0 s | VERIFIED |
| (3; 5,7,11,13,17,10007) | (7; 4,3,2,2,2,1) | 4,334,767 | 2,167,384 | 563 s | VERIFIED (401 s) |
| (3; 5,7,11,13,17,100003) | same | 1,364,871 | 682,436 | 188 s | VERIFIED (120 s) |
| (3; 5,7,11,13,19,127) | same | 398,015 | 199,008 | 50 s | VERIFIED (35 s) |
| (3; 5,7,11,13,19,151) | same | 11,813 | 5,907 | 2 s | VERIFIED |
| (3; 5,7,11,13,23,53) | same | 210,493 | 105,247 | 26 s | VERIFIED (18 s) |

Also verified: (…,19,211) 2,127 nodes; (…,19,1009) 675; (…,23,101) 559; (…,23,211) 211; (…,23,1009) 159.
**No verdict within the time limit** (not a refutation): (…,17,1009) in 1,100 s; (…,19,113) and (…,23,47) in 240 s;
(…,23,37) in 100 s; (3; 5,7,11,13,29,31), (3; 5,7,11,17,19,23), (3; 5,7,11,13,19,23) in 150 s each.

> **Theorem (six primes; proved reduction + computed certificate).** No covering system with distinct moduli > 1 has
> all its moduli of the form 3^a·5^b·7^c·11^d·13^e·17^f. Consequently **every covering with distinct odd moduli has
> ω(lcm) ≥ 7.**

In Brief 133's terms: the three 6-tuples it could not exclude, (3,5,7,11,13,q) with q ∈ {17, 19, 23}, are excluded
(the certificate for q = 17 suffices by domination; those for 19 and 23 are redundant and consistent).

> **Theorem (seven primes; same status).** Let 3 < p_1 < … < p_6 be primes. No covering with distinct moduli has all
> its moduli {3, p_1, …, p_6}-smooth if p_6 ≥ 10,007, or if p_5 ≥ 19 and p_6 ≥ 127, or if p_5 ≥ 23 and p_6 ≥ 53.

(Domination from the three 7-prime certificates; p_1, …, p_5 ≥ 5, 7, 11, 13, 17 always.)

Brief 133 §6 left, for ω = 7: 82 explicit tuples plus the three infinite families (3,5,7,11,13,q,·), q ∈ {17,19,23}.
The theorem makes those families finite and removes 47 of the 62 tuples (3,5,7,11,13,q,q′), q ≥ 29 (those with
q′ ≥ 53). What remains: (3,5,7,11,13,17,q′), 19 ≤ q′ < 10,007 (1,222 sets); (3,5,7,11,13,19,q′), 23 ≤ q′ ≤ 113 (22);
(3,5,7,11,13,q,q′), 23 ≤ q < q′ ≤ 47 (21); and Brief 133's 20 tuples of other shapes ((3,5,7,11,17,19,q′), q′ = 23–83;
(3,5,7,11,17,23,q′), q′ = 29–37; (3,5,7,11,19,23,29); (3,5,7,13,17,19,23)). So **ω(lcm) = 7 ⟹ the prime set is one of
1,285 explicit sets** — with the status of Brief 133's list for its part (exact generators; completeness
"computed-screen" there). The thresholds 10,007 / 127 / 53 are what finished in a few minutes, not sharp.

The jump from 139 and 519 nodes (17 replaced by 23, 19) to 1.27 million shows that {3,…,17} sits at the edge of
the first-digit method. The same system with caps (5; 3,2,2,2,2) is also certified and checked (1,856,307 nodes,
VERIFIED in 62 s); with caps (3; 2,2,1,1,1) the tails are too heavy (no verdict in the time limit). Finite members for comparison (plain D):
3⁴5²7²·11·13·17: 15 nodes; 3⁶5³7³11²13²17²: 503; 3⁸5⁴7³11²13²17²: 1,567; 3¹⁰5⁵7⁴11³13³17³: 131,083.

---

## 3. E7: every check that was run

| check | outcome |
|---|---|
| **Soundness harness, first digit** (`harnessD.py`): Brief 132's table of exact minU (421 rows, 50 N with a covering), every hub prime p ∣ N, independent Python implementation `thmD.py` | 855 (N, hub) pairs, 136 of them on N that *have* a covering; 706 exclusion claims; **0 violations**. 364 of the 365 N with minU > 0 are excluded (all but N = 200); N = 330 is excluded with hub 5 |
| **Soundness harness, general cells** x mod Q (`harnessD2.py`, prototype `thmD2.py`, Q ≤ 60) | 1,695 pairs, 593 on N with a covering; 1,075 claims; **0 violations** |
| C search on N with coverings (12, 24, 36, 48, 60, 72, 84, 108, 180, …) and limit mode on prime sets containing 2 | never certifies |
| **Stress test with a real covering that is not trivial for the method** (`stress120.py`): Erdős's covering with least modulus 3 (the 14 divisors ≥ 3 of 120; re-verified), all multiples N ≤ 2040 of 120, hubs 3 and 5, moduli ≥ 3 | 39 pairs, **0 violations**; games up to 35 nodes |
| **Random brute force** (`randtest.py`), tiny product spaces | Shearer in blocks: 3,412 tests, 0 violations; Lemma L: 3,249 tests, 0 violations; (R4) against the definition by scaling: 500, 0 mismatches |
| **Leaf rules against exhaustive enumeration** (`gametest.py`): 12,000 random two-fibre games (2–4 coordinates, ≤ 9 undecided classes); the tree with rules (T), (A) vs. all 2ⁿ assignments with exact membership tests | the two verdicts agree in all 12,000 games; 7,314 certified, 510 of them only after branching; **0 mismatches** |
| **Independent certificate checkers** (`checkD.py`, `checkE.py`, `checkL.py`: own class enumeration from N, tree completeness, exact Python integers) | all 729 D certificates, all 13 D⁺ certificates below the bound and every limit certificate of §2.3: VERIFIED |
| **The checker rejected one certificate.** The first limit search for (3; 5,…,17, 10007) kept block counts in 64 bits, which overflow there; `checkL.py` failed a θ-leaf | fixed (128 bits throughout); the 6-prime certificates are bit-identical before and after; all 7-prime rows of §2.3 come from the fixed program or were unaffected, and all passed the checker |
| **Theorem B verdicts** re-computed in the project's formulation (Fractions, Z(λū) > 0 on [0,1] by Sturm; `crossB_all*.py`) | 21,444 + 77,498 = all 98,942 below the bound: 0 mismatches. Smallest value of Z on a grid: 4.7·10⁻⁶ at 105,370,736,625 |
| the D numbers below 2·10¹⁰ really fail both Theorem B tests (independent re-computation) | all 132 |
| project values reproduced exactly (`bplus.py`) | Z(1) = −785819/74961612 at 4,583,103,525; −1107725/46959264 at 13,749,310,575; −5259539/942278400 at 15,058,768,725; −2984255/1189634688 at 16,643,902,275 |
| determinism | regenerated certificates for 4,583,103,525 and (3; 5,…,17)^∞ have the same SHA-256 as the checked ones |
| candidate enumeration | counts equal the project's (1,726; 17,123; 2,422) |

**What could still be wrong (weakest steps, in order).** (i) Everything is paper + my own code; the checkers are
independent programs but have the same author as the search, so a *conceptual* error in §1.3 (fibre structure, class
lists) would be shared. The harness is the guard against that: it compares exclusion claims with exact ground truth
on 136 + 593 instances where a covering exists. Its power is limited, though: on those instances the method
usually fails at once (only 8 of the 136 go deeper than two nodes), so it tests the fibre bookkeeping more than the
tree; the tree logic is tested by `gametest.py`. (ii) Lemma L is new; its proof is ten lines and was tested by brute
force, but it has had no second reader. (iii) The limit mode relies on the tail bounds of §1.4; the checker asserts
that real classes + tails add up to the exact infinite totals, and the 6-prime result was obtained and checked with
two different sets of caps. (iv) The bound uses Theorem B (project: paper, audited) for 98,942 candidates and the Lean
theorem only below 218,243,025.

---

## 4. Why this beats Shearer on the index-set graph, and where it stops

* **Why (heuristic).** In Theorem B the hub is nearly saturated: after slab removal 41 of the 81 values of
  x mod 3⁴ remain and the classes through the hub carry 40 blocks there, so every index set containing 3 behaves as
  if it filled the hub coordinate, and all of them are pairwise adjacent. Conditioning on the first digit removes
  the hub from the index set of every class 3·d (27 of those 40 blocks); what is paid is that such a class counts
  three times as much in its fibre — but only in one fibre. Shearer has to fail in *both* fibres, and an indivisible
  class helps only one.
* **Relation to Theorem F / F′ (Briefs 138, 143, 145).** Same family (a covering must cover every fibre), three
  differences: the fibres are the two first-digit fibres, not the 41 hub values, and Shearer is applied again inside
  each (hub′ stays a coordinate); the "bad" condition is linearised at each node by Lemma L, not by a pool of bad
  vectors; integrality is used through branching. At 4,583,103,525 the root test fails (the fractional adversary
  wins, in line with Brief 143's LP values) and 421 branchings close it.
* **105,411,381,075:** no certificate and no refutation. The tree simply grows (23 adds an eighth coordinate and
  doubles the classes).
* **Seven primes with a small seventh prime** are out of reach in minutes; (3; 5,…,19)^∞ was not attempted beyond the
  timings in §2.3 (the 6-prime limit already needs 1.27 M nodes).
* **Natural next levels (prototype only):** condition on x mod Q for Q = 9, 15, 45 (`thmD2.py`: a class is alive in
  the cells c ≡ a mod gcd(m, Q); leaf test Σ_classes max_ρ Σ_{cells ≡ ρ} θ_c·cost_c < Σ θ_c F_c; an LP proposes θ, the
  check is exact). Sound on the harness; too slow in Python for the open n (3,000-node limit hit at Q = 9, 15 on
  22,915,517,625). Dai–Li–Li–Yi (below) prove 45 | lcm, which makes Q = 45 the canonical choice.

## 5. E7: ideas that died first [computed]

* **Theorem B with a non-uniform product measure** on the slab-pruned set (mixing the uniform measure with the
  measure that splits mass evenly down the p-adic tree, per prime). At 4,583,103,525: on the prime 3 the uniform
  measure is locally optimal and the balanced one is worse (Z(1) ≈ −0.061); on 5 and 7 it helps, but only from
  −0.0105 to −0.0047 (float search `search.c`, exact evaluation `bplus.py`). Dead.
* A ratio-type (local-lemma) certificate in place of Shearer, and doubling all non-pure classes instead of
  assigning them: both weaker than Theorem B at this n. Dead.

## 6. E7: Lean, follow-ups, literature

**What a Lean certificate would need.**
1. G[S] by the recursion and the incremental test (R4) as a decidable predicate; Shearer in block form with the
   singletons kept (the Remark in §1.1 is the bridge to the existing Theorem B statement).
2. The fibre statements (D1), (D2): the existing fibre lemma plus "a class mod 3^t·d inside its fibre is a class
   mod 3^{t−1}·d".
3. Lemma L in the discrete form proved above: it needs only (A1), down-closedness (R1), G[S] > 0 on SR, and
   single-step membership. No analysis is needed if SR is *defined* by the incremental test, but then (R1)
   (independence of the order) is the real content.
4. A checker for trees: per node two tables G_v (2·3^k big-integer products) and one inequality. First target:
   4,583,103,525 (k = 7, 843 nodes) — small. The whole bound needs 742 trees (≈ 2.2 M nodes; the largest 1.08 M) on
   top of 98,942 Theorem B instances, so the realistic first Lean step is "lcm ≥ 13,749,310,575" on top of the
   project's Theorem B pass.
5. For D^∞: the two tail identities of §1.4 (finite geometric sums), the domination lemma (a bijection and (R1)),
   and Brief 133's "sorted tuple ≥ (3,5,7,11,13,17)" lemma. The 6-prime certificate has 1.27 M nodes at k = 6.

**Follow-up briefs (each ≈ 90 minutes, one deliverable, one kill criterion).**
* **Audit (first).** Re-derive Lemma L, Theorem D, the tail bounds and the domination lemma from the statements;
  write a checker from §1 only (not from my code); verify the certificates of 4,583,103,525 and (3; 5,…,17)^∞ and 20
  random others; run an own harness on the 421-N table. *Kill:* one false exclusion on an N with a covering, or a
  gap in §1 that a paragraph cannot close — then every numerical claim here is withdrawn.
* **105,411,381,075.** Port the cell version (Q = 9, then 45) to C with enlargements; deliver a checked certificate
  or a counter-assignment. *Kill:* an explicit assignment for which every cell is outside SR under every enlargement
  the program can try (then digit conditioning stops at this n; say so).
* **Seven primes.** Limit mode with enlargements (not implemented) and longer runs: lower the thresholds
  10,007 / 127 / 53, attack Brief 133's 20 + 21 small tuples, and merge into one list of possible 7-sets. *Kill:* no
  verdict for (3; 5,7,11,13,17,1009) within 20 M nodes — then record the thresholds reached and stop.
* **Lean.** Lemma L + leaf rule (T) + the 843-node certificate. *Kill:* (R1) for the incremental definition is not
  available from the existing Shearer development within the time box — then report exactly which lemma is missing.
* **Literature.** Is ω(lcm) ≥ 7 known? Brief 133 and `literature.md` record none; my search this session was short.

**Literature used or found.**
* Shearer, *On a problem of Spencer*, Combinatorica 5 (1985).
* Berger–Felzenbaum–Fraenkel 1986/87 (as recorded in Brief 133 and in Guo–Sun, arXiv math/0412217): the necessary
  condition ∏(p−1)/(p−2) − Σ 1/(p−2) > 2 (the project's ψ in the limit) and ω ≥ 6.
* Hough–Nielsen, Duke Math. J. 168 (2019): a modulus divisible by 2 or 3 (not needed above).
* Balister–Bollobás–Morris–Sahasrabudhe–Tiba (2021): no odd square-free covering; lcm divisible by 2, 9 or 15.
* Dai–Li–Li–Yi, arXiv 2611.15110 (Nov 2026 preprint; already in `literature.md`): odd ⇒ 45 | lcm (Thm 1.1), some
  modulus ≤ 9 (Thm 1.2). I saw only the start of the introduction this session; `literature.md` has a fuller reading.

---

## 7. Erdős–Straus

### 7.1 Target (a) of the prompt is already a theorem [proved; CORE §7 plus two lines]

Let p ≡ 1 (mod 4) be prime and e ≡ 3 (mod 4) with (e/p) = −1. Then N = (p + e)/4 ≡ e/4 (mod p), so (N/p) = (e/p) = −1
and N has a prime factor q with (q/p) = −1 to an odd power. Such an e exists with e ≤ 3·n₂(p), n₂ the least odd
prime non-residue: if (3/p) = −1 take e = 3; otherwise e = n₂ if n₂ ≡ 3 (mod 4), else e = 3n₂. And n₂(p) ≪ p^{0.152}
(Burgess; literature). So "some p + e with e ≤ p^{1/2} has a non-residue prime factor, for every large p" holds,
with a much better exponent. **Computed** (`admissible.py`): for all 635,170 primes p ≡ 1 (mod 4) below 2·10⁷ the least
admissible e is ≤ 103 (attained at p = 17,532,901) and exceeds √p only for p = 5, 13, 37, 109; in a sample of 300
primes the non-residue factor was found every time. What is open is exactly what CORE §7 says: the class of a
divisor mod e (the subset effect). A per-prime Linnik-type statement is not the missing ingredient; "(a) without the
residue-class condition" should be dropped from the list of breakthroughs.

### 7.2 The idea: an involution argument on the a = 1 surface (target (c))

Brief 114's cubic, T_p = {(x, y, z) ∈ ℕ³ : xyz = p + x + y}, is a *finite set* attached to p, and Zagier's
one-sentence proof of the two-squares theorem shows how primality can enter a counting argument at full strength:
through the number of fixed points of an involution on a finite set. That would pass both filters (primality is used
exactly; the output is a point of T_p, i.e. a non-residue factor, not information about p). Dictionary [proved,
elementary]:

* (xz − 1)(yz − 1) = pz + 1, so T_p ↔ matrices [[xz−1, p],[z, yz−1]] ∈ SL₂(ℤ) ↔ Hirzebruch–Jung fractions
  p/(xz − 1) = y − 1/(z − 1/x). The swap x ↔ y is reversal of the continued fraction (Smith's involution).
* The **good set** G ⊆ T_p (points that give an a = 1 solution) is a union of classes mod 4, each with an explicit
  decomposition 4/p = 1/X + 1/Y + 1/Z:
  4 | z: (a, b, d) = (x, y, z/4), 4abd = p + a + b, X = abd, Y = pbd, Z = pad;
  x ≡ 0, y ≡ 3 (Type II witness at e = y): (x, y, z) = (4d, e, c), p + e = 4d(ec − 1), b = ec − 1 ≡ −1 (mod e),
  X = bd, Y = pcd, Z = pbcd (and its mirror);
  y ≡ z ≡ 3 (Type I witness at e = z): (x, y, z) = (c, w, e), ep + 1 = (ec − 1)(ew − 1), 4d = ew − 1, b = ec − 1,
  X = cd, Y = bcd, Z = pbd (and its mirror).
  The remaining classes mod 4, (1,1,3), (1,2,2), (2,1,2), (2,3,1), (3,2,1), are **bad**.

### 7.3 The verdict: dead [proved + computed]

> **Parity theorem [proved].** For a prime p > 3, the swap has exactly one fixed point on T_p, namely (1, 1, p + 2).
> Hence |T_p| is odd. For p ≡ 1 (mod 4) the fixed point is in the bad class (1,1,3), so |G| is even and the number
> of bad points is odd.

*Proof.* x = y gives x²z = p + 2x, so x | p; x = 1 gives z = p + 2, x = p gives pz = 3. ∎

So parity proves |T_p| ≥ 1, which is trivial, and says nothing about G: "G = ∅" has the right parity. The same
computation for n = q² (x ∈ {1, q, q²}) again gives exactly one fixed point, so **|T_{q²}| is odd too, while
G(q²) = ∅** (the square wall). Any argument that uses only the swap and the mod-4 classes treats p and q² alike, so
it fails the square test after all: the involution sees n only through {d | n : d | n/d + 2}. A Zagier-type proof
would need a *second* involution on T_p (or on the bad set) whose fixed points depend on primality; the continued
fraction has length 3, reversal is its only symmetry, and the data shows no hidden one.

**Computed** (`tp.c`, all 74,416 primes p ≡ 1 (mod 4) below 2·10⁶, 4,519 of them hard; 4.7 s):
|T_p| even: 0; fixed points ≠ 1: 0; |G| odd: 0; mean |T_p| = 170.87, mean |G| = 110.97; G empty: 0 primes; least |G|
on hard primes = 4 (p = 2521); 6,266,050 explicit decompositions verified exactly, 0 failures; only the 20 classes
predicted above occur. Refined counts are equidistributed: (|G|/2) mod 4 → 18515 / 18473 / 18571 / 18857;
#{x ≤ y, 4 | z} mod 2 → 37142 / 37274; unordered points mod 2 → 37473 / 36943 (hard primes alike). `squares.py`: 74
squares q², 11 ≤ q < 400: all |T| odd, one fixed point each, all G empty.

Also noted, not pursued: counting T_p analytically is hopeless for the reason of Brief 114 (the count has size
(log p)^{O(1)} and its main term does not see primality).

---

## 8. Verdicts

**Erdős Problem 7.** New: a method that goes beyond Shearer on the index-set graph by using the block structure (a
class through the hub lives in one first-digit fibre and cannot be split), with a proved tangent lemma that makes
the resulting game finite and exactly checkable. Proved on paper: Lemma L, Theorems D, D⁺, D^∞, the domination
lemma, and the reductions. Computed with exact arithmetic and independently re-checked certificates: 4,583,103,525
and every candidate up to 105,411,381,075 are excluded (a factor 23 over the project's bound); no odd covering is
{3,…,17}-smooth; ω(lcm) ≥ 7; for ω = 7 only finitely many prime sets remain. Not done: none of it is in Lean, nobody
else has read the proofs, and the literature check for the ω statement was short. Heuristic only: the explanation of
*why* it works (§4). The method has a visible ceiling (eight primes, or seven small primes with free exponents); the
problem itself is as open as before.

**Erdős–Straus.** Nothing new is proved about the conjecture. The one idea tried — an involution/parity argument on
the finite a = 1 surface — is dead for a precise reason: the only involution has its unique fixed point in the bad
part, and prime squares, which have no solution, have the identical parity structure. By-products: an explicit
mod-4 description of the good set with verified decompositions, and the observation that target (a) is already a
theorem, so the open core is purely the subset effect. I did not find a way to use a > 1 or composite e (target
(b)), and I see no way to repair the involution route.

---

## 9. Files (in the bundle, under `notes/fable-breakthrough-data/`; `README.md` there lists every file and command)

`e7/`: `bb2.c` (Theorem D search, emits certificates), `bb3.c` (D⁺), `bbL.c` (limit mode), `checkD.py`, `checkE.py`,
`checkL.py` (independent checkers), `thmD.py` + `harnessD.py` (general hub, soundness harness), `thmD2.py` +
`harnessD2.py` (general cells, prototype), `randtest.py`, `gametest.py`, `stress120.py`, `range/enum.c`, `range/scanD.c` (candidates, exact pass),
`bplus.py`, `crossB*.py` (Theorem B re-computation), `search.c`, `try1.py`, `sens.py` (non-uniform measure),
drivers, all logs, `results_D.txt`, and the certificate of 4,583,103,525. `es/`: `tp.c`, `squares.py`,
`admissible.py` and their outputs.

    gcc -O3 -o bb2 bb2.c -lm && ./bb2 7 3 4 5 2 7 2 11 1 13 1 17 1 19 1 -emit c.txt && python3 checkD.py c.txt
    gcc -O3 -o bbL bbL.c -lm && (ulimit -s unlimited; ./bbL 6 3 7 5 4 7 3 11 2 13 2 17 2 -emit L17.txt) && python3 checkL.py L17.txt
    python3 harnessD.py            # needs notes/e7/thmB-audit-data/falsify_2_400.out
    gcc -O3 -o enum range/enum.c && gcc -O3 -o scanD range/scanD.c -lm && ./enum 218243025 2000000000 | ./scanD 20000

The large certificates are not in the bundle; they are regenerated deterministically by these commands (SHA-256 of
the checked ones in `e7/sha.log`, `e7/sha_L.log`).
