# Brief 148 (E7): cells x mod Q (Theorem D_Q) — statement, proof, C search, checker, first runs

Branch `delegate/e7-cells` (from `research-notes`). Data and code: `notes/e7/cells-data/`. Labels: **paper** (proof
below), **computed** (exact `__int128` / Python integers), **heuristic**. Erdős Problem 7 remains open.

## 1. Theorem D_Q [paper]

Notation as in `notes/fable-breakthrough.md` §1.1 (blocks, index sets, G[S], F = G[V], Shearer region SR, facts
(R1)–(R4), (A1), Lemma L). N = ∏ p_i^{S_i}, Q = ∏ p_i^{R_i} | N, Q > 1.

**Cells.** For c ∈ ℤ/Q the cell X^c = {x ≡ c (mod Q)} is identified with ℤ/(N/Q) by x = c + Qx′. Its coordinates are
x′ mod p_i^{S_i−R_i} for the i with S_i > R_i, so q_i = p_i^{S_i−R_i}.

* **(C1) [paper].** Let a (mod m), m = ∏ p_i^{e_i}, g = gcd(m, Q). The class meets X^c iff c ≡ a (mod g). Inside such a
  cell it is a class with index set B = {i : e_i > R_i} and blocks(m) = ∏_{i∈B} q_i / p_i^{e_i−R_i}; if B = ∅ (m | Q)
  it is the whole cell. *Proof.* Prime by prime: x ≡ a (mod p^e). If e ≤ R this reads c ≡ a (mod p^e) and puts no
  condition on x′. If e > R it needs c ≡ a (mod p^R) and then, since Q = p^R·Q′ with p ∤ Q′, reads
  x′ ≡ (a − c)/p^R · Q′^{−1} (mod p^{e−R}): one residue mod p^{e−R} of the coordinate ℤ/p^{S−R}. ∎
* **Normalisation.** If a covering with distinct moduli dividing N exists, there is one that uses *every* divisor
  m > 1 of N (add the missing classes with any residue) and in which, for every prime p | Q, the class mod p is
  0 (mod p) (translate by the CRT solution t of t ≡ −a_p (mod p), p | Q). Below, an **assignment** ρ gives every
  divisor m > 1 of N with g = gcd(m, Q) > 1 a residue ρ_m mod g, with ρ_p = 0 for the primes p | Q. Base divisors
  (g = 1) meet every cell; β = their common load in each cell.

For an assignment ρ, cell c is **killed** if ρ_m ≡ c (mod m) for some m | Q, and otherwise has load
λ_c(ρ) = β + Σ_{m: g_m > 1, B_m ≠ ∅, c ≡ ρ_m (mod g_m)} ℓ(m), ℓ(m) = blocks(m)·e_{B_m}.

> **Theorem D_Q.** If for every assignment ρ some cell c is not killed and λ_c(ρ) ∈ SR (of ℤ/(N/Q)), then no system
> of congruences with distinct moduli > 1 dividing N covers ℤ. The same holds if "λ_c(ρ) ∈ SR" is replaced by
> "some enlargement of the classes in cell c has load in SR", where an **enlargement** replaces, inside cell c only,
> a class with index set B by the class with the same residue on a nonempty T ⊆ B (blocks_T = ∏_{i∈T} q_i/p_i^{t_i},
> t_i = e_i − R_i), independently in each cell.

*Proof.* Take a covering, normalised as above, and let ρ_m = a_m mod g_m. Every cell must be covered. For the cell c
given by the hypothesis: no class mod m | Q contains it (it is not killed), so by (C1) the classes meeting X^c are
the base classes and the m with c ≡ ρ_m (mod g_m), B_m ≠ ∅, i.e. the classes of λ_c(ρ) — inside X^c they form a
system whose load is λ_c(ρ) ∈ SR (or, enlarged, a superset system with load in SR). By Shearer in block form
(fable report §1.1) that (enlarged) system leaves ≥ F > 0 points of X^c uncovered, hence so does the original.
Contradiction. ∎ For Q = 3 this is Theorem D (σ(m) = ρ_m; the cell 0 is killed by 0 mod 3).

**Certificates.** A node fixes ρ on a set of divisors; A = alive cells (not killed, current load a^v ∈ SR, F_v > 0),
U = undecided divisors (each still free to take any residue mod g).

* **(T_Q) leaf.** Integers θ_v ≥ 0 (v ∈ A) with
  Σ_{τ∈U} max_{ρ mod g_τ} Σ_{v∈A, v≡ρ (mod g_τ)} θ_v·cost_v(τ) < Σ_{v∈A} θ_v F_v,
  cost_v(τ) = blocks(τ)·G_v[V∖B_τ] (plain) or min_{∅≠T⊆B_τ} blocks_T(τ)·G_v[V∖T] (enlarged); cost_v(τ) = F_v if B_τ = ∅.
* **(A) leaf.** One v ∈ A, no τ ∈ U has B_τ = ∅, and a^v + Σ_{τ∈U} ℓ(τ) ∈ SR (exact test (R4)).
* **Branch** on τ ∈ U: one child per distinct nonempty set {v ∈ A : v ≡ ρ (mod g_τ)}, ρ = 0, …, g_τ − 1; one child
  if all are empty.

> **Proposition [paper].** A finite tree with (T_Q)/(A) leaves proves the hypothesis of Theorem D_Q (resp. its
> enlarged form, if the cost uses enlargements and assigned classes are enlarged in any fixed way).

*Proof.* Leaf (A): every completion adds to a^v a sub-multiset of U; down-closed (R1). Leaf (T_Q): suppose a
completion makes every v ∈ A bad, and let X^v ⊆ U be the undecided classes it puts into v. If some τ ∈ X^v has
B_τ = ∅, then F_v ≤ cost_v(τ). Otherwise the (cheapest-enlarged) load a^v + X^v is outside SR, and Lemma L with
u = a^v ∈ SR gives F_v ≤ Σ_{τ∈X^v} cost_v(τ). All costs are ≥ 0 (G_v[S] > 0 on SR). Multiply by θ_v, sum over A, and
regroup by τ: Σ θ_v F_v ≤ Σ_τ Σ_{v∈A, v≡ρ_τ} θ_v cost_v(τ) ≤ Σ_τ max_ρ (…), contradicting (T_Q). Branching:
children with the same alive set are the same node (dead cells stay dead: killed is permanent, and outside SR is
preserved by adding load, (R1)); a residue whose alive set is empty puts load only on dead cells, so the resulting
loads are entrywise ≤ those of any other child and the alive set is the same or larger — dominated. ∎

**Symmetry [paper].** Let H be the group of maps c ↦ uc + t of ℤ/Q with u a unit and rad(Q) | t (the affine maps of
ℤ/N that keep 0 (mod p) for every p | Q, reduced mod Q; every unit mod Q lifts to a unit mod N). An affine map of ℤ/N
sends a covering using every divisor to another one, class a (mod m) to ua + t (mod m). At a node with path P
(the residues placed so far, the fixed primes included, classes placed on no alive cell excluded) the node state
(alive cells, their loads, the undecided classes) is invariant under Stab_H(P), so the branching class τ needs only
one child per Stab_H(P)-orbit on ℤ/g_τ (the program takes the least element of each orbit, then applies the
dedupe/dominance rule). Children that share an alive set are again the same state, and the claim proved below a
node ("every completion of this state leaves a good cell") depends only on the state, not on the path, so reusing
a child for a second representative is sound. `-sym` switches this on; `checkQ.py` recomputes the stabiliser and the
orbit representatives itself.

**Enlargement of assigned classes [paper].** In cell v an assigned class may be enlarged to any T; the program
takes the T minimising blocks_T·G_v[V∖T] at that moment, the checker re-derives the same T. Soundness does not depend
on the rule.

## 2. Code and checks [computed]

* `cells.c`: search, exact `__int128` (G updated by (A1), membership by (R4)); θ from a float optimisation of
  λ_v = θ_v F_v over the simplex (exponentiated gradient, exact ternary search when two cells are alive), then
  θ_v = ⌊λ_v 2⁸⁰ / F_v⌋ checked exactly (overflow guard: a sum over 2¹²⁰ counts as failure, never as success).
  Emits certificates. Rule (A) is tried when ≤ 2 cells are alive.
* `checkQ.py`: independent checker written from §1 (own divisor enumeration, G recomputed from scratch by the
  recursion at every change, loads as dicts, Python integers). It does not share code with `cells.c`.
* **Soundness harness** `harnessQ.py` (`runs/harnessQ.log`): Brief 132's 421-N table of exact minU (N ≤ 400; 50 N
  with a covering), every Q | N with 2 ≤ Q ≤ 60, in the four modes plain / enl / sym / enl+sym: 6,780 runs, 2,372 on
  N with a covering; 4,346 certifications on 304 N; **0 violations**; 150 random certificates re-checked by
  `checkQ.py`: 150 VERIFIED. (A first harness version counted "NOT-CERTIFIED" as a certification by substring match
  and reported false "violations", all of them base failures; fixed before the runs reported here.)
* **Stress test** `stressQ.py` (`runs/stressQ.log`): Erdős's covering with least modulus 3 (divisors ≥ 3 of 120)
  exists, so with `-minmod 3` no multiple N ≤ 2040 of 120 may be certified for any Q | N, Q ≤ 64: 1,256 runs (four
  modes), **0 violations**, 1,204 of them went past the root (the Fable harness had 8 of 136 going deeper than two
  nodes).
* Sanity: 4,583,103,525 with Q = 3: plain 2,519 nodes, enlarged 1,291 nodes, both VERIFIED by `checkQ.py`
  (`runs/c4583_3e.txt` kept).

## 3. Runs [computed; search verdicts unless marked VERIFIED]

All runs: `cells.c` (binary `cells_b` = same source with progress output), one core each, CPU-time limits. "done" is
the program's estimate of the fraction of the tree closed (each child gets an equal share of its parent's weight);
it is a rough guide only.

**4,583,103,525 (sanity, already excluded by Theorem D).** Q = 3: plain 2,519 nodes, enlarged 1,291 (bb2: 843).
Q = 9 with symmetry: plain 18,274 nodes, 8 s, `checkQ.py` VERIFIED. Q = 9 without symmetry: no verdict in 100,000
nodes. So on this n finer cells make the tree larger, not smaller.

**105,411,381,075 = 3⁴·5²·7²·11·13·17·19·23 — not settled.**

| Q | mode | nodes | CPU | done (est.) | verdict |
|---|---|---|---|---|---|
| 3 | enl + sym | ~200,000 | 335 s | 31 % (flat after 100 s) | none (stopped) |
| 9 | enl + sym | 215,370 | 1,100 s | 2.7 % | none (limit) |
| 9, 15 | enl, no sym | — | 8 / 4 min | — | none (stopped) |
| 15, 45 | root only | 1 | — | — | root LP Φ = 1.416 |

No refutation either: no node was reached where every cell is outside SR, so the kill criterion (an explicit
assignment defeating Q = 9, 15 and 45) is **not** met; the question stays open for this n.

**Root LP values (`runs/rootphi.log`).** At the root, the best fractional θ gives Φ = min_λ Σ_τ max_ρ Σ λ_v r_v(τ)
(a leaf needs Φ < 1):

| n | Q = 3 | Q = 9 | Q = 15 | Q = 45 |
|---|---|---|---|---|
| 4,583,103,525 | 1.2272 | 1.2272 | 1.3116 | 1.3116 |
| 22,915,517,625 | 1.2562 | 1.2562 | 1.3400 | 1.3400 |
| 105,411,381,075 | 1.3385 | 1.3385 | 1.4163 | 1.4163 |

Refining 3 → 9 (or 15 → 45) leaves the root LP value **unchanged** (to 6 digits, all three n), and conditioning on
5 as well makes it worse. Enlargements do not change the root value (the cheapest T is B at the base load). So the
tangent-plane (Lemma L) relaxation gains nothing from finer cells at the root; any gain must come from integrality
deeper in the tree, and that is paid for by more children per branching (up to 6 for a class mod 9d, 24 at Q = 45).
*Heuristic explanation:* at the root all alive cells carry the same base load and the symmetry group acts
transitively on them, so the optimal λ is uniform; with uniform λ a class's contribution is (share of alive cells it
can reach) × (its tangent cost in a cell), and this product is the same whether the hub digit is read mod 3 or mod 9.
Not proved.

**22,915,517,625** (plain first-digit D refuted there; D⁺ settles it): Q = 9 plain + sym, 600,000 nodes / 233 s,
31 % — no verdict; Q = 9, 15, 45 enl + sym, 60 s each: no verdict. Cells do not rescue plain D here quickly.

**The 24 other unsettled n in (105,411,381,075, 2·10¹¹]** (Fable §2.2; plain D had hit its 20,000-node limit, D⁺
was never run): Q = 3 with enlargements and symmetry, 40 s each (`runs/u24.log`), then 150 s for the six with the
highest progress estimate (`runs/u6_long.log`). **14 settled** (search verdicts; certificates regenerate deterministically, see `cells-data/README.md`;
`checkQ.py` results in `runs/u24_checked.log`):

| n | nodes | checkQ.py |
|---|---|---|
| 138,699,185,625 | 3,714 | VERIFIED |
| 151,242,416,325 | 48,526 | not run |
| 155,607,276,825 | 61,814 | not run |
| 160,408,623,375 | 62,544 | not run |
| 170,884,288,575 | 11,988 | VERIFIED |
| 178,741,037,475 | 17,158 | VERIFIED |
| 179,819,414,775 | 53,428 | not run |
| 182,669,411,925 | 6,822 | VERIFIED |
| 183,082,925,025 | 4,142 | VERIFIED |
| 185,724,814,275 | 16,470 | stopped unfinished |
| 192,220,753,725 | 26,518 | not run |
| 194,178,859,875 | 5,242 | VERIFIED |
| 195,763,993,425 | 54,984 | not run |
| 196,200,479,475 | 7,460 | VERIFIED |

10 still open (no verdict in 40 s): 132,910,002,225; 142,076,209,275; 145,568,097,675; 160,891,055,325;
165,646,455,975; 169,574,830,425; 171,986,990,175; 175,685,635,125; 187,907,244,525; 197,073,451,575. All of these
are above the bound, so they do not move it while 105,411,381,075 stands. (The Python checker recomputes G from
scratch, ~1 min per 1,000 nodes at k = 8, so the large certificates were not checked in the time box.)

**Limit mode (item 4): not attempted.** Tails per cell need their own identities (the hub′ coordinate becomes
3^{s−2} for Q = 9), and the root-LP observation above suggests no gain at the root; not worth it before the finite
case moves.

## 4. Verdict

* Theorem D_Q with enlargements and symmetry is proved (paper, §1) and implemented with an independent checker; the
  harness and the 120-covering stress test find no violation in 8,036 runs.
* **The bound does not move: 105,411,381,075 is not settled** by Q = 3, 9 (enl + sym) in the runs above, and there
  is no counter-assignment either. The new and, I think, main finding is negative: the root LP value is identical
  for Q = 3 and 9 (and for 15 and 45), with 5 in Q it is worse, and in practice the Q = 9 trees are larger than
  the Q = 3 ones on every n tried. Conditioning on more digits is not the lever for this n.
* By-product: 14 of the 24 unsettled n up to 2·10¹¹ fall to D_3⁺ with symmetry (7 certificates independently
  VERIFIED so far); 10 remain, plus 105,411,381,075.
* What might move 105,411,381,075: a stronger leaf than Lemma L's tangent plane (second-order terms, or exact
  membership with more than two alive cells), or a better branching order; not cell refinement.
