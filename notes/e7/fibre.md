# Erdős Problem 7: the fibre lemma and the lcm values 10395, 12285, 17325 (Brief 97)

Branch `delegate/e7-fibre` (from `research-notes`), 13 Dec 2026. **The problem is open; nothing here proves it.**
Labels as in RULES.md: **paper** (a proof written here, not formalised), **computed** (C search, cross-checked,
not certified), **lit**. Code and data: `notes/e7/fibre-data/` (`check.sh` reproduces everything in about 6 s).

## Summary

* **Paper:** the fibre lemma (Lemma 1): if all moduli of a covering with distinct moduli > 1 divide N, p is a prime
  with p ∥ N and M = N/p, then p·minU(M) ≤ σ(M), where minU(M) is the least number of residues mod M that one class
  for each divisor d > 1 of M can leave uncovered.
* **Computed (three methods agree):** minU(945) = **191** and minU(1575) = **314** (exact).
* **Verdict (paper + computed):** 11·191 = 2101 > σ(945) = 1920, 13·191 = 2483 > 1920 and 11·314 = 3454 >
  σ(1575) = 3224. So **no covering with distinct moduli > 1 has all its moduli dividing 10395, 12285 or 17325**;
  in particular none of them is the lcm of an odd covering. Only minU(945) ≥ 175, minU(945) ≥ 148 and
  minU(1575) ≥ 294 are needed, and in threshold mode each of those closes after 31–63 search nodes, each node by an
  elementary counting bound (Lemma 3). These small traces are the natural certificates for Brief 99.
* **Bonus (computed):** the same test also excludes 20475 and 12 more of the 27 capacity-test survivors ≤ 10⁵
  (table in §4). With the density lemma and the capacity test (Mian–Siddique) this gives: **every odd covering has
  lcm ≥ 33075 = 3³·5²·7²** (computed + paper, not certified; 33075 has no prime p ∥ N, so Lemma 1 does not apply).

## 1. Definitions

For M ≥ 1 a *choice* on ℤ_M is a residue r_d ∈ ℤ/d for each divisor d > 1 of M. Its *uncovered set* is
U(r) = {x ∈ ℤ_M : x ≢ r_d (mod d) for every d}, and **minU(M) = min_r |U(r)|** (minU(1) = 1).
For U ⊆ ℤ_M and e ∣ M let c_e(U) = max_b |{u ∈ U : u ≡ b (mod e)}| (so c_1(U) = |U|, c_e(U) ≤ M/e).

Remark. A system that uses only some of the divisors of M (each at most once) leaves at least minU(M) residues
uncovered: adding congruences only shrinks the uncovered set.

## 2. The fibre lemma (paper)

**Lemma 1.** Let N ≥ 2, p a prime with p ∥ N, M = N/p. Let x ≡ a_i (mod m_i) (i ∈ I) be a finite covering of ℤ
with distinct moduli m_i > 1, all dividing N. Let U ⊆ ℤ_M be the set of residues mod M not covered by the
congruences with m_i ∣ M. Then

  p·|U| ≤ Σ_{e ∣ M} c_e(U) ≤ σ(M),  and hence p·minU(M) ≤ σ(M).

*Proof.* If m_i ∤ M then p ∣ m_i (as m_i ∣ pM), and since p² ∤ N we get m_i = p·e_i with e_i ∣ M and
gcd(p, e_i) = 1; distinct m_i give distinct e_i (e_i = 1 is the modulus p itself). Let I_B be the set of these i.
By the Chinese remainder theorem, x ≡ a_i (mod p·e_i) iff x ≡ j_i (mod p) and x ≡ b_i (mod e_i), where
j_i = a_i mod p and b_i = a_i mod e_i.

Fix j ∈ ℤ/p and u ∈ U. As gcd(p, M) = 1 there is x ∈ ℤ with x ≡ j (mod p) and x ≡ u (mod M). Whether x satisfies a
congruence with m_i ∣ M depends only on x mod M = u, and u ∈ U, so x satisfies none of them; since the system covers
ℤ, x satisfies some congruence with i ∈ I_B, which forces j_i = j and u ≡ b_i (mod e_i) (because e_i ∣ M). Hence
for every j,

  U ⊆ ⋃_{i ∈ I_B, j_i = j} {u ∈ U : u ≡ b_i (mod e_i)}.

Taking sizes and summing over the p values of j (each i ∈ I_B has exactly one j_i):

  p·|U| ≤ Σ_{i ∈ I_B} |{u ∈ U : u ≡ b_i (mod e_i)}| ≤ Σ_{i ∈ I_B} c_{e_i}(U) ≤ Σ_{e ∣ M} c_e(U),

the last step because the e_i are distinct divisors of M. Finally c_e(U) ≤ M/e gives Σ_{e∣M} M/e = σ(M), and
|U| ≥ minU(M) by the Remark. ∎

**Corollary.** If p ∥ N and p·minU(N/p) > σ(N/p), then no covering with distinct moduli > 1 has all moduli dividing
N; in particular N is not the lcm of an odd covering. (Oddness is not used.)

The thresholds: σ(945) = 40·6·8 = 1920, σ(1575) = 13·31·8 = 3224.

| N | p | M | needed: minU(M) ≥ | minU(M) (computed) | p·minU(M) vs σ(M) |
|---|---|---|---|---|---|
| 10395 = 3³·5·7·11 | 11 | 945 | 175 | 191 | 2101 > 1920 |
| 12285 = 3³·5·7·13 | 13 | 945 | 148 | 191 | 2483 > 1920 |
| 17325 = 3²·5²·7·11 | 11 | 1575 | 294 | 314 | 3454 > 3224 |

## 3. How minU is computed (paper lemmas behind `fibre.c`)

Let N = pM with p ∥ N again, and E = {e ∣ M}. Identify ℤ_N = ℤ_p × ℤ_M (CRT). A class r mod d with d ∣ M is
ℤ_p × (r mod d); a class mod p·e is {j} × (b mod e) — it lives in the single fibre j.

**Lemma 2 (exact decomposition).** minU(N) = min over choices r on ℤ_M of F(U(r)), where

  F(U) = min over maps φ : E → ℤ/p and residues b_e of Σ_{j ∈ ℤ/p} |U ∖ ⋃_{φ(e)=j} (b_e mod e)|.

(a) One may take the fibre of e = 1 (the modulus p) to contain nothing else; it contributes 0.
(b) Write G(U, S) = min over residues of |U ∖ ⋃_{e∈S} (b_e mod e)|. Then G(U, S ∪ T) + |U| ≥ G(U, S) + G(U, T)
for disjoint S, T, so splitting a block into an empty fibre never hurts: an optimal φ uses exactly min(k, p−1)
nonempty blocks on E′ = E ∖ {1}, k = |E′|.
(c) If k ≤ p − 1, F(U) = (p−1)|U| − Σ_{e ∈ E′} c_e(U).

*Proof.* The uncovered part of fibre j is {j} × (U minus the classes placed in fibre j), which gives the formula.
(a): moving any e out of the fibre of 1 cannot increase another fibre's count. (b): an optimal choice for S ∪ T
covers at most what optimal choices for S and T cover together: |U| − G(S∪T) ≤ (|U| − G(S)) + (|U| − G(T)).
(c): by (b) every e ∈ E′ gets its own fibre, and G(U, {e}) = |U| − c_e(U). ∎

For 945 with p = 7 (k = 7 > 6) there is exactly one pair block; with p = 5 (M = 189, k = 7 into 4 fibres) and for
1575 (k = 8 into 6) larger blocks occur; `fibre.c` enumerates the set partitions with exact G by a small DFS.

**Lemma 3 (search bound).** Order the divisors > 1 of M, and suppose classes are fixed for the first i of them,
leaving U_p ⊆ ℤ_M uncovered. Every completion of this to a choice on ℤ_N leaves at least

  (p−1)·|U_p| − p·Σ_{d not yet fixed} c_d(U_p) − Σ_{e ∈ E′} c_e(U_p)

residues of ℤ_N uncovered. *Proof.* Before the remaining moduli are placed, ℤ_p × U_p (p·|U_p| points) is
uncovered; the modulus p removes at most |U_p| of them (one fibre), each remaining d ∣ M at most p·c_d(U_p), each
p·e (e > 1) at most c_e(U_p). ∎

**Translation normalisation.** Translations of ℤ_M map choices to choices with the same uncovered-set size (and F is
translation invariant). Fixing classes in the order of the divisors, the translations that keep the earlier classes
are the multiples of g = lcm of the earlier moduli; they move r_d by the multiples of gcd(g, d), so r_d can be
restricted to [0, gcd(g, d)). Both programs enumerate only these representatives (e.g. r_3 = r_5 = 0 always).

## 4. Computations (computed; guides, not proofs)

Programs: `fibre.c` (Lemmas 2–3; `fibre N p [upper] [certfile]`), `brute.c` (direct search over choices on ℤ_N,
translation-normalised; with `prune`, the bound |V| − Σ_{remaining d} c_d(V); no fibre lemma), `sweep.py`.
Machine: 2 cores; every run below is under 2 s except the optional minU(4725) (99 s).

Cross-checks (all agree; `check.sh` output in `check.out`):

| N | minU(N) | how |
|---|---|---|
| 105, 135, 165, 189 | 35, 43, 63, 71 | brute **without pruning** (1.2–6.8 M leaves) = fibre with every p ∥ N |
| 315, 375, 495, 525, 585, 693, 735 | 74, 157, 138, 155, 170, 230, 231 | brute with pruning = fibre with every p ∥ N (incl. p = 3, where blocks of size ≥ 2 occur) |
| **945** | **191** | fibre p = 7 (0.05 s), fibre p = 5 (0.2 s), brute with pruning (0.8 s); witness re-counted in Python |
| **1575** | **314** | fibre p = 7 (1.3 s), brute with pruning (3.2 s); witness re-counted in Python |
| 4725 | 791 | brute with pruning (99 s) only |

(A first run of `brute` gave wrong values for N > 512 because of a too-small bitset; fixed, and the guard is in the
code. All numbers above are from the fixed version.)

Witnesses: 945: classes 0(3) 0(5) 0(7) 1(9) 2(15) 2(21) 4(27) 1(35) 7(45) 5(63) 8(105) 13(135) 76(189) 11(315)
16(945) leave 191 uncovered. 1575: 0(3) 0(5) 0(7) 1(9) 2(15) 2(21) 1(25) 3(35) 4(45) 16(63) 11(75) 8(105) 6(175)
22(225) 13(315) 29(525) 31(1575) leave 314.

**Sweep** (`python3 sweep.py 100000`): of the 27 odd non-deficient N ≤ 10⁵ that survive the capacity test
(`../literature-data/cap.py`), the test p·minU(N/p) > σ(N/p) (threshold mode) excludes 16:
10395, 12285, 17325, 20475 (13·1575), 24255 (11·2205), 26775 (17·1575), 31185 (11·2835), 36855, 45045, 48195,
58905, 65835, 69615, 77805, 79695, 94185. Each of the 16 threshold statements was re-checked by `brute` in
threshold mode (direct search, no fibre lemma). Not excluded: 33075 and 99225 (no prime p ∥ N), and 51975, 61425,
72765, 80325, 85995, 86625, 89775, 93555, 96525 (M too large for the current bitsets). From minU(4725) = 791
(computed, brute only): 61425 = 13·4725, 80325 = 17·4725 and 89775 = 19·4725 pass (13·791 = 10283 > σ(4725) = 9920),
but **51975 = 11·4725 fails the simple test** (11·791 = 8701 < 9920; p = 7 not tried).

**Consequence (computed + paper, not certified):** every odd N < 945 is deficient (density lemma; Lean in
centurion), every odd non-deficient N ≤ 33074 is excluded by the capacity test or by Lemma 1, so **every odd
covering has lcm ≥ 33075**. This relies on the capacity lemma of Mian–Siddique (Lean in their repo for their
instances ≤ 10⁴; for 10⁴ < N ≤ 33074 only `cap.py` was run) and on the computed minU values.

## 5. Certificate form (for Brief 99)

`fibre N p T certfile` searches for a choice leaving ≤ T uncovered and writes, in DFS order, one line per closed
node: `P r_1 … r_i | LB` (pruned by Lemma 3 with LB ≥ T+1) or `L r_1 … r_k | S|B|P value` (leaf; S/B: closed by
Lemma 2(c) or the same bound, P: exact partition search). For the three thresholds needed here **every line is a
P line**: `certs/minU945_ge175_p7.txt` (31 nodes, depth 3–4, e.g. `P 0 0 1 2 | 179`),
`certs/minU945_ge175_p5.txt` (43, depth 3–4), `certs/minU1575_ge294_p7.txt` (63, depth 3–5). A checker replays the normalised DFS from
the root: at a listed node it recomputes U_p ⊆ ℤ_M and the class counts c_d(U_p) and checks the Lemma 3 bound
≥ T+1; at an unlisted node it recurses into all normalised children. In Lean this is Lemma 1 + Lemma 3 + a
`decide`-sized computation on ℤ₁₃₅ (resp. ℤ₂₂₅) at ≤ 63 nodes — much smaller than an exhaustive certificate.
(Note Lemma 3 for N = 945 gives a lower bound on minU(945), which then feeds Lemma 1 for 10395; one could also
combine both steps.)

## 6. Not done / next

* Nothing here is in Lean (Brief 99). The capacity test between 10⁴ and 33074 is not certified.
* 33075 = 3³·5²·7² and 99225 have no prime p ∥ N: needs a different lemma (e.g. fibres over p² ∥ N).
* 51975: the simple test fails with p = 11; try p = 7 (M = 7425) or the sharper Σ_e c_e(U) form of Lemma 1, which
  needs a joint search over U rather than minU alone.
* Larger M: widen the bitsets in `fibre.c` (M ≤ 512 now) to treat the remaining survivors ≤ 10⁵.
