# Brief 146: hostile audit of Theorem D, D⁺, D^∞ and the bound 105,411,381,075

Branch `delegate/e7-thmD-audit` (from `research-notes` 5910382). Data and code: `notes/e7/thmD-audit-data/`.
Audited text: `notes/fable-breakthrough.md` §1–§3. Labels: **paper** (re-derived here), **computed** (exact
arithmetic, own code). Nothing here is Lean. Both problems remain open.

## Verdict

**No false exclusion and no gap found.** Every step of §1 re-derives from the statements (§1 below). An own checker
(Rust, exact: every `i128` operation overflow-checked, plus a num-bigint mode), written from §1 of the report only,
accepts every certificate tried: **all 729 plain-D certificates below the bound** (415,339 nodes, including the four
headline numbers), **the six-prime limit certificate (3; 5,7,11,13,17)^∞** (1,270,983 nodes; regenerated with `bbL`,
SHA-256 identical to the report's), and **12 of the 13 D⁺ certificates** (the 13th, 75,293,843,625 with
1,083,979 nodes, was not finished in the time box — see "Open"). The candidate list was re-enumerated with an own
enumerator (identical set, 99,684) and **all 98,942** Theorem B verdicts (not only 2,000) were re-computed with an own
exact test: same split 73,482 / 25,460; the other 742 candidates fail both B tests and are exactly the 729 + 13 of the
report. The kill criterion was not met.

What this does **not** establish: the bound still depends on the 13th D⁺ certificate (75,293,843,625), on Theorem B as
used in the project (audited in Brief 132) and on the project's Lean result below 218,243,025. Status of the bound:
paper + computed, two independent implementations; **not Lean**.

## 1. Proofs (paper)

| step | verdict | remark |
|---|---|---|
| block polynomial, recursion on lo = min S | verified | a partial partition either leaves lo uncovered, puts it in {lo}, or in one B ∋ lo with \|B\| ≥ 2 |
| G[S] = ∏_{i∈S} q_i · Z_{H(S)} | verified | disjoint blocks = independent sets of Γ restricted to H(S) |
| (A1) affine steps | verified | terms with B ∈ π give −α_B·G[S∖B]; others do not involve α_B |
| (R1) open, 0 ∈ SR, down-closed | verified | finitely many H, so open; Z_H = Z_{H∖B} − w_B Z_{H∖N[B]}, both coefficients free of w_B |
| (R2) Z_H ≤ Z_{H′} on SR; closure point with F > 0 is in SR | verified | at a closure point F ≤ Z_H for all H by continuity |
| (R3) path lemma | verified | |
| (R4) incremental test, any order | verified | ⇐: affine segments, F > 0 at both ends, start 0 ∈ SR, then (R3); ⇒: (R1). Also tested: 6,000 random instances vs. the definition (all Z_H > 0), 0 mismatches |
| Shearer in block form | verified | E_B depends only on coordinates in B; P(E_B) ≤ w_B; Shearer's theorem holds with P(A) ≤ p; P(no E) ≥ Z_Γ(w) = F/N |
| Remark: Theorem B ⟺ (φ-enlarged load ∈ SR) | verified | splitting off singletons gives F = ∏ y_i · Z(ū). ⇐ needs every y_i > 0: adding the singletons one at a time inside SR, F = ∏_{added} y_i ∏_{rest} q_i stays > 0, so no y_i ≤ 0 |
| Lemma L | verified | (M) monotonicity of G[S] along coordinate steps inside SR; induction step uses (A1), (M) with β = α^{j−1} ∈ SR, then (R3) on the segment |
| (D1), (D2) | verified | v + 3x′ ≡ a (mod 3^t d), 3 \| a − v ⇔ x′ ≡ (a − v)/3 (mod 3^{t−1}d); t = 1 drops hub′ |
| Theorem D | verified | translation keeps moduli; unused / fibre-0 splittable classes only add load; distinct moduli ⇒ at most one class per modulus, so the load is ≤ β + Σ ℓ(m) entrywise |
| leaf rule (A) | verified | (R1) |
| leaf rule (T) | verified | needs a^1, a^2 ∈ SR (Lemma L's hypothesis) — the checker enforces both even when a = 0 or a = b; a, b − a ≥ 0 |
| D⁺ and its tree rule | verified | enlargement = coarser modulus ⊇ class; the per-fibre cheapest T at a leaf is a legitimate choice for each completion; enlargements fixed at branch nodes are recorded in the certificate and re-checked |
| tail identities (D^∞) | verified | geometric series per coordinate: hub′ Σ_{f≥1} 2·3^{a−f}·… → 3^a, prime Σ_{e≥1}(p−1)p^{c−e} → p^c, real part 3^a − 1, p^c − 1. Re-checked in Fractions for every index set of four cap systems (`tails.py`, 260 identities, 0 failures) |
| "tails stay undecided for ever" | verified | (T) uses only an upper bound for the total undecided weight per index set, whatever the split; (A) adds all of it |
| St(P) ⇒ no P-smooth covering | verified | density coordinates make SR independent of N (homogeneity); a missing coordinate/prime carries zero load and changes no Z_H |
| domination lemma | verified | 3^t∏p′^e ↦ 3^t∏p^e is injective, keeps base/splittable and index sets, does not decrease densities |
| ω ≥ 7 corollary | verified | 3 ∤ L: σ(L)/L − 1 < 1616615/829440 − 1 = 0.9490 < 1; 3 \| L: the i-th smallest of five distinct primes ≥ 5 is ≥ (5,7,11,13,17)_i |

## 2. Own checker (computed)

`thmD-audit-data/dchk/` (Rust; `cargo build --release`). It rebuilds base and splittable classes from N (or caps, in
limit mode, with its own tails), requires the certificate's class list to be exactly that set, rebuilds the tree
(plain: from leaf paths — complete, unambiguous, both children present, no class decided twice; D⁺/limit: preorder),
walks it with both fibre loads, tests membership by (R4) one class at a time (and cross-checks every step's F against
(A1)), and checks every (T) / (A) leaf exactly. A mutation test (`mutate.py`) shows it rejects: a deleted, duplicated
or re-routed leaf, a dropped class, a wrong header (5³, extra 23), and 40 of 40 random θ changes.

| certificate | nodes | result |
|---|---|---|
| 4,583,103,525 (SHA = report's) | 843 | VERIFIED (i128-checked and bignum) |
| 13,749,310,575 | 6,509 | VERIFIED (both modes) |
| 15,058,768,725 | 270,595 | VERIFIED (i128-checked) |
| 16,643,902,275 | 731 | VERIFIED (both modes) |
| **all 729 plain-D trees below the bound** | 415,339 total | **729 VERIFIED** |
| D⁺: 22,915,517,625; 35,137,127,025; 41,247,931,725; 44,303,334,075; 45,176,306,175; 50,414,138,775; 56,961,429,525; 68,746,552,875 | 21,443 … 355,651 | VERIFIED |
| D⁺: 83,219,511,375; 94,935,715,875; 96,245,174,025; 101,483,006,625 | 16,255; 63,111; 10,443; 32,407 | VERIFIED |
| D⁺: 75,293,843,625 | 1,083,979 | **not checked** (the `bb3` regeneration alone ran > 4 min and was stopped at the time box; check estimated 30 min more) |
| (3; 5,7,11,13,17)^∞, caps (7; 4,3,2,2,2), SHA = report's | 1,270,983 | VERIFIED (353 s) |
| (3; 5,7,11,13)^∞ | 7 | VERIFIED (both modes) |

All certificates were regenerated with the report's search programs (`bb2`, `bb3`, `bbL`); only the checking is
independent. "i128-checked" is exact: every add/sub/mul aborts on overflow; none did.

## 3. Falsification (computed)

* **Brief 132's 421-N table, every hub prime** (`harness.py table`; own generalised Theorem D for hub p with p − 1
  fibres, own branch-and-bound with (A) and weighted (T) leaves, plain and D⁺; and, where (p−1)^#classes ≤ 2^14, the
  hypothesis of Theorem D decided by enumerating every σ, with SR by the definition when the graph is small and by
  (R4) otherwise, asserting they agree): 777 (N, p) pairs, **136 on N with a covering**; 638 exclusion claims;
  **0 violations**; tree certified but hypothesis false: 0. On all 136 covering pairs both searches fail (as they must).
* **Erdős's covering with least modulus 3** (`stress.py`): found and re-verified a covering of ℤ/120 by the 14
  divisors ≥ 3; all multiples N ≤ 1200 of 120, hubs 3 and 5, moduli ≥ 3: 20 pairs, **0 claims**.
* **Random tiny product spaces** (`harness.py rand`, two seeds, 6,000 systems): Shearer in block form vs. counting
  uncovered points (4,776 tests), Lemma L vs. the definition (4,776), (R4) vs. the definition (6,000): **0 failures**.
* **Limit mode on prime sets containing 2** ((3; 2), (3; 2,5), (3; 2,5,7), (3; 2,5,7,11), caps varied, 7 runs): `bbL`
  never certifies; it stops at once with "base not in region". This test is **weak**: with 2 present the base density
  is already ≥ 1, so it only shows the tails/base bookkeeping does not fake a pass. Nothing stronger was found for the
  limit mode in the time box; its soundness rests on §1 (tail identities, domination) and on the checker.

## 4. The bound's bookkeeping (computed)

* **Own enumerator** (`myenum.c`, DFS with sound over-bounds, long double with 10⁻⁹ slack, primes to 1.5·10⁷ and an
  explicit "list exhausted" counter = 0): [218,243,025, 105,411,381,075) has **99,684** candidates (σ(n) ≥ 2n,
  ψ(n) ≥ 1); also 1,726 below 2·10⁹, 17,123 in [2·10⁹, 2·10¹⁰], 4,148 below 4,583,103,525 (Brief 132's count). Exact
  re-test in Fractions: all 99,684 satisfy both conditions (min ψ = 1.00000014 at 38,684,975,175). The set equals the
  report's `enum.c` output on the same half-open range (its one extra line is the upper end 105,411,381,075).
* **Theorem B, all 98,942 (not a sample)** (`dchk --thmB`: whole space ℤ/N, one class per divisor > 1, φ = id, then
  BFF's φ 3·p^j ↦ p^j, exact (R4) test): all 98,942 excluded, **73,482 by φ = id and 25,460 only with BFF's φ** — the
  report's numbers exactly. The test relies on the Remark of §1.1 (verified above) as the bridge to the project's
  formulation; the random 2,000 required by the brief are a subset (`b2000.out`).
* **Partition:** candidates = (98,942 B-excluded) ⊔ (742 in `results_D.txt` below the bound); the 742 fail both B tests
  (`nonB.out`, 742 × "0 0") and are exactly 729 D + 13 D⁺.

## Open

* **75,293,843,625** (D⁺, 1,083,979 nodes): regenerating and checking it with this checker needs about 30–40 min
  (estimated from 68,746,552,875: 355,651 nodes, 319 s). Until it is checked, the independently checked bound is
  "lcm ≥ 75,293,843,625" (every candidate below it is checked here), and 105,411,381,075 rests additionally on the
  report's own checker for this one tree. A faster D⁺ leaf test (incremental per-index-set minima) would do it.
* Limit mode: no non-trivial falsification test (see §3); the seven-prime certificates were not re-checked.
* Nothing is in Lean (Brief 147).
