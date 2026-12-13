# Erdős Problem 7 (odd coverings): where things stand (Brief 109, internal synthesis)

Branch `delegate/e7-synthesis` (from `research-notes` 8c9b969), 13 Dec 2026. **For Adeel's own review; not for
publication.** **The problem is open. Nothing in this project proves or disproves it.**

Sources: `notes/e7/literature.md` (Briefs 96, 100, 103), `fibre.md` (97), `l410.md` (101), `bff.md` (105) on
`research-notes`; the Lean package `erdos7/` on `main` at 2262b40 (Briefs 98, 99, 102, 104). Briefs 106–108 are running
in parallel and are **not** reflected here as done.

**Labels** (RULES.md, plus how the literature was checked):

* **lit-ref**: refereed paper. **lit-pre**: preprint, not refereed. **[read]**: the statement was read in the paper in
  an earlier brief. **[memory]**: second-hand, not checked in this project.
* **Lean**: kernel-checked in `erdos7/`, standard axioms only (`bash scripts/audit_erdos7.sh`: 134 theorems).
  **Lean-ext**: Lean outside this repo.
* **paper**: a proof written in our notes, not formalised. **computed**: exact rational or integer arithmetic, a guide
  and not a proof. **heuristic**: anything weaker, including every "not found in print".

In this note, an *odd covering* is a finite set of congruences with **distinct odd moduli > 1** that covers ℤ. Q is the
lcm of its moduli.

---

## 1. The question and who asked it

* Erdős introduced covering systems (1950) and, with Selfridge, asked whether an odd covering exists. Selfridge offered
  a prize for an example; Erdős offered one for a proof that none exists. **lit [memory]**; erdosproblems.com/7 lists it
  as open **[read, Brief 96]**.
* Schinzel (1967): an odd covering would exist if some covering had no modulus dividing another. BBMST later ruled
  that kind of covering out (Invent. Math. 2022, Thm 1.2), so that route is closed. **lit-ref [read]**
* The problem is stated in Lean in google-deepmind/formal-conjectures (`erdos_7`, `sorry`) **[read]** and here as
  `Erdos7.OddCoveringExists : Prop` (Basic.lean; stated, not proved either way). **Lean (statement only)**

## 2. What is known (literature, with credits)

### 2.1 Structure of a hypothetical odd covering

| result | credit | status |
|---|---|---|
| no odd covering with Q {3,5,7,11}-smooth | Churchhouse 1968 (as cited by BFF); Berger–Felzenbaum–Fraenkel 1986 (any exponents) | lit-ref [read BFF; Churchhouse not reachable] |
| per-lcm test ψ(N) < 1 ⇒ N is not the lcm of an odd covering ("BFF I") | BFF, Acta Arith. 45 (1986) 375–379 | lit-ref [read; proof re-checked, Brief 105 §8] |
| sharper per-lcm test g(w̄, z̄) < 2 ("BFF II"); hence **ω(Q) ≥ 6** (Churchhouse's {3,5,7,11,13} conjecture) | BFF, Acta Arith. 48 (1987) 73–79 | lit-ref [read; proof checked, with one gap G1 that we filled for p₁ = 3, Brief 105] |
| Shearer-type lower bound on the uncovered density; closed form of Z over divisor sets (Thm 3); square-free ⇒ ≥ 18 primes | Simpson–Zeilberger, Acta Arith. 59 (1991) 59–70 | lit-ref [read] |
| square-free ⇒ ≥ 22 primes | Guo–Sun, Adv. Appl. Math. 35 (2005) | lit-ref [read: abstract] |
| min modulus of any distinct covering ≤ 10¹⁶ | Hough, Ann. of Math. 181 (2015) | lit-ref [memory] |
| **every distinct covering has a modulus divisible by 2 or 3**, so an odd covering has 3 ∣ Q | Hough–Nielsen, Duke 168 (2019), Thm 1 (and the Shearer-type Thm 2, credited by them to SZ) | lit-ref [read] |
| **no odd covering with square-free moduli** | BBMST, Algebra & Number Theory 15 (2021) 609–626, Thm 1.1 | lit-ref [read: abstract] |
| 2 ∣ Q, or 9 ∣ some modulus, or 3 and 5 divide moduli; min modulus < 616000; Schinzel's conjecture | BBMST, Invent. Math. 228 (2022) | lit-ref [read] |
| **45 ∣ Q**; **some modulus ≤ 9** | Dai–Li–Li–Yi, arXiv:2611.15110v1 (11 Nov 2026) | lit-pre, computer-assisted, code not public, Thm 1.2 run only in C++ [read §1, §4–5] |
| odd Q > 10⁶ (implied by their Table 2, all even; not stated by them) | McNew–Setty, arXiv:2507.23041 v2 | lit-pre; **argument as written depends on their Lemma 4.10, false for sets (§4.1)** [read in full] |
| **odd Q > 10⁴, in Lean** | Mian–Siddique, arXiv:2607.25628, repo `centurion` (Lean 4.30, 63 theorems, standard axioms) | lit-pre + Lean-ext [read] |

Variants (not the problem): odd coverings **do** exist if one modulus may repeat (Harrington–Sun–Wong, Discrete Math.
2022; Bispels et al., arXiv:2507.16135, multiplicities t₉ ≤ 3, …). **lit [read: abstract, tables]**

### 2.2 What the literature does not contain (heuristic: "not found", Briefs 96, 100, 103)

* No paper we found states a **numerical lcm bound** for odd coverings beyond what is in §3's table. In particular,
  the number 218,243,025 that BFF's tests give (§4.3) appears nowhere that we found.
* No direct search for odd coverings has been published that we know of; published work only excludes lcm values.
* No erratum or later version of McNew–Setty's Lemma 4.10 exists (arXiv v1 and v2 read; web search, Brief 103).

## 3. One table: lower bounds and exclusions for an odd covering

Status key: **refereed** / **preprint** / **computed** (exact arithmetic, uncertified) / **Lean-certified**.
"here" = this project.

| bound or exclusion | source | status |
|---|---|---|
| Q non-deficient: 2Q ≤ σ(Q); hence Q ≥ 945 | density lemma (folklore; also Mian–Siddique); here `two_mul_lcm_le_sigma`, `odd_covering_lcm_ge_945` | **Lean-certified** (here) |
| Q > 10,000 | Mian–Siddique 2026 | **Lean-certified** (external; not imported, stated as `MianSiddiqueStatement`) |
| no covering with all moduli dividing 945p or 1575p (p ≥ 11 prime); so Q ∉ {10395, 12285, 17325, 20475, 26775} | here (fibre lemma, Briefs 97, 99) | **Lean-certified** |
| Q ≥ 33,075 | here (fibre lemma + capacity test, Brief 97) | computed + paper (superseded) |
| **Q > 100,000** | here (Shearer on the CRT graph + kernel Z certificates, Brief 104) | **Lean-certified**: `odd_covering_lcm_gt_100000` |
| Q > 10⁶ | McNew–Setty (implicit) | preprint; argument unsupported as written (§4.1), conclusion true by our Theorem A (computed) |
| Q ≥ 11,486,475 | here (Theorem A = Shearer 1985 / SZ / HN Thm 2, applied to D(n); Brief 101) | paper + computed |
| ω(Q) ≥ 6 (so no {3,5,7,11,13}-smooth Q) | BFF 1987 | **refereed** |
| no {3,5,7,11}-smooth Q, any exponents | Churchhouse 1968, BFF 1986; reproved here by Theorem A (min Z = 1/32) | **refereed**; ours paper + computed |
| **Q ≥ 218,243,025** = 3³5²7·11·13·17·19 (first survivor) | BFF I + II (1986–87) evaluated for every odd non-deficient n (Briefs 103, 105; two independent implementations agree on all 450,566 values) | **refereed** theorem (with gap G1 filled here for p₁ = 3, paper) + **computed** |
| 3 ∣ Q | Hough–Nielsen 2019 | **refereed** (in Lean only as a hypothesis: `three_dvd_lcm_of_houghNielsen`) |
| no square-free odd covering | BBMST 2021 | **refereed** (Lean, conditional: `exists_not_squarefree_of_BBMST`) |
| 45 ∣ Q; a modulus ≤ 9 | Dai–Li–Li–Yi 2026 | **preprint** (stated as Props only) |

**Best known (honest summary):** proved in refereed print plus exact computation, Q ≥ 218,243,025; certified in Lean,
Q > 100,000. The gap between these two is what Briefs 106–107 aim at.

## 4. What this project found

### 4.1 New: McNew–Setty's Lemma 4.10 is false for sets of distinct moduli (Brief 101)

* **The lemma** (arXiv:2507.23041, Lemma 4.10, the same text in v1 and v2): for any set or multiset V of moduli and any
  choice of classes, covered proportion ≤ 1 − Z_V(1), where Z_V(λ) = Σ over pairwise-coprime I ⊆ V of
  (−λ)^{|I|}∏_{m∈I} 1/m. They give a one-sentence proof. **lit-pre [read]**
* **Multisets:** false, with small examples such as {4,3,3,3,3,2,2} on ℤ₁₂ (Brief 100). **computed exact**
* **Sets (our result):** take V = D(80) ∪ D(n₂), where D(n) = {d ∣ n : d > 1} and
  n₂ = 3⁵·7²·11·13·17·19·23·29·31·37·41·43 (18,440 distinct moduli).
  - D(80) covers ℤ with 0(2) 1(4) 3(5) 3(8) 1(10) 7(16) 15(20) 7(40) 79(80).
  - Z_{D(80)}(1) = −11/80 and Z_{D(n₂)}(1) = −5084520936787/2480911597008999.
  - The two pieces are coprime to each other, so Z_V = their product ≈ +2.82·10⁻⁴ > 0.
  - The lemma then claims covered ≤ 0.99972, but V covers everything.
  - **paper + computed exact.** Re-checked today by brute force and by the SZ closed form; both agree.
* **Consequence:** McNew–Setty's classification of odd n (the c′(n) < 2 filter, used for every odd n with no MIP)
  rests on an unproved lemma. Our Theorem A (Shearer's lemma on the coprimality graph) proves the needed inequality
  whenever Z_{D(n)}(λ) > 0 on [0,1]. That holds for every odd non-deficient n < 11,486,475, so their odd conclusion
  (Q > 10⁶) is true by a different argument. **paper + computed**
* **Open:** the divisor-set form, which is all their Theorem 4.11 uses. We found no violation for any n ≤ 10⁶.
  **computed-bounded**
* **Novelty:** we found no statement or refutation of this lemma in print. **heuristic** Lean formalisation is Brief
  108 (running).

### 4.2 New: certified bounds in Lean (Briefs 98, 99, 102, 104)

The mathematics is classical. The certification is ours: it is 10× Mian–Siddique's certified bound and far below the
refereed frontier. Every name below was checked with `git grep` on `main` today (file `erdos7/Erdos7/…`).

* **Basic.lean.** `CongSys`, `Covers`, `Admissible`, `OddModuli`, `lcmModuli`, `OddCoveringExists`;
  `covers_of_covers_range` (covering ℤ ⇔ covering [0, lcm)); the sanity check `classical_covers`.
* **Density.lean.** Lemmas `lcm_le_sum_div`, `one_le_sum_inv` and `two_mul_lcm_le_sigma` (2L ≤ σ(L));
  `odd_covering_lcm_ge_945`.
  - Literature as Props, with no axioms added: `HoughNielsenStatement`, `BBMSTSquarefreeStatement`,
    `BBMSTLcmStatement`, `DaiLiLiYi45Statement`, `DaiLiLiYiMinModulusStatement`, `MianSiddiqueStatement`.
  - Conditional corollaries: `three_dvd_lcm_of_houghNielsen`, `exists_not_squarefree_of_BBMST`.
* **Fibre.lean.** Theorems:
  - `fibre_lemma` and `fibre_lemma_sigma` (p ∥ N, M = N/p ⇒ p·|U| ≤ σ(M));
  - kernel certificates `minU_945_ge_175` and `minU_1575_ge_294`;
  - `not_lcm_10395_12285_17325`, `no_covering_dvd_945_mul`, `no_covering_dvd_1575_mul` and `not_lcm_20475_26775`.
* **Shearer.lean.** CRT independence: `card_filter_and_crt`, `card_inAll_prod`, `card_inter_classes`. Shearer's
  induction: `Z_insert`, `Z_pos_of_path`, `shearer_step`, `shearer_ratio`, `card_avoid_ge_of_path`. Application:
  `CongSys.not_covers_of_Z_path` and `CongSys.not_covers_of_divisors`, i.e. **Theorem A in Lean**
  (Z_{D(n)} > 0 on [0,1] ⇒ no distinct covering with lcm n).
* **ZCert.lean, ZRange1–4.lean, ZBound.lean.**
  - Z evaluated by the coprime recurrence: `zpF_spec`.
  - Positivity by Bernstein-type coefficients: `evalL_pos_of_hom`.
  - √-pairing σ bound: `sigma_le_psig`.
  - Checks: `not_covers_lcm_10395_shearer` (a cross-check of the fibre result), `not_covers_of_okN`, the 20 blocks
    `chkOddR_945` … `chkOddR_95945`, then `okN_of_odd_lt` and the headline
    **`odd_covering_lcm_gt_100000`** (every odd covering has Q > 100,000).
  - Built with `decide +kernel` (no `native_decide`): about 12 minutes for `lake build`.

### 4.3 Computations (exact; guides, not proofs)

* minU(945) = 191 and minU(1575) = 314 exactly (Brief 97; three methods agree). Shearer gives lower bounds 179 and 296
  (Brief 101), and Lean certifies ≥ 175 and ≥ 294. **computed / Lean**
* Shearer region scan (Brief 101): no failure for odd non-deficient n < 11,486,475 (20,661 n to 10⁷; 205,366 to 10⁸,
  11 failures). The first failure is n = 11,486,475 = 3³5²7·11·13·17, where Z = −1999/675675. **computed**
* BFF scan (Briefs 103, 105, two independent codes):
  - All 446,955 odd non-deficient n < 218,243,025 are excluded: BFF I excludes 446,751 and BFF II excludes 204.
  - BFF I alone first fails at 6,891,885.
  - g(11,486,475) = 2713/1430 and g(218,243,025) ≈ 2.0578 (re-checked today).
  - A best-weight forest in place of BFF's Figure 1 moves nothing.
  - Up to 10¹², 4906 31-smooth survivors remain (heuristic).
  - **computed**
* **Paper, ours:** BFF II's "Assumption" (the worst-case step, gap G1) is unjustified in print. Brief 105 proves it
  when 3 ∉ {p₂,…,p₅}, which includes the p₁ = 3 labelling used in every scan. This completes a published proof. It is
  not a new theorem, but anyone citing 218,243,025 should cite it.

### 4.4 What is *not* new (corrections we made to ourselves)

* Brief 101's method and closed form are Simpson–Zeilberger 1991 (Thm 3, any exponents) and Hough–Nielsen Thm 2.
* Its {3,5,7,11}-smooth result is Churchhouse 1968 / BFF 1986, and is weaker than BFF 1987's ω(Q) ≥ 6.
* Its lcm bound 11,486,475 is superseded by BFF's 218,243,025.

All of this is recorded in literature.md §6 (Brief 103).

### 4.5 Small errata spotted while writing this note

* `DaiLiLiYi45Statement`'s docstring dates the preprint 12 Nov 2026; arXiv v1 is 11 Nov (literature.md §5.6).
* `BBMSTLcmStatement`'s docstring says the exact wording was not re-read. It still has not been. **heuristic**

## 5. What remains open, and realistic next steps

**Open, and not within this project's reach:**

* The problem itself, in either direction.
* Any lcm bound past 218,243,025 by a known method. BFF's frontier is a property of the method (§4.3).
  Theorem A stops at 11,486,475.
* Proving Hough–Nielsen, BBMST or Dai et al. in Lean (long analytic arguments; the latter is computer-assisted with
  private code).
* Searching for an odd covering. Any example has Q ≥ 218,243,025, ω(Q) ≥ 6, 3 ∣ Q (45 ∣ Q per the preprint) and many
  moduli. **heuristic: not worth it**

**Open and worth a brief:**

* The divisor-set form of Lemma 4.10 (Z_{D(n)}(1) > 0 ⇒ uncovered ≥ Z_{D(n)}). A proof or a counterexample would settle
  whether McNew–Setty's Theorem 4.11 is sound as stated. **paper target**

**Realistic next steps (heuristic estimates from Brief 105 §10):**

1. **Brief 106:** BFF I in Lean with factorisation-tree certificates, giving a certified Q ≥ 6,891,885. This is about
   400–700 lines plus per-n rational checks, and needs a faster deficiency certificate (σ by multiplicativity from a
   supplied factorisation), because Brief 104's √-pairing loop does not scale.
2. **Briefs 107 + assembly:** BFF II core lemmas, then per-n certificates, giving a certified **Q ≥ 218,243,025**.
   That is about 500–900 more lines and about 150k small rational checks in chunks. This would match the refereed
   frontier in Lean and include our G1 fill.
3. **Brief 108:** the SZ closed form and the Lemma 4.10 refutation in Lean, which would machine-check the one
   genuinely new result.
4. **Optional:** state Dai et al.'s theorems against formal-conjectures' `erdos_7` via a bridge; tidy the two
   docstring errata.
5. **Adeel's decision, not a step to take:** whether the Lemma 4.10 counterexample and the G1 fill are worth writing
   to McNew–Setty / BFF readers. Nothing has been sent, posted or published.
