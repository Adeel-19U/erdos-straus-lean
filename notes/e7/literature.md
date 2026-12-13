# Erdős Problem 7 (odd coverings): literature and plan (Brief 96)

Branch `delegate/e7-lit`, 13 Dec 2026. **The problem is open; nothing here proves anything about it.**
Labels: **lit** (from a paper or page), with **[read]** = I read the statement in the paper/abstract/repo today,
**[memory]** = from memory or second-hand, not checked today; **Lean**, **paper**, **computed**,
**computed-bounded**, **heuristic** as in RULES.md. No Lean was written in this brief.

Notation: an *odd covering* is a finite covering system of ℤ with distinct odd moduli > 1; Q = lcm of the moduli.
Any odd covering has odd Q, and Q is a *covering number* (McNew–Setty: n is a covering number if some
distinct-moduli covering has all moduli dividing n).

## 1. What is known

### 1.1 Status

* erdosproblems.com/7 **[read]**: open, tagged "verifiable" (a finite example would settle it); $25 prize (Erdős,
  for a proof none exists); Selfridge offered $300, later $2000, for an explicit example. The page cites
  [HoNi19], [BBMST22], [FFK00], Schinzel [Sc67] (an odd covering exists if a covering exists with no modulus
  dividing another; that latter kind is ruled out, see problem 586 = Schinzel's conjecture, proved by BBMST,
  Invent. Math. Thm 1.2). No partial solutions claimed in the comments; no computational results mentioned.
* formal-conjectures (google-deepmind) `FormalConjectures/ErdosProblems/7.lean` **[read]**: `erdos_7 : ∃ C :
  StrictCoveringSystem ℤ, ∀ i, ¬ C.moduli i ≤ Ideal.span {2} ∧ C.moduli i ≠ ⊤`, tagged `research open`, `sorry`.

### 1.2 Structural theorems (general odd case)

| result | statement | ref | label |
|---|---|---|---|
| Hough 2015 | min modulus of a distinct covering is ≤ 10¹⁶ | Ann. of Math. 181 (2015) 361–382 | lit [memory; cited in all papers below] |
| Hough–Nielsen 2019, Thm 1 | **every distinct covering has a modulus divisible by 2 or 3**; so an odd covering has 3 ∣ Q | Duke Math. J. 168(17) (2019) 3261–3295; arXiv:1703.02133 | lit [read: abstract + Thm 1] |
| Hopper 2017 | weaker precursor: some modulus divisible by a prime ≤ 19 | arXiv:1705.04372 | lit [read: abstract] |
| BBMST 2022, Thm 1.4 | for a distinct covering: 2 ∣ Q, or 9 ∣ Q, or 15 ∣ Q. In the 9 case some single modulus is divisible by 9; in the 15 case there are moduli d₁, d₂ (possibly equal) with 3 ∣ d₁, 5 ∣ d₂ (not one modulus divisible by 15). Gives a short proof of Hough–Nielsen | "On the Erdős covering problem: the density of the uncovered set", Invent. Math. 228 (2022) 377–414; arXiv:1811.03547 | lit [read: theorem as summarised from the PDF] |
| BBMST 2022, Thm 8.1 | min modulus of a distinct covering < 616000 | same | lit [read] |
| BBMST 2022, Thm 1.2 | Schinzel: in any covering some modulus divides another (problem 586) | same | lit [read] |
| **Dai–Li–Li–Yi 2026, Thm 1.1** | **odd covering ⇒ 45 ∣ Q** | "On the moduli of distinct covering systems", arXiv:2611.15110 (12 Nov 2026, preprint) | lit [read: abstract + theorem list] |
| Dai–Li–Li–Yi, Thm 1.2 | **odd covering ⇒ some modulus ≤ 9** (Prop 5.1: no distinct odd moduli all ≥ 15 cover; Prop 5.2: least odd modulus is not 11 or 13) | same | lit [read] |
| Dai–Li–Li–Yi, Thm 1.3 | general min modulus < 14000; square-free distinct coverings have min modulus ≤ 7 (Remark 1.4: computer refinement "indicates" 6) | same | lit [read]; computer-assisted inequalities (C++/Python, GMP), not a search |

Caveat: 2611.15110 is a one-month-old preprint, computer-assisted, not refereed. Treat as **lit (preprint)**.

### 1.3 The square-free odd case (closed)

* Berger–Felzenbaum–Fraenkel, Acta Arith. 45 (1986) 375–379 and 48 (1987) 73–79: necessary condition
  ∏(pₜ−1)/(pₜ−2) − Σ 1/(pₜ−2) > 2 over the primes of Q; square-free ⇒ ≥ 11 primes. lit [read: via Guo–Sun intro]
* Simpson–Zeilberger 1991 ("Necessary conditions for distinct covering systems with square-free moduli",
  Discrete Math., from memory): square-free ⇒ ≥ 18 primes. lit [memory; cited by Guo–Sun]
* Guo–Sun, Adv. Appl. Math. 35 (2005) 182–187, arXiv:math/0412217, Thm 1: square-free Q ⇒ ≥ 22 primes.
  lit [read: abstract]
* **BBMST, "The Erdős–Selfridge problem with square-free moduli", Algebra & Number Theory 15(3) (2021) 609–626,
  arXiv:1901.11465, Thm 1.1: a distinct covering with square-free moduli has an even modulus.** So there is no
  odd covering with square-free moduli. (erdosproblems.com dates it BBMST22.) lit [read: abstract]
  Also follows from Dai et al. Thm 1.1 (9 ∣ Q is impossible for square-free Q). lit [read]
* Cummings–Filaseta–Trifonov, Acta Math. Hungar. 175 (2025) 1–25: square-free distinct coverings have min
  modulus ≤ 118 (now ≤ 7 by Dai et al.). lit [read: bibliography entry]

### 1.4 Variants (one modulus may repeat)

* Harrington–Sun–Wong, Discrete Math. 345 (2022) 112936, arXiv:2104.00602: odd coverings exist if one odd prime
  modulus may repeat (e.g. 7 four times; p ≥ 23 used p − 5 times); square-free variant too. lit [read: abstract +
  Dai et al. summary]
* Bispels et al.(?) "A further investigation on covering systems with odd moduli", arXiv:2507.16135: t₉ ≤ 3,
  t₁₅ ≤ 4, t₂₁ ≤ 5, t₂₅ ≤ 8 (Thms 2.5–2.8), where t_k = least multiplicity of k allowing an otherwise odd
  distinct covering; t₃ ≤ 2. lit [read: table; author list not fully checked]
* Klein–Koukoulopoulos–Lemieux, on the j-th smallest modulus of a distinct covering. lit [memory; title only]

### 1.5 Computational results and formal work

* **Mian–Siddique 2026, arXiv:2607.25628, repo github.com/ibrahimmian36/centurion (Apache-2.0, Lean 4.30.0,
  Mathlib, 63 theorems, standard axioms, no `native_decide`)** [read: abstract, README, source headers]:
  `odd_covering_lcm_gt_10000` — any odd covering has Q > 10000. Method: density lemma (Σ 1/mᵢ ≥ 1 ⇒ 2N ≤ σ(N),
  so Q is non-deficient); `decide` that no odd N < 945 is non-deficient (~80 s kernel); kernel enumeration of the
  23 odd non-deficient N ≤ 10⁴ (~100 s); a CRT **capacity certificate** for each (T = pairwise-coprime divisors,
  Σ_{d∣N, d>1, d∉T} N/d < (N/∏T)·∏(d−1)); transport to formal-conjectures' `StrictCoveringSystem`. They state
  the method stalls at 10395, 12285, 17325. **This is exactly the "decidable check for small N" / density
  condition the brief asks about; it is done, in Lean, for Q ≤ 10⁴.**
* McNew–Setty, "On the densities of covering numbers and abundant numbers", arXiv:2507.23041 (v2 Feb 2026):
  all primitive covering numbers below 10⁶ classified except 773500 (status unknown); pipeline = divisibility by a
  smaller covering number, an analytic filter h(n), a Sun-type bound c′(n), and Gurobi integer programs (hours for
  one n; the first n needing it is 7700). lit [read: second-hand summary of the PDF]. They state no odd covering
  number was found and treat the problem as open. **If** their Table 2 (all entries even, per the summary I read;
  I did not read the table myself) is complete below 773500, it implies (solver-based, uncertified): **any odd
  covering has Q ≥ 773500**. Label: lit, inferred by me, unverified. Worth confirming from the table directly.
* Krukenberg 1971 (thesis), Nielsen 2009 (min modulus 40), Owens 2014 (42): constructions for the minimum modulus
  problem, not odd coverings. lit [read: table in Dai et al.]
* I found no published search that looks for odd coverings directly (as opposed to excluding lcm values).

## 2. What is within reach in `erdos7/` (Lean)

Ranked by value / effort. "Value" is measured against what already exists in Lean (centurion: Q > 10⁴).

1. **Density lemma and non-deficiency in our vocabulary** (`CongSys`): `Covers ∧ Admissible ⇒ Σ 1/mᵢ ≥ 1`
   (stated over the lcm: Σ L/mᵢ ≥ L) and hence `2·L ≤ σ(L)`; corollary `Q ≥ 945` for odd coverings.
   Value: foundation for everything else. Effort: low (centurion's Density.lean is ~200 lines; prove our own or
   port with Apache-2.0 attribution after a 4.30 → 4.36 bump). Without step 2 it only reproduces known Lean.
2. **Beyond 10⁴: exclude 10395, 12285, 17325 (and onwards).** The capacity certificate fails there (computed,
   below). The natural tool is the **fibre lemma**: if p ∥ N, N = pM, the moduli pe (e ∣ M) each live in one of the
   p fibres x ≡ j (mod p); with U ⊂ ℤ_M the set left uncovered by the moduli e ∣ M, e > 1, every fibre needs its
   own sub-family covering U, so p·|U| ≤ Σ_{e∣M} M/e = σ(M). For 10395 = 11·945 this needs min |U| ≥ 175 over
   class choices for the 15 divisors > 1 of 945 (paper-level argument, mine; heuristic until written up).
   Value: first formal result past the existing Lean frontier (lcm > 20474 if all three fall; next capacity
   survivor is 20475). Effort: medium (fibre lemma in Lean) + a certificate for the min-|U| bound, which is the hard
   part (a computation over ℤ₉₄₅; certificate format to be designed, likely recursive fibres again).
3. **Literature theorems as `Prop`s** (statements only, with references, no proofs): Hough–Nielsen (modulus
   divisible by 2 or 3), BBMST square-free theorem, BBMST Thm 1.4, Dai et al. 45 ∣ Q and min modulus ≤ 9, and the
   bridge `OddCoveringExists ↔` formal-conjectures' `erdos_7`. Value: vocabulary and honest bookkeeping; lets
   later briefs state "conditional on X". Effort: low.
4. **"No odd covering with all moduli 3^a5^b7^c"** (prime factors in {3,5,7}). Not trivial: σ(N)/N → 2.1875 > 2
   so the density lemma does not kill it; the best capacity test (computed, T = {3,5,7}) excludes 945 and
   3⁴·5²·7 = 14175 but fails for larger exponents (3⁶·5⁴·7³: residual 0.509·N vs capacity 0.457·N). A Lean proof for *all* exponents would be a
   genuine (possibly new) theorem; for bounded exponents it is a finite certificate. Value: medium; effort: high.
5. **Proving Hough–Nielsen / BBMST / Dai et al. in Lean**: out of reach (long analytic arguments, the latter
   computer-assisted). Not recommended.

## 3. Computations worth running (2 cores / 8 GB)

Scripts in `notes/e7/literature-data/` (Python 3.13; `ortools` for the CP-SAT ones). All are guides, not proofs.

* `cap.py X` — odd non-deficient N ≤ X and the survivors of the capacity test (best T = one prime power per
  prime). **computed:** ≤ 10⁴: 23 candidates, 0 survivors (matches centurion); ≤ 10⁶: 1996 candidates, 298
  survivors (first 10395, 12285, 17325, 20475, 24255, …; 291 of them divisible by 45); ≤ 10⁷: 20661
  candidates, 3039 survivors. Cost: 0.6 s for 10⁶, 7 s for 10⁷.
* `exact.py N T` — direct CP-SAT feasibility of a covering by the divisors > 1 of N. **computed-bounded:**
  12 feasible (sanity), 945 infeasible in 0.2 s; **10395: no answer in 300 s.** A direct solve does not scale;
  McNew–Setty report hours per n with Gurobi.
* `minunc.py M T` — minimum uncovered set in ℤ_M using one class per divisor > 1 of M (feeds the fibre lemma).
  **computed-bounded:** M = 105: optimum 35 (proved by CP-SAT); M = 315: best found 74; **M = 945: best found 191,
  lower bound not closed in 120 s.** If the true minimum for 945 is ≥ 175 then 10395 is excluded by the fibre
  lemma (heuristic: 191 > 175 suggests it holds, nothing proved). For 12285 = 13·945 the threshold is 148.

Worth running next:

1. **Exact min-|U| for M = 945 and M = 1575 by a custom C branch-and-bound that itself recurses on fibres**
   (7 ∥ 945, 7 ∥ 1575): settles 10395, 12285 (via 945) and 17325 = 11·1575 if the bounds hold. Estimate: minutes
   to an hour each on 2 cores (heuristic; the search space is 15–17 moduli over ℤ₉₄₅ / ℤ₁₅₇₅ with strong
   pruning). Highest value: it decides whether item 2 above is feasible.
2. Read McNew–Setty Table 2 and their filter h(n), c′(n); if odd n < 773500 are indeed all excluded, the
   realistic certified target is "Q > 10⁵" or so, and the literature bound (uncertified) stays far ahead.
3. A constructive search for odd coverings: **not worth it** — any example has Q ≥ 10⁴ (Lean, centurion),
   45 ∣ Q and a modulus ≤ 9 (lit, preprint), very likely Q ≥ 773500 (lit, inferred), and dozens of moduli.

## 4. Plan: next briefs

| brief | branch | deliverable | label |
|---|---|---|---|
| 97 (E7) | `delegate/e7-fibre` | C program for exact min-|U| on ℤ₉₄₅, ℤ₁₅₇₅ (recursive fibres); verdict on 10395, 12285, 17325; written-up fibre lemma with proof; ≤ 20-min runs | computed + paper |
| 98 (E7) | `delegate/e7-density` | `erdos7/Erdos7/Density.lean`: Σ L/mᵢ ≥ L, 2L ≤ σ(L), odd coverings have Q ≥ 945 (own proof or attributed port of centurion); literature statements as Props (§2 item 3) incl. bridge to formal-conjectures `erdos_7` | Lean |
| 99 (E7) | `delegate/e7-beyond` | if 97 succeeds: fibre lemma in Lean + a checkable certificate format for min-|U|; target `odd_covering_lcm_gt_20474` (or a first single exclusion, 10395) | Lean |
| 100 (E7) | `delegate/e7-lit2` (paper) | read McNew–Setty Table 2 and §4 filters, Dai et al. §5 (Props 5.1–5.2), Hough–Nielsen §2; decide whether {3,5,7}-smooth odd coverings are excluded in the literature; update this note | lit |

Order: 97 first (it decides whether 99 is worth doing); 98 can run in parallel; 100 whenever.
