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
| **Dai–Li–Li–Yi 2026, Thm 1.1** | **odd covering ⇒ 45 ∣ Q** | "On the moduli of distinct covering systems", arXiv:2611.15110v1 (11 Nov 2026, preprint) | lit [read: abstract + theorem list; §4–5 margins read in Brief 100, see §5.2] |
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
* Bispels, Cohen, Harrington, Lowrance, Pontes, Schaumann, Wong, "A further investigation on covering systems
  with odd moduli", arXiv:2507.16135v1 (22 Jul 2025): t₉ ≤ 3, t₁₅ ≤ 4, t₂₁ ≤ 5, t₂₅ ≤ 8 (Thms 2.5–2.8), t₄₉ ≤ 22,
  t_p ≤ p − 5 for primes p ≥ 17, where t_k = least multiplicity of k allowing an otherwise odd distinct covering;
  earlier t₃ ≤ 2, t₅ ≤ 3, t₇ ≤ 4. Constructions (upper bounds) only; nothing on the lcm of an odd covering.
  lit [read: abstract, Tables 1–2, Brief 100]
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
  all primitive covering numbers below 10⁶ classified except 773500 (even; status unknown). **Superseded by §5.1
  (Brief 100, read in full):** Table 2's 95 entries are all even, so odd covering ⇒ Q > 10⁶; for odd n this rests
  on their elementary filter c′(n) < 2 (no MIP), i.e. on their Lemma 4.10, which is **false as stated for
  multisets** (counterexample in §5.1) and unproved but untested-false for distinct moduli.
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

## 5. Second literature pass (Brief 100, 13 Dec 2026, branch `delegate/e7-lit2`)

All six PDFs were downloaded from arXiv and read today (**[read]** below means the full text of the cited section,
not just the abstract). Scripts are in `notes/e7/literature-data/lit2/`. Nothing here proves anything about
Erdős #7.

### 5.1 McNew–Setty, arXiv:2507.23041 (v2) [read: §1–4, §7, App. B, Tables 1–2]

* **Definitions.** r(n) = max number of residues mod n coverable with distinct moduli > 1 dividing n; c(n) =
  1 + r(n)/n; n is a covering number iff c(n) = 2. h(n) = σ(n)/n ≥ c(n) (Lemma 4.1).
* **The classification method (§7).** For n in increasing order: (1) n is divisible by a known smaller primitive
  covering number ⇒ skip; (2) h(n) ≤ 2 ⇒ not covering; (3) c′(n) < 2 ⇒ not covering, where c′ comes from
  Theorem 4.11 (Def. 5.1); (4) Cor. 4.8 (Sun-type construction) ⇒ covering; (5) otherwise a 0/1 program solved by
  Gurobi (App. B). They state the first n needing step (5) is 7700, all n < 773500 = 2²·5³·7·13·17 are resolved,
  and every n < 10⁶ other than 773500 is resolved; Table 2 lists the 94 primitive covering numbers < 10⁶ plus the
  candidate 773500, each with how it was determined (Thm 1.1, Thm 2.5, Cor. 4.8, Jones–White, or "MIP Solver").
* **Table 2 is all even** [read: all 95 entries checked]. An odd covering number has an odd primitive covering
  divisor, so the paper's classification implies **every odd covering has Q > 10⁶** (not ≥ 773500: 773500 is
  even and cannot divide an odd Q). The paper does not state this corollary.
* **For odd n the MIP is never used** (computed, `lit2/cprime.py`, exact integer arithmetic): Def. 4.7 sets ℓ(n) = 1
  for odd n, so c′(n) = 1 + Σ_{d∣n, d>1} B(1, ω(d))/d with B(1, k) = 1, 0, −1, −1, 2, 9, 9, −50, … (k = 1, 2, …;
  minus the complementary Bell numbers). Of the 1,996 odd non-deficient n < 10⁶, **all 1,996 have c′(n) < 2**; so
  odd n < 10⁶ are excluded by steps (2)–(3) alone. Extending the same filter (`lit2/cmax.py`, 12 s): **all 20,661
  odd non-deficient n < 10⁷ have c′(n) < 2** (largest c′ = 1.98383 at n = 4,729,725). The first stragglers 10395,
  12285, 17325 have c′ = 1.8826, 1.8716, 1.8830.
* **What step (3) rests on.** Theorem 4.11 with ℓ = 1 is exactly Lemma 4.10 applied to the set of all divisors > 1
  of n: *for any set or multiset M of moduli, the proportion covered by any choice of one class per modulus is at
  most Σ_{∅≠S⊆M pairwise coprime} (−1)^{|S|+1}/lcm S.* Its proof in the paper is one sentence ("follows likewise
  from the Chinese remainder theorem by a similar inclusion-exclusion argument").
  - **Lemma 4.10 is false for multisets** (computed, exact, `lit2/l410c.c`): the moduli {4, 3, 3, 3, 3, 2, 2} can
    cover all of ℤ₁₂ (two classes mod 2 already do), but the bound is 11/12. Also {4,3,3,3,3,2,2,2} (bound 9/12),
    {4,4,3,3,3,3,2,2} on ℤ₂₄ (20/24), {15,5,3,3,3,2,2,2} on ℤ₃₀ (29/30). All five violations found in 38k random
    multisets use repeated moduli whose classes must overlap.
  - **Distinct moduli: no counterexample found** (computed-bounded/heuristic): 25,761 random sets of 2–10 distinct
    divisors of N ∈ {12, …, 240} with exact maximum coverage (`lit2/l410d.c`, 0 violations, about 58% tight); and
    exact r(N) for the full divisor set (`lit2/rmax.c`) equals the bound for N = 45, 63, 75, 99, 105, 135, 147, 175,
    189, 225, 245 and exceeds it for N = 441 (283 vs 173 uncovered; no violation). Exact min uncovered: 45→16,
    63→26, 75→32, 99→46, 105→35, 135→43, 147→74, 175→108, 189→71, 225→71, 245→156.
  - The form used for even n (Thm 4.11 with τ(ℓ) > 1: every divisor of b repeated τ(ℓ) times) held in every exact
    test (`lit2/rk.c`: b ∈ {3, 5, 9, 15, 21, 25, 27, 33, 35, 39, 45, 55, 63}, k ∈ {2, 3}); the counterexamples need
    unequal multiplicities. I did not check whether this affects any even entry of their Table 2.
* **Certified?** No. Gurobi infeasibility is not certified and the code is not part of the paper (the
  acknowledgements thank referees for reading "the associated code"). For odd n no solver is involved, but the
  argument depends on Lemma 4.10 for sets, whose written proof does not work as stated. **Label: lit, conditional on
  an unproved lemma.**
* **Consequences if Lemma 4.10 holds for distinct moduli** (paper, conditional; mine):
  1. every odd covering has Q > 10⁷, by a per-n decidable inequality (c′(n) < 2; one rational sum over the
     divisors), a natural Lean certificate, much lighter than the fibre search;
  2. **no odd covering with all moduli {3,5,7}-smooth, for all exponents**: for n = 3^a5^b7^c,
     n(c′(n) − 1) / n = s₃ + s₅ + s₇ − s₃s₅s₇ with s_p = Σ_{e≤a_p} p^{−e}; this is increasing in each s_p and tends to
     1/2 + 1/4 + 1/6 − 1/48 = 43/48 < 1;
  3. min uncovered on ℤ₉₄₅ ≥ 179 (bound; best found 191), above the fibre-lemma threshold 175 for 10395 (Brief 97),
     and on ℤ₁₅₇₅ ≥ 296.
  So **Lemma 4.10 for distinct moduli is the single most valuable target** found in this pass: prove it (paper),
  then formalise it (Lean).

### 5.2 Dai–Li–Li–Yi, arXiv:2611.15110v1 (11 Nov 2026) [read: §1, §4 ends, §5, App. A.1, data statement]

* **Thm 1.1 (45 ∣ Q):** 9 ∣ Q and 5 ∣ Q are proved separately. 9 ∣ Q: assuming 9 ∤ Q, restrict to the two other
  classes mod 3, apply the convex comparison to each branch and average; final total Σ L_p ≤ 0.99944281… < 1
  (**margin 5.6·10⁻⁴**). 5 ∣ Q: condition on the complement of the 3-power classes (each class mod 3e then has
  probability ≤ 2/(3e)); final total 0.83649… < 1.
* **Thm 1.2 (some modulus ≤ 9)** = Prop 5.1 + Prop 5.2.
  - **Prop 5.1:** no finite family of residue classes with distinct odd moduli ≥ 15 covers ℤ. Finite recursion over
    (τ(R), σ) with σ ∈ 48 exponent states for {3, 5, 7, 11, 13} (initial primes in the order 3, 5, 13, 7, 11), H =
    36000, W = 10¹⁸; then primes to 10⁵ by Lemma 2.8, 10⁵ < p ≤ 10⁷ by a third-moment bound, p > 10⁷ by Lemma
    2.10. Totals 0.37955 + 0.55549 + 0.00532 + 0.00008 = **0.94045 < 1**.
  - **Prop 5.2:** the least modulus of an odd distinct covering is not 11 or 13 (translate the class mod q to 0 and
    use the uniform measure on its complement in the q-coordinate). Totals **0.99377 (q = 11)** and **0.96160
    (q = 13)**, both < 1. With Prop 5.1 the least modulus is ≤ 9 (odd: 3, 5, 7 or 9).
* **How certified:** computer-assisted bounds, not a search. C++17 and Python with 128-bit / GMP / Boost integers at
  scale W, directed rounding throughout, final inequalities checked by exact integer multiplication. Independent
  Python re-implementations exist only for Thm 1.1 and Thm 1.3(ii); **Thm 1.2 (the three cases m ≥ 15, 11, 13) was
  run only by C++ programs**. Code and data "available from the authors upon request" (not public). An AI-use
  disclosure says generative AI helped develop parts of the proof; the authors take responsibility. Unrefereed
  preprint, v1. **Label: lit (preprint), computer-assisted, not independently reproducible today.**
* Thm 1.3: general min modulus < 14000 (margin > 0.003; Remark 1.4: ≤ 13278 by a further computation);
  square-free min modulus ≤ 7 (Remark: "indicates" ≤ 6).

### 5.3 Mian–Siddique, arXiv:2607.25628 (Jul 2026) [read: §1–4.5]

* **Exact statement** (`odd_covering_lcm_gt_10000`): for `{ι} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)` with
  `∀ i, 1 < n i`, `∀ i, Odd (n i)`, `Function.Injective n` and `∀ x : ℤ, ∃ i, (n i : ℤ) ∣ (x - a i)`, conclude
  `10000 < Finset.univ.lcm n`; transported to formal-conjectures' `erdos_7` (structures mirrored field-for-field
  against upstream commit 81e700d16ada), with a bidirectional ℤ ↔ ℤ/Nℤ periodicity bridge.
* **How certified:** Lean 4.30.0 + Mathlib, kernel-checked; 63 theorems in a manifest plus a whole-library audit,
  each depending only on propext, Classical.choice, Quot.sound; no sorry, no native_decide (CI axiom gate).
  Steps: density lemma (2N ≤ σ(N)); `abundancy_floor_945` by `decide +kernel` (~80 s); capacity certificates
  (Thm 4.4 `capacity_exclusion`: for a pairwise-coprime family T of divisors > 1 of N,
  Σ_{d∣N, d>1, d∉T} N/d < (N/∏T)·∏(d − 1) ⇒ no covering by distinct divisors > 1 of N; with a monotone-relaxation
  lemma), one per odd abundant N < 10⁴ (family {3,5,7} or a four-prime family); a fuel-recursion enumeration that
  these 23 are all odd non-deficient N ≤ 10⁴. Soundness control: the certificate fails at N = 12; limit control:
  it fails at 10395. They call the contribution "epistemic, not mathematical" and cite McNew–Setty's "far larger
  uncertified classifications". **Label: Lean (external), certified.**
* Note: their capacity test is a special case of Lemma 4.10 (one coprime family only), which is why it stalls
  where c′ does not.

### 5.4 The two Bispels-labelled arXiv numbers [read]

* arXiv:2507.16135 is Bispels et al. (see §1.4): constructions with one repeated odd modulus; no lower bounds on Q.
* **arXiv:2611.01282 is not by Bispels et al.**: it is J. Zhang, "Small-LCM distinct covering systems via segmented
  local search" (31 Oct 2026). Coverings with min modulus 8, 9, 10, 11 and lcm 20160, 75600, 302400, 3326400
  (all even), with residue lists and a Python verifier; exclusions below 20160 for min modulus 8 leave 10080, 15120
  open. **Nothing about odd moduli.** (The brief's attribution came from the Brief 96 plan; corrected here.)

### 5.5 Hough–Nielsen §2 and {3,5,7}-smooth odd coverings [read: §1–2 of arXiv:1703.02133v2]

* Thm 1: every distinct covering has a modulus divisible by 2 or 3. §2 sets up R = ℤ \ ∪(a_m mod m), a
  Shearer-type theorem (Thm 2) and a Lovász-local-lemma form (Thm 4): if weights x_p ≥ 0 satisfy
  x_p ≥ Σ_{n: p∣n} |a_n|·∏_{p′∣n}(1 + x_{p′})/n for all p, then dens R ≥ exp(−Σ_n |a_n|∏_{p∣n}(1 + x_p)/n) > 0.
* Applied directly to all {3,5,7}-smooth moduli (|a_n| = 1), the fixed-point iteration diverges (computed,
  `lit2/hn4.py`; it diverges already for {3,5}), so Thm 4 alone does not exclude {3,5,7}-smooth coverings; HN use it
  only after conditioning on small primes.
* **No paper I read excludes {3,5,7}-smooth odd coverings for all exponents.** Known: square-free is excluded
  (BBMST 2021), 45 ∣ Q (Dai et al., preprint) does not bite, capacity certificates handle 945 and 14175 only.
  Lemma 4.10 for distinct moduli would exclude all of them (§5.1, item 2).

### 5.6 Corrections to §1–4 and updated plan

* The McNew–Setty bound is Q > 10⁶ (not ≥ 773500), and it is conditional on Lemma 4.10, not on Gurobi.
* Dai et al. v1 is dated 11 Nov 2026 (not 12 Nov).
* **New top priority:** a paper proof of Lemma 4.10 for distinct moduli (or a counterexample), then a Lean
  formalisation with per-n decidable certificates c′(n) < 2. This would subsume Brief 97/99's fibre approach for
  10395 etc. and give Q > 10⁷ and the {3,5,7}-smooth theorem. Keep Brief 97's fibre search as an independent
  check (it should find min-|U|(945) ≥ 179 if the lemma holds).

## 6. Third literature pass (Brief 103, 13 Dec 2026, branch `delegate/e7-lit3`): is Brief 101's bound new?

**[read]** below = I read the full text of the cited part today (arXiv PDFs; the Acta Arithmetica papers as page scans
from matwbn.icm.edu.pl, OCR'd and the key formulas checked against the page images). **[memory]** = not read today.
Scripts and outputs: `notes/e7/literature-data/lit3/` (exact rational arithmetic; guides, not proofs).

### 6.1 Verdict

**Mostly known, and the known results are stronger.** (a) The method (Shearer's lemma on the CRT dependency graph,
grouped by prime support) is Simpson–Zeilberger 1991 for square-free moduli and Hough–Nielsen 2019, Thm 2, for all
moduli; Brief 101's closed form for Z_{D(n)} is SZ Theorem 3 verbatim, already for non-square-free n. (b) "No
{3,5,7,11}-smooth odd covering" is **old**: Churchhouse 1968 (per BFF), Berger–Felzenbaum–Fraenkel 1986 (all
exponents), and **BFF 1987 proves ω(Q) ≥ 6 for every odd covering**, which excludes all {3,5,7,11,13}-smooth ones too.
(c) The numerical lcm bound is not stated in any paper I found, but **BFF's two per-lcm tests (1986–87), evaluated
exactly for every odd non-deficient n, exclude every odd lcm below 218,243,025** (computed, §6.4), 19× Brief 101's
11,486,475. So the only new items from Brief 101 are the McNew–Setty Lemma 4.10 counterexample and the explicit
numerical evaluations; the best route to a large lcm bound is BFF II, not Theorem A.

### 6.2 What each paper says

* **Hough–Nielsen**, Duke 168 (2019), arXiv:1703.02133v2 **[read: §1–2, §5, App. A, App. C]**.
  - Thm 2 (Shearer-type): events A_T (∅ ≠ T ⊆ [n]) with P(A_T) ≤ ∏_{t∈T} π_t, 1 ≥ π_1 ≥ … ≥ π_n, A_T independent of
    σ(A_S : S ∩ T = ∅); ρ(T) = Σ over families of disjoint nonempty S_i ⊆ T of (−1)^k ∏ π_{S_i}; if ρ([1]) ≥ … ≥
    ρ([n]) > 0 then P(∩ A_S^c) ≥ ρ(T) > 0, plus the ratio bound (3). "Essentially due to [Simpson–Zeilberger] in this
    context." Proof in App. C via a clique-Shearer theorem (Thm 16) and affine-linearity of ρ in each π (exploited
    from Scott–Sokal); a θ-generalisation is proved there.
  - Thm 3: primes p_1 < … < p_n, π_i = 1/(p_i − 1); if the chain ρ(p_1) ≥ ρ(p_1p_2) ≥ … > 0 holds, **no distinct
    congruence system with moduli composed only of p_1, …, p_n covers**. §2: this rules out all primes 5…631 and then
    "the Shearer function becomes negative". Recomputed (`hnchain.py`): from 5 the chain holds through 619, fails at
    631 (matches); **from 3 it holds through 11 (ρ = 1/32) and fails at 13**. So Brief 101's {3,5,7,11} result (min
    Z = 1/32, same number) is HN Thm 3 with p_1 = 3, which HN do not state (they start at 5).
  - With π_p = s_p = Σ_{e≤a_p} p^{−e} instead of 1/(p−1), Thm 2 is a per-n test on the lcm (Brief 101's
    `hn_chain.py`). HN do not apply it to odd coverings or state any lcm bound; their Thm 1 (modulus divisible by 2 or
    3) uses it only in the initial stage (primes 5 ≤ p < 222, App. A, with the SZ elementary-symmetric formula).
* **Simpson–Zeilberger**, Acta Arith. 59 (1991) 59–70 **[read: full, scan]**.
  - X(𝒟) = Σ_{pairwise coprime sub(multi)sets} (−1)^{|D|}/∏d — exactly Z_V. Lemmas 1–4: monotonicity
    X(𝒟) ≤ X(𝒟₁) for 𝒟₁ ⊆ 𝒟 under positivity of intermediate X; X multiplicative over coprime lcms (Lemma 3 — the
    mechanism of Brief 101's counterexample); regularity is order-independent (Lemma 4).
  - Thm 2: **square-free** moduli, primes p_1, …, p_{n+1}; if X(𝒟_i) > 0 for the prime-prefix families, the minimum
    uncovered proportion M(𝒟) ≥ X(𝒟). This is Theorem A for square-free moduli with a prefix-chain hypothesis.
  - Thm 3: for 𝒟 = all divisors > 1 of P = ∏ p_j^{a_j} (**any exponents**), X(𝒟) = Σ_j A_j σ_j(x), x_j =
    p_j^{−1} + … + p_j^{−a_j}, A_n = 1, −1, 0, 1, 1, −2, −9, −9, 50, … (signed-partition numbers). = Brief 101's formula.
  - Remarks: "we have not been able to extend Theorem 2 to apply to non-square-free moduli. We believe this is
    possible." All other results hold for non-square-free moduli. Thm 1 / Cor 1: a DCS with primes in {q_1..q_k} ⊆ 𝒫
    can be moved to the k smallest primes of 𝒫 (any exponents).
  - Cor 2: odd square-free ⇒ ≥ 18 primes (X > 0 for 3·5·…·61, X = 0.002596… with 17 odd primes).
* **Simpson**, "Regular coverings of the integers by arithmetic progressions", Acta Arith. 45 (1985) 145–152
  **[read: full, scan]**: proves Znám's conjecture: a regular (minimal) covering has ≥ Σ a_i(p_i − 1) + 1 progressions
  (Cor. 2), via Thm 2 (count of moduli not dividing D). Nothing on odd moduli or lcm bounds.
* **Berger–Felzenbaum–Fraenkel I**, Acta Arith. 45 (1986) 375–379 **[read: full, scan]**. Theorem (product-set
  covers of the parallelepiped ∏[0, p_i^{s_i}), equivalently residue classes mod N = ∏ p_i^{s_i}, N odd): if
  ψ(N) = ∏(1 + x_i) − Σ x_i − 1 < 1, x_i = (p_i^{s_i} − 1)/((p_i − 2)p_i^{s_i} + 1), then **no odd covering with
  distinct moduli and lcm N**. Remark: x_i < 1/(p_i − 2) gives the exponent-free condition ∏(p_i−1)/(p_i−2) −
  Σ 1/(p_i−2) > 2; "if n ≤ 4 then ψ < 1 (worst case 3, 5, 7, 11)". Intro: Selfridge's condition handles {3,5,7},
  theirs {3,5,7,11}, "first proved by Churchhouse [1968], who conjectures the further extension to 3, 5, 7, 11, 13".
* **BFF II**, Acta Arith. 48 (1987) 73–79 **[read: full, scan; proof read, not re-verified]**. Theorem: for an odd
  covering with distinct moduli and lcm N = ∏_{i=1}^n p_i^{s_i}, necessarily g(w̄, z̄) ≥ 2, where
  g = (1+w)∏_{i≥2}(1+z_i) − w − (1+w−z_1)Σ_{i≥2} z_i − z_1z_2z_3z_4z_5(z_2^{−1} + 2z_3^{−1} + 3z_4^{−1} + 3z_5^{−1}),
  w̄ = (p_1^{s_1}−1)/((p_1−2)p_1^{s_1}+1), z̄_1 = (p_1^{s_1−1}−1)/((p_1−2)p_1^{s_1}+1),
  z̄_i = (p_i^{s_i}−1)/((p_i−3)p_i^{s_i}+2) (i ≥ 2). Consequence stated: **n ≥ 6, i.e. ω(Q) ≥ 6**, which proves
  Churchhouse's {3,5,7,11,13} conjecture. Proof: product-set geometry plus a forest inclusion–exclusion lemma.
* **Guo–Sun**, arXiv:math/0412217 **[read: §1]**: summarises BFF (11 primes for square-free via their second
  inequality) and SZ (18); proves 22. **Dai–Li–Li–Yi**, arXiv:2611.15110 **[read: §1, §2.4, App. A.1]**: Lemma 2.11 is
  Shearer's lemma with proof (= Theorem A); used for the min-modulus bound (Thm 1.3(i), 23-smooth block, 512 "Shearer
  support polynomials"), not for odd lcm bounds. **BBMST** Invent. 2022 (arXiv:1811.03547) **[read: grep of full text]**:
  the distortion method explicitly avoids the local lemma; nothing on Shearer. **BBMST square-free** (arXiv:1901.11465)
  cites SZ only historically. **Klein–Koukoulopoulos–Lemieux** (arXiv:2212.01299v2) and **Cummings–Filaseta–Trifonov**
  (arXiv:2211.08548) **[read: full-text search]**: distortion method; no Shearer/Lovász, nothing on odd coverings.
* **Crittenden–Vanden Eynden**, PAMS 24 (1970) 475–481 **[read: title/abstract only]**: n progressions covering
  [1, 2ⁿ] cover ℤ. Not about odd coverings or lcm bounds.
* **Churchhouse 1968** (Computers in Mathematical Research, 20–36) **[not reachable; content per BFF I]**.

### 6.3 McNew–Setty (arXiv:2507.23041)

arXiv lists only v1 (30 Jul 2025) and v2 (10 Feb 2026), no comments field, no journal reference. Lemma 4.10 is
word-for-word the same in v1 and v2 ("any set (or multiset) of moduli", one-line proof) **[read: both versions]**.
Neither version cites SZ, BFF or Shearer. No erratum or later version found (arXiv listing; web search).

### 6.4 The BFF tests as an lcm bound (computed exact, `lit3/bff_scan.py`)

For every odd non-deficient n (deficient n are excluded by 2L ≤ σ(L), Lean), test BFF I (f(x̄) = ψ + 1 ≥ 2) and, for
ω(n) ≥ 5, BFF II (g ≥ 2), primes labelled increasingly (any labeling is allowed by the theorem; `bffperm.py`
checks that increasing is the minimiser on the tested n). Counts of odd non-deficient n match Briefs 100–101.

* ≤ 10⁸: all 205,366 excluded (47 s). ≤ 2.2·10⁸: 450,566 tested, **one survivor, 218,243,025 = 3³5²7·11·13·17·19**
  (g = 2.0578). Brief 101's barrier 11,486,475 has g = 1.897 < 2 (excluded); its worst case 4,729,725 has g = 1.805.
* BFF I alone stops at 6,891,885 (below Brief 101's bound); BFF II is what carries the range.
* Heuristic (`bffsearch.py`, 31-smooth n ≤ 10¹²): 4906 survivors, the smallest three 218,243,025, 241,215,975,
  264,188,925.

**So: every odd covering has lcm ≥ 218,243,025** (lit: BFF II 1987, refereed, proof read but not re-checked here; +
computed exact). I found this number nowhere in print; the papers that cite BFF quote only the prime-count
consequences. It supersedes Brief 101's 11,486,475 and the Theorem A route for the lcm question; Theorem A's value is
now the minU lower bounds and the Lemma 4.10 analysis.

### 6.5 Consequences for the plan

* Brief 102 (Theorem A in Lean) still gives a certified bound past 10⁴ up to 11,486,475 and subsumes the fibre route;
  it is the right first formal target because its proof is short. A Lean proof of BFF II (combinatorial geometry of
  product sets, a forest lemma, explicit rational g) would push the certified bound to 218,243,025; it should be
  preceded by an independent paper check of BFF II's proof (§2 of the paper, two pages).
* Anything stated as new about {3,5,7,11}-smooth or ω(Q) ≤ 5 odd coverings should cite Churchhouse 1968 / BFF 1986–87.
