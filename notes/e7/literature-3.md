# Erdős Problem 7: literature pass 3 (Brief 152) — is ω(lcm) ≥ 7 known, and where does 105,411,381,075 stand?

Branch `delegate/e7-lit-3` (from `research-notes`), 14 Dec 2026. **The problem is open. Nothing in this note proves
anything.** Labels: **[read]** = statement read today in the source (abstract, TeX or Lean file named);
**[abstract]** = only the repository/arXiv abstract read; **[earlier]** = read in Briefs 96/100/103
(`literature.md`), not re-read. Raw search output: `literature-3-data/`.

## 0. Verdict (short)

**Both claims of the Fable report are already superseded by public preprints**, none of them refereed:

* **ω(lcm) ≥ 7 is claimed by at least two preprints from early Sept 2026, and ω ≥ 9 by a third.** M. Schroeder
  (Zenodo, 1 Sep 2026: ω ≥ 7; 6 Sep: ω ≥ 8; 13 Sep: **ω ≥ 9**, each "with a complete Lean 4 formalization"), and
  Y. Miwa (Zenodo, 5 Sep 2026: ω ≥ 7, computer-assisted "theorem candidate"). The Fable result (14 Dec) is three
  months later and two primes weaker.
* **lcm ≥ 105,411,381,075 is superseded by C. Fang, "The least common multiple of an odd distinct covering exceeds
  10¹⁵"** (Zenodo, 10 Dec 2026; distortion method + conditioning on the class mod 15, exact integer certificate, no
  Lean). Schroeder's ω ≥ 9 paper also gives lcm ≥ 9,704,539,845 **in Lean** (claimed; I did not rebuild it), which is
  above our Lean 3,797,428,635. A. Gokalp (Zenodo, 6 Dec) claims a kernel-checked **Q ≥ 10⁸** and Q ≥ 10¹⁰
  conditional on Dai–Li–Li–Yi's lemmas.
* **The ideas behind Theorem D are in the 2026 literature**: conditioning on the residue mod 3 (or mod 9, 15, 27) and
  applying a Shearer/distortion bound in each fibre is used by Dai–Li–Li–Yi (9 ∣ Q, 5 ∣ Q), Gurwell (3-adic fibre +
  clique-Shearer, ω ≥ 6), Miwa (3-adic profile mod 27), Shimada (fibres mod 3, then mod 15) and Fang (mod 15).
  **Lemma L (tangent-plane lower bound for the independence polynomial in the Shearer region) I did not find stated
  anywhere**; its ingredients (multiaffinity, signs of mixed partials, monotonicity in the Shearer region) are
  Scott–Sokal 2005 / Hough–Nielsen App. C. So Lemma L + the two-fibre branching game may be a new *method*, but every
  numerical conclusion it has produced so far is weaker than what is claimed in public.
* **Status caveat that matters:** the whole 2026 wave is unrefereed, mostly on Zenodo, many items AI-assisted (several
  say so), and some are plainly wrong (Esposito claims a full nonexistence proof; axxen95's "Lean proof" rests on two
  axioms). The strongest claims (Schroeder ω ≥ 9, Fang 10¹⁵) come with Lean or exact certificates and look serious, but
  nobody outside their authors has checked them, as far as I found. **Refereed state of the art is unchanged: BFF 1987
  (ω ≥ 6 as BFF state it; see §3 for a dispute), Hough–Nielsen 2019 (3 ∣ Q), BBMST 2021–22 (no square-free odd
  covering; 9 or 15 ∣ Q).**

## 1. The table

"Ours" = project status (Lean on main; paper/computed in notes). Status column: **superseded** = a public claim is
strictly stronger; **matches** = same statement known; **open-known** = nothing published found.

| claim | best published (refereed) | best claimed (preprint) | ours | status |
|---|---|---|---|---|
| ω(Q) lower bound | ω ≥ 6, BFF II, Acta Arith. 48 (1987) [earlier: read from scan] | **ω ≥ 9**, Schroeder, Zenodo 10.5281/zenodo.22759614 (13 Sep 2026; Lean claimed) [read: TeX Thm 1.1, Lean audit file]; ω ≥ 8 (zenodo.22747841), ω ≥ 7 (zenodo.22739034; Miwa zenodo.22316092) [abstract] | Lean ω ≥ 6 (via lcm); paper + computed ω ≥ 7 (Fable) | **superseded** (by preprints; refereed bound is still 6) |
| lcm Q lower bound | none stated in a refereed paper; BFF tests evaluate to Q ≥ 218,243,025 (our computation, `literature.md` §6.4) | **Q > 10¹⁵**, Fang, zenodo.25057272 (10 Dec 2026; exact integer certificate, no Lean) [read: TeX Thm 1, intro, bibliography]; Q ≥ 9,704,539,845 Schroeder (Lean claimed) [read]; Q ≥ 10¹⁰ Gokalp, zenodo.24899843 (conditional on DLLY lemmas), Q ≥ 10⁸ kernel-checked [abstract] | Lean 3,797,428,635; paper + computed 105,411,381,075 | **superseded** (Lean bound too, if Schroeder's Lean is sound) |
| prime support of Q | 3 ∣ Q (Hough–Nielsen 2019); 9 or 15 ∣ Q (BBMST 2022) | **45 ∣ Q** (Dai–Li–Li–Yi, arXiv 2611.15110) [earlier]; 315 ∣ Q or 2025 ∣ Q or 16875 ∣ Q, P⁺(Q) > 17 (Gokalp, using DLLY lemmas) [abstract]; a modulus divisible by 9 or by 125 (Grewal, zenodo.24461413) [abstract] | 3·5·7 ∣ Q and (11 or 13) ∣ Q (Brief 133, computed); 3⁴5²7² ∣ Q if ω = 6 | 3·5·7 ∣ Q: **not found published** as such (DLLY gives 45; Gokalp's 315 is one branch of three); ours is computed-screen |
| no {3,…,17}-smooth odd covering | implied by nothing refereed (BFF: ω ≥ 6 excludes ≤ 5 primes only) | implied by Schroeder ω ≥ 7 | paper + computed (Fable) | **superseded** (preprint) |
| some modulus is small | — | some modulus ≤ 9 (DLLY Thm 1.2) [earlier]; no odd covering with all moduli ≤ 163 (Shimada, zenodo.24674518) [abstract]; a modulus ≤ 10⁴² with ≥ 4 prime factors (Fang, zenodo.25118701) [abstract] | — | n/a |
| number of moduli | ≥ 11 for any distinct covering with moduli > 2 (Agrawal et al., arXiv 2208.09720) [abstract]; Simpson 1985 (Znám) for regular coverings [earlier] | ≥ 65 moduli divisible by 3 and ≥ 17 divisible by 5 (Fang, zenodo.25118701) [abstract] | — | n/a (we have nothing) |
| square-free odd | none exist (BBMST, ANT 15 (2021)) | square-freeness needed only at p ≤ 19 (Grewal, zenodo.23296957, submitted to arXiv Oct 2026) [abstract] | — | n/a |
| moduli with ≤ 3 prime factors each | — | cannot cover (Schroeder, zenodo.22760638, Lean claimed) [abstract] | — | n/a |
| McNew–Setty Lemma 4.10 false | — | counterexample also recorded by Gokalp (zenodo.24899843, Dec 2026) [abstract] | paper + computed (Brief 101, 13 Dec) | **matches** (independent, same month) |
| McNew–Setty Conj. 4.4 (c(mn) ≤ c(m)c(n)) | — | claimed proved, Z. He, zenodo.25147630 (13 Dec) [abstract] | — | n/a |
| Lemma L (tangent plane of Z in Shearer region) | ingredients: Scott–Sokal, J. Stat. Phys. 118 (2005); HN 2019 App. C (affine in each variable) [earlier/memory] | not found | paper (Fable) | **open-known**: not found stated; low confidence that it is new (it is a two-line consequence of known facts) |
| conditioning on first digit / class mod 3 | DLLY-type averaging over classes mod 3 is preprint only; BBMST/Hough condition prime by prime | Gurwell (zenodo.22151726, 29 Aug: 3-adic fibres + clique-Shearer, ω ≥ 6), Miwa (mod 27), Shimada (mod 3, mod 15), Fang (mod 15), Schroeder ("digit compression") [abstracts; Fang TeX read] | Theorem D (Fable) | **method known**; the specific two-fibre branching game with θ-leaves not found |

## 2. What each new item says (one line each, all unrefereed)

* **Schroeder** (independent researcher). Zenodo 22739034 (ω ≥ 7, 1 Sep), 22747841 (ω ≥ 8, 6 Sep), 22759614 (ω ≥ 9,
  13 Sep, v1.0.1 15 Sep), 22760638 (moduli with ≤ 3 prime factors, 9 Sep). [read] for the ω ≥ 9 package: TeX
  Thm 1.1 (ω(N) ≥ 9), Cor. (N ≥ 9,704,539,845), uniform uncovered density ≥ 1/1,002,375 for ≤ 8 primes. Lean:
  v4.32.0-rc1 + Mathlib, 24,971 files; **I grepped all `.lean` sources: no `sorry`, no `native_decide`, no `axiom`,
  no `ofReduceBool`/`skipKernelTC`** (only an `unsafe` replay script). `AuditRank9.lean` states the endpoint as
  `9 ≤ (Finset.univ.lcm modulus).primeFactors.card` from cover + `1 < modulus k` + `Odd` + `Injective`, and checks
  axioms ⊆ {propext, Classical.choice, Quot.sound}. **Not built here** (needs hours and ~500 MB of sources; our machine
  rule forbids long builds). Method: distortion/charging at the last fixed digit, supermodular comparison, finite
  rational certificates. His literature audit says BFF implies only ω ≥ 5 (see §3).
* **Miwa**, zenodo 22316092 (5 Sep, v2): ω ≥ 7 "theorem candidate"; finite optimisation over 28 rooted-tree orbits of
  the 3-adic profile mod 27, max 200282/200475 < 1; the author says the analytic lemmas are not established by the
  enumeration.
* **Gurwell**, zenodo 22151726 (29 Aug): ω ≥ 6 by 3-adic fibre decomposition + clique-Shearer (certificate 121/720,
  uncovered fibre measure < 233/484). Same flavour as Theorem D, weaker statement.
* **Hackmon**, zenodo 19495464 (Apr): ω ≥ 5, and five primes for 98.2 % of exponent patterns (rest conditional).
* **Fang (MathLab)**, zenodo 25057272 (10 Dec): Q > 10¹⁵ [read: TeX]. Finite-height distortion (BBMST/DLLY) reduces
  to one period, closed by conditioning on the class mod 15; exact integer certificate; cites Schroeder and an AIRR
  preprint of L. Eriksson (q-adic tower elimination, Dec 2026, not read). The paper states AI systems developed the
  proofs and that the sponsor has not verified them. Zenodo 25118701 (12 Dec): small moduli and forced multiplicities.
* **Gokalp**, zenodo 24899843 (6 Dec; also aiXiv 2611.03226): Lean-checked Q ≥ 10⁸ (tower/moment/grid inequalities,
  no LLL), connected to formal-conjectures' `erdos_7`; Q ≥ 10¹⁰ and divisibility constraints using DLLY lemmas;
  McNew–Setty Lemma 4.10 counterexample with a corrected Shearer-region form — **the same pair of results as our
  Brief 101 (`l410.md`)**.
* **Shimada**, zenodo 24674518 (30 Nov, v2): no odd covering with all moduli ≤ 163 (fibres mod 15 + CP-SAT with
  rigorous rounding); code github.com/tatudrag0n/odd-covering-153.
* **Grewal**, zenodo 23296957 / 24461413: BBMST's square-free hypothesis needed only at p ≤ 19; "a modulus divisible
  by 9 or by 125"; submitted to arXiv (not yet visible there today).
* **Toker** (zenodo 23927150): Shearer-type "complete-divisor maximality" up to 7 primes; false at large rank.
* **Xiang** (zenodo 24947810, also aiXiv 2612.02565): a barrier for the prime-by-prime BBMST union bound.
* **Henne / Eidon Labs** (zenodo 24642373): best assignment found at N = 9,704,539,845 leaves 5.485 % uncovered
  (search, not a result).
* **Not credible / not results:** Esposito (Jan 2026, several records: "Global nonexistence of odd distinct
  covering systems"; the finite LP part on ℤ/11025 is plausible, the induction is not); axxen95 Lean "proof" of the
  conjecture with two non-standard axioms (v1.1 retracted for an inconsistent axiom system); Zeraoulia (divisor-sum
  note, folklore 2N ≤ σ(N)).
* **Refereed/arXiv items re-checked, no change:** Hough–Nielsen; BBMST (both); Guo–Sun; Simpson–Zeilberger;
  Harrington–Sun–Wong (DM 2022); Bispels et al., now **Discrete Math. 349 (2026) 115013** (published; variant with
  one repeated modulus); Dai–Li–Li–Yi still arXiv v1 only; McNew–Setty v2; Mian–Siddique arXiv 2607.25628.
  New arXiv items on distinct coverings, none on odd-lcm bounds: 2610.34541 (Filaseta–Kalogirou–Klein, prime min
  modulus q ≥ 11; no covering by distinct multiples of q), 2611.35540, 2605.18644 (2,3,5-smooth coverings),
  2607.19029, 2611.01282, 2506.11359, 2407.15280, 2208.09720. erdosproblems.com/7 (stored copy) lists none of the
  2026 preprints.

## 3. A disputed point: does BFF 1987 give ω ≥ 6 or ω ≥ 5?

Brief 103 read BFF II (Acta Arith. 48, scan) and recorded that BFF state n ≥ 6 as a consequence of their condition II.
Schroeder's literature audit says BFF's unrestricted condition "implies only ω(N) ≥ 5" (it derives this from the
exponent-free condition I, ∏(p−1)/(p−2) − Σ1/(p−2) > 2, which indeed fails only from five primes on). Miwa and Gurwell
take ω ≥ 6 as BFF's. Our Brief 133 re-derived ω ≥ 6 independently (Theorem B limits, computed exact), and Brief 105
checked BFF II's proof (with one gap filled). So for this project: **ω ≥ 6 is BFF II (refereed) + our re-derivation**;
the discrepancy is in Schroeder's reading, not ours. Worth one line in any write-up.

## 4. Consequences for the project (recommendation, not done)

1. Stop describing 105,411,381,075, ω ≥ 7, "{3,…,17}-smooth excluded" or the 1,285-set list as new. They are at best
   independent re-derivations of weaker forms of public claims.
2. The Lean headline `odd_covering_lcm_ge_3797428635` (and Brief 150's 4,583,103,525) is below two public Lean
   claims (Gokalp 10⁸ is below ours; **Schroeder 9,704,539,845 is above**). Its remaining value is that it is our own
   kernel check of a different method, and lighter to build.
3. The most useful next step would be an **independent check of Schroeder's Lean package** (pin v4.32.0-rc1; it
   takes hours, so not on this machine within the rules) or of Fang's integer certificate (small: the source zip is
   7 KB plus a reproduction archive). A Fang check would tell whether 10¹⁵ stands; if it does, the fibre/Theorem-D
   line has no numerical target left below 10¹⁵.
4. Lemma L may still be worth a short note (with Scott–Sokal and HN App. C credited for the ingredients), but its
   novelty is uncertain and I would not claim it.

## 5. Search log (what was searched)

arXiv API (abstract/title queries: "odd moduli", "odd covering", covering ∧ odd, "covering system" ∧ odd,
"covering systems" ∧ lcm, "distinct covering"); OpenAlex (title search; "cited by" lists for SZ 1991 (17 works), Guo–Sun (14) and HN (20) — by title none
of the citing works gives an odd-lcm or ω bound beyond those above (one not opened: "Lattice coverings and
homogeneous covering congruences", 2026); BFF's two Acta Arith. papers are not indexed with citations there; the
title search surfaced the Zenodo items); Zenodo API (eight
queries, 137 distinct hits; every odd-covering item listed above opened); web search (Shearer region convexity,
"seven" prime divisors odd covering); erdosproblems.com/7. **Not reachable/not done:** MathSciNet and zbMATH full
records (no access), Google Scholar "cited by" (no API), the AIRR and aiXiv servers (only seen through citations),
Churchhouse 1968. Downloaded and checksummed (`literature-3-data/downloads.sha256`): Schroeder ω ≥ 7 and ω ≥ 9
packages, Fang's PDF and TeX.
