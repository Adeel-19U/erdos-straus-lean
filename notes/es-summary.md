# Erdős–Straus: where things stand (Brief 121, internal synthesis)

Branch `delegate/es-synthesis` (from `research-notes` 7c62f0f), 13 Dec 2026. **For Adeel's own review; not for
publication.** **The conjecture is open. Nothing in this project proves it.**

Sources: claude/CORE.md, claude/SUMMARY.md and claude/ROADMAP.md (Project); `barriers.md` (Brief 93) and the notes of
Briefs 110–115 (`qforms.md`, `es-ffield.md`, `es-descent.md`, `es-zerosum.md`, `es-cubic.md`, `es-kills.md`) on this
branch; the Lean code on `main` (every theorem name below was checked with `git grep` on `origin/main` at the time of
writing). Modelled on `e7/summary.md`.

**Labels** (RULES.md): **Lean** = on main, checked in CI, standard axioms only (root package: eight theorems; the
`optimality/` audit: 323 theorems). **Lean-3p** = third-party Lean built in our CI. **paper** = a proof written in our
notes, not formalised. **computed** / **computed-bounded** = exact arithmetic, a guide and not a proof. **heuristic** =
anything weaker. **lit** = a published theorem quoted; **[memory]** marks bibliographic details not re-checked here.

---

## 1. The problem and the reduction

**The conjecture** (Erdős–Straus 1948; Erdős problem 242): for every n > 2 there are positive integers x < y < z with
4/n = 1/x + 1/y + 1/z. **Open.**

**Reduction, all Lean:**

| step | theorem(s) | credit |
|---|---|---|
| ES for every n > 2 outside Mordell's six classes {1, 121, 169, 289, 361, 529} mod 840 | `ErdosStraus.mordell` (Challenge.lean, ErdosStraus/Mordell.lean) | Mordell 1967 [memory] |
| reduction to primes in those classes; all are ≡ 1 (mod 24) | `reduction_to_primes`, `EXC_mod24` | folklore |
| ES p ⟺ some witness passes `witOK` (bounded search, M ≤ 2p³); the conjecture ⟺ every hard prime has a witness | `ES_prime_iff_witness`, `ES_prime_iff_witness_le`, `conjecture_iff_witnesses` | here |
| divisor conditions C(T, e, a) give witnesses | `witOK_of_condII`, `witOK_of_condI` | here (Brief 31) |
| (H_e) with any bound ⇒ ES; with a free, ⟺ ES | `conjecture_of_hypHe`, `conjecture_iff_hypHeAny` (CondHe.lean) | here (Brief 56) |
| a = 1, Type II as a factorisation: m·p + 1 = (4km − 1)(em − 1) | `condII_one_iff` (CondA1.lean) | here (Brief 65) |

A **hard prime** is a prime p with p mod 840 in Mordell's classes. For e ≡ 3 (mod 4) put N_II(e) = (p + e)/4 and
N_I(e) = (ep + 1)/4. The conjecture is exactly: every hard p has a, b, e with e | a + b and 4ab | p + e (Type II) or
4ab | ep + 1 (Type I). Its open core (§4) is

> **(H_e)**: every hard p has some e ≡ 3 (mod 4) and a divisor d of N_II(e) or N_I(e) with d ≡ −1 (mod e).

## 2. What is proved in Lean (grouped)

### 2.1 The compared theorems and explicit witnesses

| claim | theorem(s) | credit / label |
|---|---|---|
| the eight compared statements: Mordell mod 840; Ionascu–Wilson mod 1320 and 9240; mod 2,762,760; Salez-type mod 120,120, 2,042,040, 38,798,760, 892,371,480 (unit squares and listed classes excepted, fewer exceptional classes than the original searches) | `ErdosStraus.mordell`, `ionascu_wilson_1320`, `ionascu_wilson_9240`, `mod_2762760`, `salez_120120`, `salez_2042040`, `salez_38798760`, `salez_892371480` (Challenge.lean) | Lean, Lean core only; methods of Mordell, Ionascu–Wilson (2011), Salez (2014) [memory] |
| G_ℓ witness families for every prime ℓ ≥ 5, tables proved exact for 5 ≤ ℓ ≤ 61 | `G_family_II`, `G_family_I`, `G_general`, `G_tables` | Lean (from Brief 22) |
| exceptions have density zero, with an explicit count | `density_not_ES_zero`, `card_not_ES_le` | Lean |

### 2.2 Limits of the covering method and the τ theory

| claim | theorem(s) | label |
|---|---|---|
| **square wall**: unit-square classes are not polynomially solvable; every finite covering misses infinitely many primes | `no_poly_of_unit_square`, `not_covered_of_unit_square`, `infinite_primes_not_covered`, `entryOK_infinite_primes_not_covered` | Lean |
| every witness of p ≡ 1 (mod 4) has ab ≥ n₂(p); no uniform witness bound; Mordell's classes = {n₂(p) ≥ 11} | `witness_ab_nonres`, `leastNonRes_le_witness`, `no_uniform_witness_bound`, `exc_iff_leastNonRes` | Lean |
| parity rules of the Elsholtz–Tao families; tree reasons obey them | `dvd_of_solvable`, `entryOK_parity` | Lean |
| ξ-points: ξ₅, ξ₇ at 17 in no family class with v₁₇ ≤ 5; no witness at any modulus; ξ_ℓ(2) never a witness class | `xi5_not_in_family`, `no_witness_all`, `two_not_in_witness` | Lean |
| **exceptional = covered**: for odd primes ℓ ∤ τ, ξ_ℓ(τ) has no witness ⟺ no power of ℓ in τ's Z-list; small τ exact | `noWitnessAt_iff_starFree`, `hard_iff_not_exc`, `exc_covered`, `zlists_hard`, `zlists_exc_iff` | Lean (Briefs 45–81) |
| sharp bounds: τ hard at every ℓ with 4ℓ > (τ+1)(3τ+1); largest exceptional prime ≤ (τ²+6τ+1)/4 | `star_sharp`, `tau_hard_sharp`, `tau_hard_exc` | Lean |
| ℓ = 2, 3 exact; squares hard at every odd ℓ ∤ τ; Z-list entries force non-residues | `two_iff`, `three_iff`, `square_hard_odd`, `star_nonres`, `sq_not_in_witness` | Lean |
| hard points lift to infinitely many primes with no witness of modulus ≤ X | `infinite_primes_no_small_witness` | Lean |
| every non-square τ in class A has an exceptional prime; class B 11/15 | `nonsq_classA`, `cor5_classB`, `theorem4` | Lean (Briefs 64, 68) |

### 2.3 Conditional bridges (hypotheses stated as explicit Props)

| claim | theorem(s) | hypothesis |
|---|---|---|
| under Schinzel's H, for every finite E infinitely many hard p have no witness using any e ∈ E | `prop3` (CondFamilies.lean) | `HypH` (Brief 33) |
| GRH-type split of (H_e): `HypEQ`, `HypED` ⇒ ES; `HypE B ∧ HypQ B` false for every B (p = 1201, e = 11) | `conjecture_of_hypEQ`, `conjecture_of_hypED`, `not_hypE_and_hypQ` | none for the last (Brief 85) |
| almost-all (H_e) with bounded e, from a sieve count | `theorem1`, `theorem_e3` (HeAlmostAll.lean) | the sieve count (Briefs 73, 76) |
| one (e, kind) fails i.o., from a half-dimensional sieve count | `theorem1`, `theorem2`, `noKind2_of_allR` (HalfSieve.lean) | the sieve count (Briefs 57, 61) |
| infinitely many hard p with every witness ab ≥ c·log p (c < 1/5); ≫ log p·log log p | `hard_witness_lower_log` | `HypN2Log c` (Linnik–Xylouris, paper; Brief 86); `HypN2Mont` for the GRH version |
| if the third-party Paley statement holds: every witness ab ≥ (1/8)·log p·log log p for infinitely many hard p | `hypN2Mont_of_manySquares`, `hard_witness_lower_of_paleyThirdParty` | `PaleyManySquaresThirdParty` (Brief 95) |

### 2.4 Third-party results

* **Trybushnyi** (Nov 2026 preprint, unrefereed): exceptions have relative density zero among primes, and
  #{n ≤ N : ¬ES} ≤ N·exp(−(log N)^{3/4}/8689) once ⌊log₂ N⌋ ≥ 2⁶⁴. `primes_not_ES_density_zero`, `main_bound_8689`
  (`external/trybushnyi/`). **Lean-3p**, built in our CI; the paper read in part (Brief 30). Dahan's competing preprint
  has a gap (Prop. 7.7, Brief 30).
* **Alpöge's GRH for Dirichlet L-functions** (arXiv 2611.39024, 2611.38136; Nov 2026): a Lean archive whose top theorems
  state RH and GRH with standard axioms. **Unrefereed and not understood**: an independent build (arXiv 2611.37492)
  passed the kernel but trusted official caches and did not analyse the mathematics. Not built here (≈110 GB, Lean
  4.33.1). We use the downstream Paley statement only as a hypothesis (2.3). **Nothing here becomes unconditional
  because of it.**
* **Elsholtz–Tao** (J. Aust. Math. Soc. 2013 [memory]): solution counts ≍ log³ p on average; Prop. 1.6 (no a = 1
  solutions for squares) — the source of the square test (§6). lit.
* **Bright–Loughran** (Bull. LMS 2020 [memory]): no Brauer–Manin obstruction on the Erdős–Straus surfaces. lit.

## 3. What is computed

* **Every hard prime < 10¹² has a witness, and a Type II witness**; least-e record 87; least-ab record 11,035; record
  least ab ≈ 0.5–0.75·log³ p (computed-bounded, Briefs 15, 42; `per-prime.md`, `per-prime-1e12.md`).
* Every hard prime < 10¹⁰ has an a = 1 condition; least a = 1 e ≤ 143, equal to the least e for 99.6% (computed-bounded,
  Brief 60).
* Lean residue theorems (`G_general` with ℓ ≤ 10⁴ plus `salez_892371480`) cover all but 29 of the 14,215,707 hard primes
  < 10¹⁰ (computed, Brief 71). **40,238,641 is in no G_ℓ** with ℓ prime, the only such prime < 10¹¹ (computed, two
  methods, Brief 75).
* Random model for e₁: max e₁ ≈ (log p)^{2 ln 2} ≈ (log p)^{1.39}, fits all data to 10¹⁰ (heuristic, Brief 66).
* Hardness anatomy: 73% of failures of the 200 hardest p < 10¹⁰ are obstruction R; hard primes have many small residues
  (n₂ median 19 vs 13) (computed, Brief 82).
* Every non-square τ ≤ 10⁹ has an exceptional prime (computed-bounded, Briefs 64, 92).
* Square test data: 0 a = 1 solutions for 2,284 odd squares s² < 10⁸ (gcd(s, 210) = 1) against a main term ≈ 39;
  hard primes sit at 0.90–0.91 × the main term, controls at 1.09× (computed, Brief 114).
* Literature: Salez checked ES for n ≤ 10¹⁷ (lit [memory]); our own data go to 10¹² for hard primes.

## 4. The open core (CORE §1, §7)

**The core:** (H_e) as in §1, with no bound on e (a bound e ≤ (log p)^C is what the data suggest). In Lean it implies
ES, and with a free it is equivalent (§1).

**Why a prime is hard: one mechanism (paper, Briefs 82–83, CORE §2, §7).** For a prime q | N_T(e), q ∤ e,
reciprocity gives (q/e) = (q/p) = (−e/q). A divisor ≡ −1 (mod e) is a non-residue mod e, so it needs prime factors of
N_T(e) that are non-residues mod p. Hence the **two failure modes** at a given e:

1. **Obstruction R**: every prime factor of N_T(e) is a residue mod p, i.e. splits in Q(√−e). For class-number-one e
   (11, 19, 43, 67, 163) this is exactly "4N is primitively represented by u² + e·v²" (paper, standard; 0 mismatches in
   4,000 hard primes < 10⁹, computed). At an **admissible** e ((p/e) = −1) R is impossible.
2. **The subset effect**: non-residue factors exist but no ±-weighted product of the prime factors lands on −1 mod e
   (exact form, Brief 113). At admissible e this is the only failure mode, and it is purely a length problem (N has
   ≈ log log p prime factors).

Mordell's classes are exactly the primes for which the smallest e (3, 7) always fail; that is why the problem starts at
e = 11 (CORE §2).

**The gap is two-sided** (CORE §3): upward we have "almost all p" (Briefs 73, 77), downward "e unbounded under
Schinzel's H" (`prop3`) or "e₁ ≥ 7 i.o. under a level θ > 0.99963" (Briefs 83, 89, 94). Nothing per-prime either way.

## 5. Every route tried (one table)

Verdicts: **closed** (a proof or a computation shows the route cannot reach ES), **dead end** (the route reduces to the
core or to an equally open problem), **partial** (proves something, not ES), **queued**.

| route | briefs | verdict | reason in one line | label |
|---|---|---|---|---|
| finite coverings / polynomial families (Mordell, Salez, G_ℓ) | early briefs, 22, 71 | closed | square wall: unit-square classes are not polynomially solvable, so infinitely many primes escape | Lean |
| ξ-points and τ theory (which limit points escape) | 8–81, 84 | partial, complete | escaping set described exactly for odd ℓ ∤ τ and never empty | Lean |
| ξ₅ types B and ad; the 18 P residues | 11, 21, 27, 34, 41, 49 | open side issues | excluded only to bounded levels; no viable method found | computed-bounded |
| G_ℓ with prime ℓ | 22, 75 | closed | 40,238,641 lies in no G_ℓ; composite "ℓ" = a = 1 conditions = (H_e) | computed |
| divisor conditions C(T, e, a), a = 1 | 31, 60, 65 | = the core | cover every hard p < 10¹⁰, but proving it for all p is (H_e) | Lean + computed |
| finite algebraic incompatibility of finitely many e | 33, CORE §7 | closed (under H) | Schinzel's H makes every finite system of failures satisfiable i.o. | Lean (`prop3`) |
| class-number-one fields (u² + e·v²) | CORE §7 | dead end | different fields, no relation; mod e gives only (p/e) = 1 | paper |
| conditional reformulation via standard hypotheses | 52 | dead end | no standard hypothesis (GRH, EH, Hooley, Chowla, H) is known to imply (H_e) | lit survey |
| (H_e) split into GRH part + prime-factor part | 85 | closed | `HypE ∧ HypQ` false; `HypEQ` heuristically false; `HypED` no cleaner; GRH does no work | Lean + heuristic |
| upward sieves, bounded or slowly growing e | 73, 76, 77 | partial | almost all p only; stops at e ≤ exp((log p)^{1/3}); no per-prime statement | paper (+ Lean step) |
| downward sieve, one shift | 57, 61 | partial | one (e, kind) at a time fails for ≫ x/(log x)^{3/2} hard p | paper (+ Lean step) |
| downward sieve, two shifts at e = 3 | 83, 89, 94 | closed (unconditionally) | needs level of distribution θ > 0.99963; known levels ≤ 5/8, fixed class | paper + computed |
| three or more shifts | 83 | closed | sieve dimension > 1, beyond every standard hypothesis | paper |
| Chen-type switching | 94 | closed | barrier is quantitative (needs switching loss ≤ 1.06×, Brun–Titchmarsh floor 4×), not parity | paper + computed |
| least non-residue / character bounds | 19, 86, 88, 95 | partial, capped | gives ab ≥ c·log p i.o.; ceiling log² p vs observed log³ p; R already vanishes at admissible e | Lean + paper |
| GRH (Alpöge) | 88, 95 | no gain | supplies admissible e only; no levels near 1, no EH or H | third-party, as hypothesis |
| Brauer–Manin | 110, 115 | closed | no Brauer–Manin obstruction (Bright–Loughran); local conditions all hold | lit |
| positive-definite quadratic forms | 110 | closed | polynomial families over definite forms collapse to residue classes (square wall); norm forms select failures | paper + computed |
| function fields 𝔽_q[t] | 111 | dead end | analogue open; same divisor-in-a-class core; large-q / Weil route fails | paper + computed |
| descent from a minimal counterexample | 112 | closed | prime factors of failing N are no harder than a matched baseline; transfer lemma constrains nothing | paper + computed |
| zero-sum / subset-product theory | 113 | closed | Kneser/Balandraud need ≳ √(e/2) spread factors; N has ≈ log log p; certify a few % | paper + computed |
| one cubic per prime, per-modulus divisor tools | 114 | closed | every chart ties the modulus to the integer; fails the square test | paper + computed |
| model-theoretic transfer / ultraproducts | 115 | closed | local shadow trivially true; no ultraproduct of 𝔽_q[t] is ≡ ℤ | paper |
| Lovász local lemma / Shearer | 115 | closed | for fixed p every event is 0/1; nothing random | paper |
| per-prime group facts | 115 | dead end | reach N only via reciprocity; at the e₀ where R breaks a witness exists only 59.7% of the time | paper + computed |
| circle method with enough variables | 119 | queued | must pass the square test first | — |
| per-prime existence objects (continued fractions of √p, Pell, units) | 120 | queued | do see primality; long shot | — |

## 6. The square test: the filter for new ideas (Brief 114)

**Statement (paper; Elsholtz–Tao Prop. 1.6 in our notation).** Let s be odd with gcd(s, 210) = 1. Then s² lies in
Mordell's six classes, and for every e ≡ 3 (mod 4) every prime factor q ∤ e of (s² + e)/4 or (es² + 1)/4 is a residue
mod e (from −e ≡ s², resp. (es)² ≡ −e, mod q, and Jacobi). So no divisor is ≡ −1 (mod e), and s² has **no** Type I or
Type II solution of this shape, for any a, though its local main term is ≍ log² n (≈ 39 at 10⁸). Checked on 2,284
squares and reproduced on 90 (computed).

**Consequence.** Any argument of the form "local main term + error controlled uniformly in the residue data" proves the
false statement for s². A proof must use the **primality of p at main-term size**, not only in an error term.

**How to use it.** Before spending time on a route, ask: does every step hold verbatim with p replaced by an odd square
s² in Mordell's classes? If yes, the route cannot work. The quantity that separates p from s² is the Jacobi twist (·/e)
on the divisors of N_T(e), which for p is controlled by whether some prime factor of p + e (or ep + 1) is a non-residue
mod p — the least-non-residue problem for prime factors of shifted primes (CORE §4). Of the routes in §5, sieves on
average, per-modulus divisor estimates, local-density heuristics and the circle method in naive form all fail this test;
Brief 119 must pass it before anything else.

## 7. What remains open

* **(H_e)**, the open core (§4): for each hard p, some e (plausibly ≤ (log p)^C) with a divisor of N_II(e) or N_I(e)
  ≡ −1 (mod e). No known method gives any per-prime statement of this kind. Even the weakest ingredient is open: that
  (p + e)/4 has a prime factor in a prescribed class mod e for some e ≤ (log p)^C (a Linnik-type problem for prime
  factors of shifted primes; paper/heuristic assessment, CORE §4, §7).
* A per-prime lower bound for the number of solutions (Elsholtz–Tao prove log³ p on average only).
* Downward: e₁ ≥ 7 i.o. unconditionally (needs θ > 0.99963); e₁ ≥ 11 i.o. under any standard hypothesis.
* Track A leftovers: ξ₅ types B and ad; the 18 P residues; the converse of Brief 55 for τ ≡ 1 (8), 4 (16), 0 (16)
  (`open-list.md`).
* Infinitude or finiteness of primes in no G_ℓ (heuristically finite; 40,238,641 the only one < 10¹¹).

**Honest summary.** ES is proved in Lean on all residue classes the covering method can reach, for density-one sets of
n, and conditionally in several forms; it is checked for hard primes to 10¹²; its open core is a per-prime divisor
problem that every method tried (§5) either fails to reach or reduces back to. The research phase is essentially
complete; Briefs 119–120 are the remaining long shots, with low expectations.
