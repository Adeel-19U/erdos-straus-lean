# New routes for Erdős–Straus: literature since 2020, candidates, kill tests (Brief 131)

Branch `delegate/es-scout` (from `research-notes` 877483a), 14 Dec 2026. Internal; nothing here is published.
**The conjecture is open. Nothing in this note proves it.**

Labels (RULES.md): **lit** = a published or posted result quoted (refereed or not, as stated); **paper** = argued here,
not formalised; **computed** = exact arithmetic over the stated set; **computed-bounded** = exact, but only up to a stated
bound; **heuristic**. **[memory]** marks a bibliographic detail I did not re-check this session.

Notation as in CORE: hard p (Mordell's six classes mod 840); for e ≡ 3 (mod 4), N_II(e) = (p + e)/4,
N_I(e) = (ep + 1)/4; an a = 1 condition at e is a divisor d | N_T(e) with d ≡ −1 (mod e).

## 0. Summary

* **Literature (§1).** Nothing since 2020 touches the open core (CORE §1, §7). The new items are: parametrisations
  equivalent to Type I/II (Chamberland, refereed; Bello-Hernández–Benito–Fernández; Bradford), almost-all and
  search-depth results (Dahan 2608.24035; Trybushnyi and Dahan 2611.08717 already in CORE §8 / Brief 30), a lower
  bound for Schinzel's threshold (Pomerance–Weingartner), and a generalisation of the square vanishing to every m ≡ 0
  (mod 4) (Jiang 2609.09204). On the analytic side, the useful new tools (Ford's Poisson model for prime factors of
  shifted primes, levels of distribution 66/107 and 1/2 + 1/40, Green–Sawhney, Maynard's incomplete norm forms) are
  all average or counting results.
* **Seven candidates (§2)**, none in CORE §5–10. Four die on paper (C3–C6) and one dies by computation (C1). C2 passes
  both filters and its calibration test. C7 is an almost-all side route.
* **The one new object worth keeping: the real-character-corrected main term M\* (C2, §3).** For prime e ≡ 3 (mod 4),
  #{d | N : d ≡ −1 (mod e)} = M_e + Err_e exactly, with M_e = (τ(N) − Σ_{d|N} (d/e))/(e − 1) (principal and real
  characters) and Err_e the non-real characters. **M_e = 0 identically on squares** [paper; computed: 0 nonzero entries for
  2,995 squares]. So M\* is a main term that passes the square test, and it is positive at admissible e, where
  primality enters. On 50,065 hard primes near 10⁹, E[S] = 0.98–0.99·E[M\*] for every cut-off T, M\* separates failures
  from successes almost perfectly (AUC 0.996, against 0.78–0.91 for the uncorrected τ(N)/(e−1)), and P(S = 0 | M\*) lies
  below the Poisson value exp(−M\*) once M\* > 1 [computed]. The open step is a per-prime bound for Err, which is the
  core in a new form.
* **C1 (seed the witness with the least prime non-residue q₀) is killed [computed-bounded].** 1.1% of 2,003 hard primes
  near 10⁹ and 16.5% of the 200 hardest primes below 10¹⁰ have **no** a = 1 witness with q₀ | d and e ≤ 20,000
  (between q₀^{2.6} and q₀^{4.1} for the q₀ that occur), and the failure rate rises with q₀.
* **Ranked follow-ups (§5):** (1) C2: per-prime lower bound for M\* and the Err conjecture, tested to 10¹²; (2) a Lean
  statement that M\* vanishes on squares (strengthens the filter); (3) C7, the almost-all calibration, at low priority.

## 1. Literature since 2020

Only the items relevant to the brief. CORE §8 and Brief 30 already cover Alpöge's GRH archive, Trybushnyi (2611.14167)
and Dahan (2611.08717); they are not repeated.

| item | what it proves | refereed? | touches the core? |
|---|---|---|---|
| Chamberland, *The Erdős–Straus conjecture and the structure of primes*, Integers 26 (2026) #A42 | Type II solutions of 4/p ⟺ p = qr − 4s₁s₂ with q ≡ 3 (mod 4) and s₁, s₂ dividing (q + 1)/4; conjectures every prime has this form | yes (accepted Feb 2026) | no: Type II rewritten, = (H_e). Its conjecture is the core |
| Bello-Hernández, Benito, Fernández, arXiv 2606.10922 (Jun 2026) | a divisor function fab(n, a, b) that recovers exactly the decompositions with all denominators divisible by 4; comparison with Type I/II | no | no (parametrisation) |
| Jiang, arXiv 2609.09204 (2026) | f_I, f_II as divisor counts of n² in classes mod 4n − p; Type II concentration; **Thm 8.8: f_I^{(m)}(n) = f_II^{(m)}(n) = 0 at odd squares for every m ≡ 0 (mod 4)** (generalises Elsholtz–Tao 1.6); Thm 8.3: a real character mod e_n can kill one type but not both unless m is a square; conjecture f_I > f_II for p ≢ 1 (mod 8) | no | no, but it **confirms the square test independently** and adds the remark that for square numerators no criterion modulo squares can separate the types |
| Dahan, arXiv 2608.24035 v2 (Nov 2026) | for fixed depth J, the primes ≡ 1 (24) with no witness of depth ≤ J number ≪ N/(log N)^{1+A(J)/2}; an unconditional obstruction at shift c = 7 for ≍ N/(log N)^{3/2} primes; large-sieve bounds exp(−0.09(log N)^{2/3}) at growing depth | no | no: almost-all, and the c = 7 obstruction is our Brief 57 (one e, one kind) |
| Pomerance, Weingartner, arXiv 2511.16817 v2 (Jan 2026) | if Schinzel's n_m exists then n_m ≥ exp(m^{1/3+o(1)}); for m ≥ 6.52·10⁹ there is a prime p ∈ (m², 2m²) with m/p not a sum of three unit fractions; Vaughan's almost-all with explicit m-dependence; heuristic "probability exp(−(log p)³/m)" of no solution | no | no (m large). Its heuristic matches our log³ p scale (CORE §3) |
| Mihnea, Dumitru, arXiv 2509.00128 (2025) | ES checked to 10¹⁸ (uncertified) | no | no; already in ROADMAP. (erdosproblems.com/242 attributes the 10¹⁸ check to "Mignotte and Dubickas"; I could not reconcile this and did not check further) |
| Elsholtz, Planitzer, Proc. Roy. Soc. Edinburgh A 150 (2020) | in every reduced class, infinitely many primes have ≫ exp(c·log p/log log p) solutions of m/p | yes | no (infinitely many primes, not all) |
| Ventas, arXiv 2605.04551 (2026) | "ceiling continued fractions" from divisors of p + i; heuristic Borel–Cantelli finiteness; tests at 10¹⁷, 10⁵², 10¹³¹ | no | heuristic only |
| Bradford 2602.11774, Dyachenko 2511.07465, Mballa 2502.20935 / 2602.20036, Ghermoul 2508.07367 (5/n) | claimed proofs or "partial resolutions" | no | **not read**. Any such claim should first be run against the square test (Lean `square_wall`) |
| Ford, *Poisson approximation of prime divisors of shifted primes*, IMRN 2025 (arXiv 2408.03803) | total-variation comparison between the prime factors of a random p + a and a Kubilius/Poisson model; prime factors in disjoint sets are nearly independent Poisson | yes | average over p only, so it fails the square test as a per-prime tool. Usable for C7 |
| Lichtman, arXiv 2309.08522 (2023); Stadlmann, arXiv 2309.00425 (v3 2025); Li 2602.20917 (2026) | levels of distribution for primes: 66/107 ≈ 0.617 (triply well-factorable weights; 5/8 under Selberg); 1/2 + 1/40 for smooth moduli | Lichtman/Stadlmann [memory: accepted]; Li no | no: Brief 89 needs θ > 0.99963 for the two-shift downward result |
| Matomäki, Merikoski, Teräväinen, arXiv 2401.17570 (2024) | a sieve that detects primes in multiplicatively structured sets | [memory: yes] | no (counts primes in sets; our need is per-integer) |
| Maynard, *Primes represented by incomplete norm forms*, Forum Math. Pi 8 (2020) [memory]; Green–Sawhney, *Primes of the form p² + nq²*, arXiv 2410.04189 (v3 Jun 2026) | asymptotics for primes represented by incomplete norm forms (n ≥ 4k) and by x² + ny² with x, y prime (n ≡ 0, 4 mod 6) | Maynard yes; G–S [memory: accepted] | no: they count **which primes are represented**, with multiplicity, on average. Our chart p + 4k = e(4km − 1) needs **every** hard p represented, a per-n problem (Brief 119 closed the circle method; definite forms Brief 110) |
| Rakhmonov, arXiv 2412.03040 (2025); Friedlander–Gong–Shparlinski (2010) | non-trivial bounds for Σ_{n≤x} Λ(n)χ(n − l), χ mod D, from x ≥ D^{5/6+ε} | Rakhmonov no | no: sums over p, while our character is mod e and evaluated on the factors of one p + e |

**Verdict [lit survey]:** no item since 2020 gives a per-prime statement about divisors (or prime factors) of p + e in a
class mod e, and no item improves the exceptional-set bound beyond Trybushnyi's exp(−c(log N)^{3/4}) (CORE §8).

## 2. Candidate routes not in CORE §5–10

For each: the statement, how it passes the two filters (where primality enters; where the non-residue factor q of
Proposition 1 comes from), the first step that could fail, and the cheapest kill test.

**C1. Seeding with the least prime non-residue (Burgess).** *Statement:* every hard p has an a = 1 witness at some
e ≤ q₀^A whose divisor d is divisible by q₀ = the least prime non-residue mod p (Burgess/Vinogradov: q₀ ≤ p^{0.152+ε},
per prime, unconditionally). *Filters:* q₀ exists only because (·/p) is a non-trivial character, which fails for s²
(Jacobi symbol trivial), so the square test is passed; q₀ itself is Proposition 1's factor. *First failure:* the subset
effect: q₀ must combine with the other factors of N into −1 mod e. *Kill test:* compute the least seeded e. **Run;
killed (§4.2).**

**C2. Real-character-corrected main term M\*.** *Statement:* split the a = 1 count at prime e ≡ 3 (mod 4) by characters
mod e. The principal and quadratic characters give M_e = (τ(N) − Σ_{d|N}(d/e))/(e − 1) ≥ 0; the rest, Err_e, comes
from the non-real characters. Prove M\*_E(p) = Σ_{e≤E} M_e → ∞ per prime, and |Σ_{e≤E} Err_e| < M\*_E(p) for some E.
*Filters:* M_e = 0 identically when p = s² (every prime factor of N splits, CORE §7), so M\* passes the square test.
M_e > 0 exactly when some prime factor of N is inert in ℚ(√−e), i.e. a non-residue mod p (Proposition 1's q); at an
admissible e this is automatic for kind II, and that is where primality enters. *First failure:* the per-prime bound for the
non-real part, which is the subset effect in character form. *Kill test:* calibration of S against M\* on hard primes,
and growth of the largest M\* at which S = 0. **Run; survives the test (§4.1), but the second step is open.**

**C3. Box principle / Thue's lemma per prime.** *Statement:* a = 1 Type II is p = m·a·b − a − b (4 | a), i.e. coprime
a, b with a | p + b and b | p + a (Brief 114's surface). Find such a pair by a pigeonhole or lattice argument mod p.
*Filters:* fails the square test. Pigeonhole and lattice arguments produce solutions of congruences, and they apply
verbatim to s², where no solution exists. Divisibility a | p + b is not a lattice condition in (a, b) at all.
*Kill test:* the square test itself. **Killed on paper** [paper].

**C4. Single-prime large sieve across the moduli e.** *Statement:* bound Σ_{e≤E} Err_e for one p with the large sieve
inequality Σ_q Σ_χ |Σ a_n χ(n)|² ≤ (N + Q²)‖a‖². *First failure:* immediate. The coefficient sequence (divisors of
p + e) changes with the modulus e, so the inequality does not apply. The exact second moment over χ mod e is
(e − 1)·#{(d, d′) : d ≡ d′ (mod e)} ≥ (e − 1)·τ(N), which gives no saving. **Killed on paper** [paper]. This is
C2's second step attacked with the obvious tool.

**C5. Type I and Type II jointly at the same e.** *Observation [paper]:* e·N_II(e) − N_I(e) = (e² − 1)/4, so the two
shifted numbers share no prime factor outside e² − 1. For class-number-one e, obstruction R at both kinds gives
p + e = u² + ev² and ep + 1 = s² + et², hence s² + et² − eu² − e²v² = 1 − e²: an **indefinite** quaternary quadric
(signature (2, 2)), which has many integer points and no local obstruction. *Kill:* for any finite set of e, Schinzel's
H (`prop3`, Brief 33) gives infinitely many p that fail every one; the quadric adds nothing. **Killed on paper.** This
corrects CORE §7's remark that the two conditions have "no algebraic relation": there is one, but it is harmless.

**C6. Modular forms / theta series.** *Statement:* write the a = 1 count f₁(p) = Σ_m #{D | mp + 1 : D ≡ −1 (mod 4m), …}
as Fourier coefficients and use Deligne/Hecke bounds per p. *First failure:* the divisor-in-class counts are
coefficients of **Eisenstein** series only, namely the character sums Σ_{d|n} χ(d) of C2. There is no cuspidal part to
bound, so the expansion is C2 with no extra input. **Reduces to C2** [paper].

**C7. Almost-all calibration with Ford's Poisson model.** *Statement:* #{hard p ≤ x : S_E(p) = 0} ~ Σ_p
P(Poisson(M\*_E(p)) = 0)-type asymptotics for E ≤ (log x)^C. *Filters:* an average result, so it fails the square test as
a route to ES. It is **not** a proof route; it would make C2's heuristic a theorem on average and sharpen the
almost-all bounds of Briefs 73/77. Low priority.

## 3. The corrected main term (C2) in detail [paper]

Let e ≡ 3 (mod 4) be prime and e ∤ N, so that N = (p + e)/4 or (ep + 1)/4 (e ∤ N for hard p in both kinds). The only
real characters mod e are χ₀ and (·/e), and (−1/e) = −1. Orthogonality gives the exact identity

  S_e := #{d | N : d ≡ −1 (mod e)} = M_e + Err_e,
  M_e = (τ(N) − Σ_{d|N} (d/e)) / (e − 1),   Err_e = (1/(e − 1)) Σ_{χ mod e, χ² ≠ χ₀} χ(−1) Σ_{d|N} χ(d).

* Σ_{d|N} (d/e) = Π_{q^α ∥ N} (1 + (q/e) + … + (q/e)^α). This equals τ(N) iff every q | N has (q/e) = 1, i.e. obstruction
  R, and it is 0 iff some q with (q/e) = −1 has odd exponent. So **M_e = 0 ⟺ R at e**, and at an admissible e (where R
  is impossible for kind II, CORE §7) M_e = τ(N)/(e − 1) for kind II, since (N_II/p) = (e/p) = −1 forces an inert prime
  to an odd power. (For kind I, (N_I/p) = (4⁻¹/p) = 1, so nothing is forced.)
* **Squares.** For n = s², gcd(s, 210) = 1, every prime q ≠ e dividing N has (q/e) = 1 (the Jacobi argument of the square
  test). Restricting to divisors coprime to e gives M_e(s²) = 0 for every e. So **M\*(s²) = 0 identically**, and Err(s²) = 0
  too, since S(s²) = 0.
* **Where primality enters.** At an admissible prime e ((e/p) = −1), kind II gives M_e ≥ 2/(e − 1). So per prime,
  M\*_E(p) ≥ 2·Σ_{e ≤ E prime, e ≡ 3 (4), (e/p) = −1} 1/(e − 1). Under GRH the admissible primes are equidistributed
  from E ≈ (log p)^{4+ε} on, so this lower bound grows like log log E − log log log p [paper, sketch]. Unconditionally
  an admissible prime exists below a fixed power of p (Linnik-type bounds for the character (·/p)·χ₋₄ [memory]), with
  no usable count. The bound is weak, but it is genuinely per prime and it fails for squares. M\* is the first main term
  in this project with both properties.
* **What is left.** ES at p follows from |Σ_{e≤E} Err_e| < M\*_E(p) for one E. Err is the subset effect in character form
  (Brief 113), and no per-prime tool bounds it (C4). So C2 does not remove the difficulty. It moves it to an explicitly
  identified term that is zero for squares and averages to ≈ 0 for primes (§4.1).

## 4. Kill tests

Scripts and data: `es-scout-data/` (README there). All exact integer arithmetic; prime e ≡ 3 (mod 4) only in C2.

### 4.1 C2 [computed]

Programs `k4.c` (counts S, M\*, M0 = Σ τ(N)/(e − 1) for every prime e ≡ 3 (mod 4) up to T, both kinds), `analyse_k4.py`,
`analyse_more.py`; outputs `summary.txt`, `summary-calibration.txt`.

* **Squares:** 2,995 squares s² ∈ [10⁹, 2·10⁹), gcd(s, 210) = 1, at all 12 cut-offs T ≤ 103: S = 0 and M\* = 0
  everywhere (0 nonzero entries).
* **Unbiasedness:** 50,065 hard primes in [10⁹, 1.1·10⁹) (every third): E[S]/E[M\*] = 0.975–0.997 for T = 11…103,
  against E[S]/E[M0] ≈ 0.67–0.69.
* **Separation:** AUC of M\* for "S_T = 0" is 0.994–0.998 at every T, against 0.78–0.91 for M0.
* **Tail:** P(S = 0 | M\* in a bin) is close to exp(−M\*) for M\* ≤ 1 and **below** it beyond. Example, T = 11: bin (2, 3]
  observed 0.020 against Poisson 0.076; bin (3, 5] 0.0017 against 0.019; no failure with M\* > 6.0. Of the 688 failures
  at T = 11, 436 are pure R (M\* = 0) and 252 are subset failures. At T = 31 the split is 3 and 35.
* **Hardest primes:** for 1,077 primes < 10¹⁰ with e1 ≥ 39 and the 200 hardest, the median M\*₁₀₃ is 5.95 and 4.70,
  against 21.2 for random hard primes. The largest M\* at which S = 0 is 8.70 (6,329 failing cells). **Consistency:** 0
  contradictions with Brief 60's e1 (S > 0 below e1 never happens; S = 0 at T ≥ e1 only when e1 is composite, as
  expected since C2 uses prime e).
* **Drift with p:** the largest M\* among failures in samples of [10^d, 2·10^d) grows slowly: 3.7, 6.3, 5.5, 8.2 (largest over
  T ≤ 47), for d = 6…9, with the sample size growing from 2,149 to 41,090. Extreme-value drift and
  growth with log p cannot be separated at this size. P(S = 0 | M\* > 4) is at or below the Poisson value at every decade
  and cut-off (ratio 0 to 0.75).

**Verdict:** C2 is not killed. M\* is an unbiased main term with no false positives on squares, and its failures
stay in a Poisson-or-better tail. The kill criterion for the follow-up is in §5.

### 4.2 C1 [computed-bounded]

Program `k1.c` (Pollard rho factoring). For each hard p: q₀ = least prime non-residue; e_seed = least e ≡ 3 (mod 4),
e ≤ 20,000, with q₀ | N_T(e) and a divisor d ≡ −1 (mod e) of N_T(e) divisible by q₀.

* 2,003 hard primes in [10⁹, 1.1·10⁹): **22 (1.1%) have no seeded witness with e ≤ 20,000**; 122 need e > q₀². The
  no-seed rate rises with q₀: 1/970 at q₀ = 11, 3/535 at 13, 4/41 at 29, 2/8 at 37. Since 20,000 > 11^{4.1} and 13^{3.8},
  the failures at q₀ = 11, 13 refute "e ≤ q₀^A" for every A ≤ 3.8 outright.
* The 200 hardest primes < 10¹⁰: **33 (16.5%)** have none (5 of the 9 with q₀ = 43).
* Why [heuristic]: among e ≤ E only a 1/q₀ share have q₀ | N, so the seeded expectation is ≈ M\*/q₀. Seeding throws away
  the factor q₀ that the least non-residue was supposed to gain.

**Verdict: killed** in the form "a witness at e ≤ q₀^A built on q₀" for A ≤ 3.8, and the rising failure rate with q₀
leaves no reason to expect a larger fixed A to work. A Burgess
seed cannot replace the subset effect.

## 5. Ranked surviving routes and proposed follow-up briefs

1. **C2: the corrected main term (paper + computed).** *Scope:* (a) write and check the per-prime lower bound for
   M\*_E(p) at admissible e, unconditionally and under GRH, with explicit constants; (b) state the Err conjecture
   precisely, e.g. "S_E(p) = 0 ⇒ M\*_E(p) ≤ C" or "P(S = 0 | M\*) ≤ exp(−M\*)", including composite e (extra real
   characters) and a > 1; (c) test it on the hard primes to 10¹² (data-1e12) and on the 10,349 hardest < 10¹¹.
   *Deliverable:* `notes/es-mstar.md` plus data. *Kill criterion:* a hard prime with S_E = 0 and M\*_E ≥ 15, or
   P(S = 0 | M\* > 4) above Poisson at 10¹¹–10¹². In either case M\* does not capture the per-prime obstruction and the
   route closes.
2. **Lean: M\* vanishes on squares (Lean, optimality/).** *Scope:* for s odd, gcd(s, 210) = 1, prime e ≡ 3 (mod 4),
   e ∤ s: Σ_{d | N, e ∤ d} (d/e)_Jacobi = τ(N_e′) for N = (s² + e)/4 and (es² + 1)/4. Put it next to `square_wall`, so
   the filter says exactly which main term a proof may use. *Deliverable:* theorem plus audit entry. *Kill criterion:*
   none; this is a formalisation (time box only).
3. **C7: almost-all calibration via Ford's Poisson model (paper).** *Scope:* read Ford (IMRN 2025) and decide whether
   it gives #{p ≤ x : S_E(p) = 0} ≈ Σ_p Π_e(...) for E ≤ (log x)^C. *Deliverable:* a one-page assessment. *Kill
   criterion:* if Ford's model needs a fixed shift a (it does, as stated), with no uniformity in a up to (log x)^C, stop.
   Low priority: it cannot reach ES.

C1, C3, C4, C5 and C6 are closed as above. None of the literature items opens a new route.
