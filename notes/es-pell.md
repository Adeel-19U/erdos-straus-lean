# Per-prime existence objects as witness sources (Brief 120)

Branch `delegate/es-pell` (from `research-notes`). Data and scripts: `notes/es-pell-data/`.
Labels as in RULES.md. Nothing here proves anything about the conjecture.

**Verdict: kill, on both counts of the kill criterion.**

* Every *divisor* these objects produce is useless as a witness divisor, by a two-line proof
  (Proposition 1): the objects come from the real quadratic field ℚ(√p), so their prime factors split in
  ℚ(√p). That makes them residues mod p, and a witness needs a factor that is a non-residue mod p (CORE §2).
* Used to choose the modulus e, the objects do no better than a matched random e. Seven e-selection rules
  were tested on 6,000 hard p < 10⁸ and 297 record primes; none beats its control once e's local structure
  is matched (§3). The one apparent excess came from local congruence constraints on e, not from an identity.

The reason is structural. Everything ℚ(√p) offers (norms, units, continued fractions, Fermat's a² + b²,
which is the norm form of ℚ(i) and gives split primes of ℚ(√p) too) sees a prime ℓ only through its
splitting behaviour (p/ℓ) = (ℓ/p). That is the information that *makes* p hard: many small residues
(CORE §2). Witnesses come from the factorisation of the shifted numbers (p + e)/4 and (ep + 1)/4, and
nothing attached to ℚ(√p) carries information about those.

## 1. Literature [paper; searched 13 Dec 2026, not exhaustive]

No construction of Erdős–Straus solutions from continued fractions of √p, Pell solutions, units of
ℚ(√p) or class numbers was found. What exists uses **rational** continued fractions, which are
Euclid's algorithm on 4/p or p/(4t) and carry nothing beyond divisor conditions:

* arXiv 2003.01237 ("A remark on a conjecture of Erdős and Straus"): continued fraction of 4/p itself,
  [0; (p−1)/4, 4] for p ≡ 1 (mod 4). Trivial.
* A. Ventas, arXiv 2605.04551 (2026): "ceiling" continued fractions of p/(4t). A three-term expansion gives a
  solution, and its Theorem 2.4 is the familiar divisor condition (a divisor d ≡ 3 mod 4 of p + i with
  4i | p + d). Finiteness of counterexamples is stated as heuristic (Borel–Cantelli on a model).
* M. N. Bleicher, J. Number Theory 4 (1972) 342–382; D. Eppstein's survey pages: continued-fraction and
  Farey methods for Egyptian fractions of rationals. These are generic and do not control the number of terms.
* K. Bradford, arXiv 2107.05400: Pythagorean triples and Bézout coefficients **derived from** a solution
  (reformulation, no p = a² + b²). M. Chamberland, Integers 26 (2026) A42: Type II ⟺ p = qr − 4s₁s₂ with
  q ≡ 3 (mod 4), s₁, s₂ | (q + 1)/4 (that is (H_e) again); no quadratic-field objects.
* Salez (arXiv 1406.6307) mentions Pell's equation only as an analogy.

## 2. Divisor sources are impossible [paper, complete; computed check]

**Proposition 1.** Let p ≡ 1 (mod 8) be prime, T ∈ {I, II}, e ≡ 3 (mod 4) (prime or not), and a·d | N_T(e)
with a + d ≡ 0 (mod e). Then a·d has a prime factor q with (q/p) = −1.

*Proof.* gcd(ad, e) = 1 (es-zerosum Lemma 1). a ≡ −d gives the Jacobi symbol (ad/e) = (−d²/e) = (−1/e) = −1,
so some prime q | ad has (q/e) = −1. For odd q | N_T(e), p ≡ −e or −e⁻¹ (mod q), so (q/p) = (p/q) = (−e/q) = (q/e)
(Jacobi reciprocity, e ≡ 3 mod 4; CORE §7). For q = 2 both sides are +1. So (q/p) = −1. ∎

**Corollary.** No witness has a·d built only from prime factors of:
* any value x² − p·y² with gcd(x, y) = 1, which covers every Q-value of the continued fractions of √p, √p/2 and
  (1 + √p)/2 (Q/2), the norm of the fundamental unit and its convergents (q | x² − py², q ∤ y ⇒ p ≡ (x/y)² mod q);
* x in x² + 1 = p·y² (p·y² ≡ 1 mod q);
* a or b in p = a² + b² (p ≡ b² mod q).

Not covered: prime factors of y in x² + 1 = py² (they are ≡ 1 mod 4, with (p/q) free) and of a ± b
((p/q) = (2/q)). These carry no information about N_T(e) (§3 tests them indirectly through D2 and F).

Check [computed]: on 3,000 random hard p < 10⁸, every pair a·d dividing a Q-value of CF(√p), with every
e ≡ 3 (mod 4) dividing a + d: 493,525,831 (a, d, e) tested, **0** with a·d | N_II(e) or N_I(e).
Every candidate e from oracles A, A2, B, C, D1 had all prime factors split in ℚ(√p) (column split% = 100).

## 3. The objects as modulus selectors [computed]

Oracles (`pell.c`), each proposing moduli e ≡ 3 (mod 4):
A: Q-values of CF(√p) over one period; A2: their divisors; B: Q-values of CF(√p/2) = |4x² − py²|;
C: Q-values of CF((1 + √p)/2), halved; D1: e ≤ 2000 with e | x, where (x, y) is the fundamental solution of
x² − py² = −1 (computed mod e from the partial quotients); D2: e | x ± y; D3: x ≡ ±1 (mod e);
F: a, b, a + b, |a − b| from p = a² + b², and their divisors.

Witness test: −1 ∈ R(N_T(e)) mod e (es-zerosum §1), any a. It reproduces the least Type II and Type I e of
all 10,349 primes in `per-prime-data/extremes.tsv`, with 0 mismatches. Up to 40–60 candidates per oracle per
prime (random subset).

**Control.** Four random e′ for the same p, drawn from the stratum of e: same e mod 8, same primality,
same Jacobi (p/e′), same "all prime factors split" flag, and (final version) the same gcd(e′, 15015) and
ω(e′); e′ lies in a window symmetric about e, |e′ − e| ≤ max(0.15e, 24). Two earlier controls failed, and
both failures are instructive:
* A window [e/1.5, 1.5e] averages above e. Hit rates fall roughly like 1/e, so this control
  was ≈ 2.7% low and produced spurious "excesses" in A and D3 for kind I.
* Without matching gcd(e, 15015), D3 showed +0.0084 [+0.0039, +0.0134] for kind I, all of it on composite e
  (hit 0.124 vs control 0.096). The cause is local: hard p ≡ 1 (mod 3) forces 3 | x in x² + 1 = py²
  (x² + 1 ≡ y² mod 3), so D3's e never contain 3, while the control's composites often do. Similar
  constraints hold at 5 and 7 (p is a square mod 840). This is a congruence artefact, not an identity.

Results, 3,000 random hard p < 10⁸ (`sample-1e8.txt`, seed 120; A–C and F with the symmetric window;
`stats-1e8.txt`). Excess = mean(hit − control), 95% bootstrap interval over primes:

| oracle | cands | split % | hit II | ctrl II | excess II | hit I | ctrl I | excess I |
|---|---|---|---|---|---|---|---|---|
| A | 119,145 | 100 | 0.014 | 0.014 | +0.0002 [−0.0003, +0.0007] | 0.028 | 0.028 | −0.0002 [−0.0011, +0.0007] |
| A2 | 119,897 | 100 | 0.019 | 0.019 | +0.0001 [−0.0005, +0.0007] | 0.033 | 0.034 | −0.0005 [−0.0014, +0.0004] |
| B | 119,651 | 100 | 0.008 | 0.008 | +0.0001 [−0.0003, +0.0005] | 0.017 | 0.017 | −0.0001 [−0.0008, +0.0006] |
| C | 118,206 | 100 | 0.026 | 0.026 | +0.0000 [−0.0007, +0.0008] | 0.045 | 0.045 | −0.0001 [−0.0010, +0.0010] |
| F | 26,483 | 83 | 0.237 | 0.238 | −0.0008 [−0.0029, +0.0018] | 0.247 | 0.246 | +0.0001 [−0.0028, +0.0024] |

D oracles with the final control on two disjoint samples (`out-D-s1.txt`: the 3,000 primes of `sample-1e8.txt` plus 4 of the second;
`out-D-s2.txt`: the remaining 2,996 of `sample2-1e8.txt`, seed 1201, disjoint from the first):

| oracle | sample | cands | excess II | excess I |
|---|---|---|---|---|
| D1 | 1 | 14,415 | +0.0007 [−0.0006, +0.0020] | −0.0001 [−0.0017, +0.0017] |
| D1 | 2 | 14,843 | +0.0008 [−0.0006, +0.0023] | −0.0005 [−0.0020, +0.0012] |
| D2 | 1 | 5,023 | +0.0004 [−0.0045, +0.0059] | −0.0024 [−0.0073, +0.0029] |
| D2 | 2 | 4,991 | −0.0042 [−0.0097, +0.0018] | −0.0039 [−0.0099, +0.0012] |
| D3 | 1 | 6,974 | −0.0054 [−0.0099, −0.0013] | −0.0000 [−0.0037, +0.0034] |
| D3 | 2 | 7,066 | −0.0020 [−0.0063, +0.0016] | −0.0014 [−0.0055, +0.0022] |

No positive excess survives (the one interval excluding 0 is negative and does not replicate).
The large gap between all-split e (hit ≈ 0.03–0.05 at the e ≈ √p sizes of A–C) and the rest is the
size of e and the (p/e) stratum, and it is matched in the control.

Record primes (297 primes of `extremes.tsv`, 10⁹–10¹¹, least witness e ≥ 43; `extremes-hard.txt`,
final control, up to 30 candidates per oracle, D with e ≤ 500): see `stats-extremes.txt`.
No excess for any oracle or kind. Hit rates are far lower (A–C: 0.001–0.005, with e ≈ √p ≈ 10⁵), and every interval
contains 0 except A kind II, −0.0006 [−0.0011, −0.0001], which is negative. The D and F oracles give +0.0007 to +0.0065
with intervals of ±0.002–0.02 around 0.

## 4. Why no identity is to be expected [paper, heuristic part marked]

* Divisors: Proposition 1, for every object whose prime factors split in ℚ(√p).
* Moduli: a rule "e is chosen by a condition on (unit, CF, a, b) mod e" depends on p only through p mod e and
  the reduction of the unit (or of a, b) mod e. Whether e works depends on the factorisation of
  (p + e)/4 or (ep + 1)/4, an object about the shifted prime that ℚ(√p) does not see. [heuristic; supported
  by the nulls above]. A rule that did correlate would come from a congruence identity between a, b, x, y and
  p mod e. Over a fixed e that is a polynomial (residue-class) family, so the Lean square wall
  (`no_poly_of_unit_square`) and Brief 110's Theorem A apply.
* Gauss sums carry nothing per prime (g² = p). Class numbers h(−4p) were not tested (time). For the same
  reason they only see (·/p)-type information, and Brief 110 found no dependence of the e that works
  on invariants visible to definite forms.

## Files

`pell.c` (oracles, witness test, control; `./pell maxc seed emax_pell [D|check]`), `hard.c` (hard primes
< N), `analyse.py`, `sample-1e8.txt`, `sample2-1e8.txt`, `extremes-hard.txt`, outputs `out-*.txt`, `stats-*.txt`.
