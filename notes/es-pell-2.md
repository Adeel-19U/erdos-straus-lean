# Per-prime existence objects as witness sources (Brief 120)

Branch `delegate/es-pell` (from `research-notes`). Data and scripts: `notes/es-pell-data/`. Labels as in RULES.md.
Nothing here proves anything about the conjecture.

**Verdict: kill, with a reason.** Every object that lives in the real quadratic field ℚ(√p) — the continued
fraction of √p (and of √p/2), the Pell solution of x² − p·y² = −1, the fundamental unit, the values p·y² − x² —
can only produce prime factors q with (q/p) = +1. CORE §2 shows those primes are exactly the ones that can never
create a witness (they all lie in the kernel of the Jacobi character mod e). So these objects pass the square test
(they see primality) but are blind to the only primes that matter. The data agree: 0 witnesses from CF primes in
9.5·10⁶ cases (control: 1.8·10⁶), and no excess anywhere else.

## 1. Literature [checked against abstracts; "as far as found"]

* No construction of Erdős–Straus solutions from continued fractions of √p, Pell solutions or units of ℚ(√p) was
  found.
* A. Ventas, arXiv 2605.04551 (May 2026, heuristic): "ceiling continued fractions" of the **rational** p/(4t), a
  Euclid-type algorithm; its "inner congruence" is a divisor condition of the Type I/II kind (CORE §1). Not a
  √p object.
* M. A. López, arXiv 2206.10319 and K. Bradford, arXiv 1906.00561, 2403.16047: reformulations of the solution set;
  no quadratic-field objects.
* Internal: `xi5-pell.md` (Brief 11) has Pell orbits, but they come from the ES equation itself (type B data),
  not from √p.

## 2. The theorem behind the kill [paper, elementary; computed check §3A]

**Lemma.** Let p ≡ 1 (mod 8) be prime, e ≡ 3 (mod 4), T ∈ {I, II}, N = N_T(e). For every prime q | N,
(q/e) = (q/p) (Jacobi symbol mod e, Kronecker for q = 2).

*Proof.* gcd(N, e) = 1 (es-zerosum Lemma 1). For odd q: from 4N = p + e or ep + 1 we get p ≡ −e or −e⁻¹ (mod q), so
(p/q) = (−e/q) = (−1/q)(e/q) = (q/e) by Jacobi reciprocity with e ≡ 3 (mod 4); and (p/q) = (q/p) as p ≡ 1 (mod 4).
For q = 2: 2 | N forces e ≡ 7 (mod 8), so (2/e) = 1 = (2/p). ∎ (CORE §2 states this for prime e.)

**Theorem 1.** If a·d | N and a + d ≡ 0 (mod e), then a·d has a prime factor q with (q/p) = −1, i.e. q inert in
ℚ(√p). *Proof:* (a/e) = (−d/e) = (−1/e)(d/e) = −(d/e), so (ad/e) = −1; apply the Lemma. ∎

**Corollary (what ℚ(√p) can see).** A prime q ∤ 2p divides some x² − p·y² with gcd(x, y) = 1 iff (p/q) = 1. So every
prime factor of the CF denominators Q_k of √p (p = P_k² + Q_{k−1}Q_k, Q_k < 2√p), of every |x² − p·y²| with coprime
x, y (convergents, Pell, units, norms of their powers), and of the CF data of √p/2, has (q/p) = +1. These primes are
neutral: they never change the sign (ad/e), so no witness can be built from them, and adding them to a non-witness
cannot help. The sign-carrying primes are exactly the inert primes of ℚ(√p), which no object of ℚ(√p) produces.

So the "they see primality" argument of the brief is right but irrelevant: they see primality through the split
primes, and Theorem 1 says the split primes are useless. (This is not a polynomial family, so Brief 110 does not
apply; it is killed one level earlier, by the quadratic character.)

## 3. Computation [computed]

All 179,468 hard primes < 10⁸ (Mordell's classes mod 840; the count matches CORE §10) and the 10,349 record holders of
`per-prime-data/extremes.tsv` (10⁹–10¹¹). Every e ≡ 3 (mod 4), 3 ≤ e ≤ 199, both kinds: 8,973,400 + 517,450 (p, e)
cases. Witness test: −1 ∈ R(N) mod e (es-zerosum §1; any a). Full output: `stats-1e8.txt`, `stats-extremes.txt`.
Pell (x, y) reduced mod 11·19·⋯·83 and Fermat (a, b) checked (x² − py² ≡ −1, a² + b² = p) on p < 3·10⁶: 0 errors.

**A. Witnesses from CF primes only** (the part of N built from primes dividing some Q_k of √p). Control: the same with
the Q-primes of another hard prime (matched size and smoothness).

| data | kind | witnesses | from CF primes | control |
|---|---|---|---|---|
| < 10⁸ | II | 2,602,247 | **0** | 873,353 |
| < 10⁸ | I | 2,101,194 | **0** | 850,218 |
| extremes | II | 127,262 | **0** | 50,856 |
| extremes | I | 115,440 | **0** | 52,105 |

Exactly as Theorem 1 predicts; the control shows the test has power.

**B. e chosen by the CF** (e | some Q_k, e = some Q_k, or e | some Q_k of √p/2), against a baseline matched on
(kind, e, p mod e): z between −0.05 and +0.42 for all six rows (< 10⁸, n up to 5.3·10⁶) and between −0.01 and +0.42 on
the extremes. Unmatched, CF-chosen e are **worse** for Type II (obs 1,064,795 vs 1,495,851 expected from e alone):
e | Q_k makes p a square mod e, i.e. selects non-admissible e (CORE §7). The CF adds nothing beyond p mod e.

**C. Non-factor features vs a witness at e** (G-test of independence within strata (e, p mod e), 20 permutations):
Pell point x/y mod e and Fermat ±a/b mod e (11 primes e ≤ 83), 8 | h(−4p) (Barrucand–Cohn: (−4)^{(p−1)/8} ≡ 1), period
of √p mod 4 (all 50 e). All |z| ≤ 2.23 on < 10⁸ (eight tests; the largest is negative) and ≤ 1.50 on the extremes.
No dependence.

**D. Hardness vs invariants** (least witness e, permutation within p mod 840). 8 | h(−4p), period mod 4: |z| < 2.3.
**Long period of √p** (above the median of period/√p): z = +43 (mean least e 4.83 vs 4.54) on < 10⁸, but z = +2.7 once
also stratified by the residue pattern (q/p), q = 11..43 (corr. of #residues with log(period/√p): +0.155). This is the
known mechanism, not a new one: a long period means a large regulator, hence large L(1, χ_p), hence many small q
with (q/p) = +1, which is what makes p hard (CORE §2; Brief 82). On the extremes (a selected set) the raw sign flips
(selection effect) and the stratified z is −1.8. A predictor of hardness, not a witness source.

## 4. Not done

* Gauss sums: the quadratic one is √p (no information); the quartic Jacobi sum is a + bi with a² + b² = p, tested as
  the Fermat feature (§3C). Objects of ℚ(√−p) (forms of discriminant −4p, h(−4p) beyond 8 | h) can see inert primes of
  ℚ(√p) and are not covered by Theorem 1; only the 8 | h(−4p) bit was tested. Brief 110's Theorem A already kills
  polynomial witness families over representations by the definite form x² + p·y².
* The test of the brief's (3) (finding the identity behind an excess) was not needed: there was no excess.

## 5. How to check

`gcc -O3 -o pell pell.c -lm; ./pell range 100000000 0 2 > r0.txt & ./pell range 100000000 1 2 > r1.txt;`
`python3 analyse.py r0.txt r1.txt` (≈ 6 min for the run on 2 cores, ≈ 15 min for the analysis).
Extremes: `./pell file extremes-p.txt 0 1 > x.txt; python3 analyse.py x.txt` (per-prime output kept as
`per-prime-extremes.txt.gz`; the < 10⁸ output, 26 MB compressed, is not committed).
