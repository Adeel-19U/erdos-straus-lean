# Descent from a minimal counterexample? (Brief 112)

Branch `delegate/es-descent` (from `research-notes`). Exploratory. Nothing here proves the conjecture or any
new case of it. Labels: **[paper]** argument written here, not in Lean; **[computed]** exhaustive on the stated
sample; **[heuristic]** not a proof.

## 0. Verdict

**Descent through the prime factors of the failing shifted numbers is not viable.**

* **Test (1) is null against a matched baseline [computed].** The factors q of N_T(e) at the e that fail for a hard
  prime p are no harder than matched control factors. This holds for the Mordell-class rate, for the least e,
  for the least ab relative to size, and for correlation with the hardness of p. The tests used 17,374 hard
  primes: 3,000 random ones in [10⁸, 10⁹], all 10,349 extremes of 10⁹–10¹¹, 4,000 sampled extremes of 10¹¹–10¹²,
  and the 25 records. That gives 209,739 (p, T, e, q) records with 95% cluster-bootstrap error bars.
* **There is no transfer lemma beyond p's own witnesses [paper + computed].** Knowing that q has a witness pins
  down only the class of p modulo M = 4k·m_q. "q has that witness ⇒ p is solvable" holds for the whole class
  exactly when p already has a witness whose modulus divides M. So the lift carries no information about q
  beyond the size of m_q (§3). In the data the lift almost never applies. It applies in 0.1% of records for the
  extremes and 0 of 640 for the records. A control that uses a random prime's witness modulus does about as
  well: 0.05% for the extremes. Every hit checked is one of p's own witnesses.
* **Why [paper + heuristic].** By reciprocity, the only thing the failure of p at e imposes on q is a
  Chebotarev condition: (−e/q) = 1, i.e. q splits in Q(√−e) (CORE §7). Hardness of q is a property of
  (q + e′)/4 and (e′q + 1)/4 for small e′. Those are other numbers, unconstrained by p ≡ −e (mod q). At e = 3
  and 7 the splitting condition coincides with Mordell's conditions mod 3 and 7. That is the only coupling, and
  the matched baseline removes it exactly. Hardness does not move along p ↦ q, and solvability of q says nothing
  about p.

## 1. Set-up

* p: a prime in Mordell's six classes mod 840.
* Witness at e, Type II: ab | N_II(e) = (p + e)/4 and e | a + b.
* Witness at e, Type I: ab | N_I(e) = (ep + 1)/4 and e | a + b.
* These are `least_witness.c`'s conventions, with any a, b; e runs over e ≡ −p (mod 4).
* e_T(p): the least e of kind T. A pair (T, e) with e < e_T(p) is *failing*.
* For each failing (T, e) and each prime q | N_T(e) with q ∤ 2e, we record the hardness of q:
  * Mordell class of q mod 840;
  * e₁(q) = least e of either kind (so e₁ = 1 for q ≡ 3 mod 4);
  * for Mordell q, Pmin(q) = least ab.
* For Type II, q ≤ (p + e)/4 < p. For Type I, 1% of the q exceed p.

**Matched baseline.** It keeps the per-factor constraint and the size distribution.

* **A:** take a random prime p′ in **the same class mod 840** as p, within ±2% of p. Use the same (T, e), and
  take the factors q′ of N_T(e)(p′) with (q′/p′) = 1.
  * Every q from a failing e satisfies (q/p) = 1 in 98% (random sample) and 95% (extremes) of cases.
  * The baseline is further split by whether e also fails for p′. **"A-fails" is the fair comparison.** At
    e = 3, failing forces every factor ≡ 1 (mod 3), which is one of Mordell's conditions.
  * The unsplit baseline A is *not* fair: its Mordell rate is 0.021, against 0.028 for A-fails and 0.011 for
    the A records where e works for p′.
* **B:** the same with p′ ≡ 1 (mod 24) outside Mordell's classes.

## 2. Test (1) [computed]

Raw tables are in `es-descent-data/stats.txt` (a fresh bootstrap; its intervals differ from those quoted here in the last digit). Main numbers, with 95% bootstrap intervals clustered on p:

**(a) Mordell-class rate of q.** Excess = observed − expected, where the expected rate is A-fails at the same
(T, e).

| sample | F (q QR mod p) | expected (A-fails, same T, e) | excess |
|---|---|---|---|
| random hard p, 10⁸–10⁹ | 0.0293 | 0.0322 | −0.0029 [−0.0058, +0.0005] |
| extremes 10⁹–10¹¹ | 0.0269 | 0.0278 | −0.0008 [−0.0017, +0.0001] |
| extremes 10¹¹–10¹² | 0.0274 | 0.0302 | −0.0029 [−0.0043, −0.0013] |
| records (25 p) | 0.023 [0.011, 0.038] | (A, all: 0.015) | — |

There is no excess. The per-(T, e) excesses are scattered on both sides of 0 (largest |excess| ≈ 0.01, at
Type I e = 7 and e = 19).

**(b) Least e and least ab of Mordell-class q, by size of q.** In every size bin (log₁₀ q in [0, 6), [6, 8),
[8, 10), [10, 13)) the following agree between F, A and B within the error bars:

* mean e₁(q), e.g. 4.24 ± 0.15 vs 4.26 ± 0.25 vs 4.12 ± 0.28 for extremes with q in [10⁸, 10¹⁰);
* P[e₁(q) ≥ 11];
* Pmin(q)/log³ q, e.g. 0.0045 in all three.

For all q ≡ 1 (mod 4), P[e₁ ≥ 11] is 0.0057 (F), 0.0049 (A) and 0.0058 (B) for the extremes of 10⁹–10¹¹.

**(c) Hardness of p vs hardness of its q.** Per-p Spearman correlations look positive. For example, e₁(p)
against the per-p mean of (mord − expected) gives +0.33 [0.31, 0.34] for the extremes. **The same statistic
for the A-fails control is +0.27 [0.25, 0.28].** There p′ is unrelated to p's factors, so this is a
small-count rank artefact: a per-p mean of a rare binary event, over a number of records that grows with e₁(p).

The artefact-free version is the *pooled* excess Mordell rate by bins of the hardness of p:

* e₁(p) ≥ 40: −0.0015 [−0.0039, +0.0005] (10⁹–10¹¹) and +0.0041 [−0.0046, +0.0127] (10¹¹–10¹²).
* No trend across the bins of e₁(p) or Pmin(p).

The only systematic effect is in n₂(p), and it goes the **wrong way** for a descent:

* p with n₂ ≥ 30 have slightly *fewer* Mordell q: −0.003 to −0.006, with A-fails −0.002 to 0.000.
* p with n₂ < 14 have slightly more: +0.016, with A-fails +0.010 and −0.001.

**Kill criterion met:** no excess over the matched baseline.

## 3. Transfer lemma (2)

**Observation [paper].** A witOK witness of either kind is a congruence condition on n:

* Type II (a, b, e): n ≡ −e (mod 4ab).
* Type I (a, b, c): n(a + b) + c ≡ 0 (mod 4abc).

Let q have a witness with modulus m_q, so q ≡ r (mod m_q), and let k = N_T(e)/q. Then:

* Type II: p = 4qk − e ⇒ p ≡ 4kr − e (mod 4k·m_q).
* Type I: ep = 4qk − 1 ⇒ p is determined mod M = 4k·m_q / gcd(e, 4k·m_q).

So a lemma "p = 4qk − e (or ep + 1 = 4qk) and q has a witness of shape S ⇒ 4/p is solvable", valid for all
such q, is a statement about one residue class mod M. Every witness condition with modulus dividing M is
constant on that class. Hence:

> the lemma holds (with witnesses) ⟺ p has a witOK witness whose modulus divides M.

(The "⇐" direction is immediate. The "⇒" direction holds because p is in the class.) So **the only thing q
contributes is the modulus m_q.** Whether q is solvable does not enter. This is a polynomial-family statement
for p's own class, the Mordell/Schinzel kind that is known to fail on the square classes. A descent would need
the converse: "p unsolvable ⇒ some q | N_T(e), q < p, unsolvable in a shape S that is inherited". Here p
unsolvable means p has no witness at any modulus, so every lift fails for every shape. That gives no constraint
on q at all, and the inheritance step has nothing to work with.

**Further [paper].** For q > e₁(p)², a prime q divides at most one of the failing N_T(e). Two shifts of the
same kind would need q | e − e′, and one of each kind would need q | ee′ − 1. So the candidates q at different
e are disjoint, and there is no common q to recurse on.

**Computed (lift test, all 209,739 records).** Here m_q is the least-modulus witness of q at e₁(q), and the
control uses the modulus from a random prime of q's size.

| sample | lift | control |
|---|---|---|
| random 10⁸–10⁹ | 0.90% [0.76, 1.09] | 0.72% |
| extremes 10⁹–10¹¹ | 0.10% | 0.05% |
| extremes 10¹¹–10¹² | 0.11% | 0.05% |
| records | 0 / 640 | 2 / 640 |

The hits are p's own larger witnesses whose modulus happens to divide M. For example, p = 1,753,898,689 at
e = 11 lifts via (1, 1775, 111): p's own witness at e = 111, modulus 7,100. Ten records (5 hits, 5 misses) were
re-checked by an independent Python implementation and agree. No small shape transfers.

## 4. Network / flow remark (not part of the brief)

Neither (1) nor (2) suggests anything for the formulation as three resistors in parallel with resistance n/4.
In that language, a descent would be a series/parallel reduction of a network for n/4 to one for q/4 with
q | n + e. The obstruction above is the same there: the reduction preserves only the class of n modulo the
network's "conductance denominators" (the modulus M). The flow picture adds no arithmetic constraint linking
the solvability of n to that of q.

## 5. Files

* `scripts/analysis/es_descent.c`: data. It reads primes on stdin and writes P/F/A/B lines, as documented in
  its header. Every witness it uses comes from the divisor enumeration; the lift is a separate exact check.
* `scripts/analysis/es_descent_stats.py`: statistics (`report`, `matched`, `pooled_by_hardness`).
* `es-descent-data/`:
  * the samples (`sample-*.txt`; seed 112);
  * the raw outputs for the random sample and the records (`rand.txt.gz`, `rec_out.txt.gz`; seeds 1 and 3). The
    extremes outputs (seeds 2 and 4, 14 MB) are not committed. Regenerate them in about 13 s with
    `es_descent 2 < extremes-list` and `es_descent 4 < sample-1e11-1e12.txt`, where extremes-list is column 1 of
    `per-prime-data/extremes.tsv`;
  * `stats.txt`.
* Reproduce with: `gcc -O3 -march=native -o es_descent es_descent.c -lm`, then `es_descent 2 < primes`, then
  the stats functions. The whole run takes about 15 s of C plus about 4 min of Python.
