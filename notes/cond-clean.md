# A clean conditional theorem? Splitting (H_e) into a GRH part and a prime-factor part (Brief 85)

Branches: Lean `delegate/cond-clean` (from `main`, `optimality/Optimality/CondClean.lean`); this note
`delegate/cond-clean-notes` (from `research-notes`). Labels: **Lean**, **paper**, **lit** (quoted theorem),
**computed**, **heuristic**, **sketch**.

Notation as in `CondClean.lean`. p is a hard prime (p mod 840 ∈ {1, 121, 169, 289, 361, 529}; so p ≡ 1 (mod 24)
and 2, 3, 5, 7 are residues mod p). For a bound B:

* e is **admissible** for p: e prime, e ≡ 3 (mod 4), e ≤ B(p), (p/e) = −1.
* **HypE B**: every hard p has an admissible e.
* **HypQ B** (the brief's form): for every hard p, *every* admissible e has a prime factor q ≡ −1 (mod e) of (p + e)/4.
* **HypEQ B**: every hard p has an admissible e with such a prime factor (one existential).
* **HypED B**: the same with a *divisor* d ≡ −1 (mod e) of (p + e)/4 in place of a prime factor. This is (H_e)
  restricted to kind II, prime e and (p/e) = −1.

## 0. Answer

| statement | status |
|---|---|
| HypEQ B ⇒ HypED B ⇒ HypHe B ⇒ ES, every B | **Lean** (`conjecture_of_hypEQ`, `conjecture_of_hypED`) |
| HypE B ∧ HypQ B ⇒ ES; HypEQ ⟺ HypE + HypQ along one chosen e per prime | **Lean** (`conjecture_of_hypE_hypQ`, `hypEQ_iff_select`) |
| **HypE B ∧ HypQ B is false for every B** (also with divisors) | **Lean** (`not_hypE_and_hypQ`, `not_hypE_and_allD`): p = 1201, e = 11, (1201 + 11)/4 = 3·101 |
| GRH ⇒ HypE(B) with B(p) = max(10⁹, (3 log 4p + 15 + 2.5 (log log 4p)²)²) ~ 9 log² p, for p ≥ 5000 | **lit** (Lamzouri–Li–Soundararajan, Thm 1.4) + **paper** (§1) |
| least admissible e over all hard p < 10¹⁰ | **computed**: max 199 (p = 7,698,983,209); log² p ≈ 518 there |
| no e makes HypQ automatic for hard p | **paper** (§2.1): e = 3 would be, but (p/3) = (p/7) = 1, so every admissible e ≥ 11 |
| least admissible e works (prime factor): 14.85% of the 14,215,707 hard p < 10¹⁰; (divisor): 68.2% | **computed** |
| no admissible e ≤ 10⁵ works (prime factor): 56% of hard p near 10⁸, 50% near 10¹² | **computed** (samples, §3) |
| **HypEQ B is false for every B (even B(p) = p), for infinitely many p** | **heuristic** (§2.3): failure rate ≈ exp(−(log log p − log log 11)²/8), which matches the data to within 0.06 and is ≫ (log p)^{−A} |
| a standard conjecture implying HypEQ or HypED | **none known**; the standard equidistribution heuristics *predict* HypEQ fails (§2.4) |

So the split is formally clean (Lean), and the GRH half is fine, but it puts **all** the content into the second
half, and the prime-factor version of that half is, by the data and the standard heuristic, false. The usable
hypothesis is HypED (divisors), which is (H_e) restricted to kind II; it is not more "standard" than (H_e), and in
the data it needs e up to 7.5·10⁴ for some p near 10⁹ (kind II alone, (p/e) = −1 alone), against e₁ ≤ 143 for (H_e).
**Verdict: the brief's target statement does not exist in this form. The honest clean theorem is
"GRH ∧ (for every hard p some admissible e has a divisor ≡ −1 of (p + e)/4) ⇒ ES", and GRH does no work in it.**

## 1. What GRH gives for HypE [lit + paper]

Fix a hard p and q = 4p. In G = (ℤ/4pℤ)^× let H = {n : n ≡ 1 (mod 4), (n/p) = 1} = ker χ₄ ∩ ker χ_p (χ₄ the
non-principal character mod 4, χ_p the Legendre symbol). The two characters are independent, so [G : H] = 4. The
coset C = {χ₄ = −1, χ_p = −1} consists of n ≡ 3 (mod 4) with (n/p) = −1. For a prime e ∈ C,
(p/e) = (e/p) = −1 by reciprocity (p ≡ 1 mod 4). So **e is admissible iff e is a prime in C** (and e ≤ B(p)).

**Theorem (Lamzouri–Li–Soundararajan, Thm 1.4) [lit].** Assume GRH. Let q ≥ 20000, H ≤ (ℤ/qℤ)^× of index h > 1,
and ℓ the least prime in a coset aH. Then ℓ ≤ 10⁹ or ℓ ≤ ((h − 1) log q + 3(h + 1) + (5/2)(log log q)²)².
(Y. Lamzouri, X. Li, K. Soundararajan, *Conditional bounds for the least quadratic non-residue and related
problems*, Math. Comp. 84 (2015), 2391–2412; arXiv:1309.3595, Theorem 1.4. I read the statement from arXiv v3;
the exceptional constant "10⁹" is from the HTML rendering and should be checked against the journal before it is
quoted.)

**Corollary [paper].** Under GRH, for every hard p ≥ 5000 (so q = 4p ≥ 20000) the least admissible e satisfies
e ≤ max(10⁹, (3 log 4p + 15 + 2.5 (log log 4p)²)²) = (9 + o(1)) log² p. Hence **GRH ⇒ HypE(B)** for that B
(hard p < 5000 are covered by the computation in §3), and for every ε > 0, GRH ⇒ HypE((9 + ε) log² p) for p large.
Simpler classical form: Ankeny (1952) gives O(log² q) for the least prime outside a proper subgroup; the coset version
with explicit constants is LLS Theorem 1.4 (for comparison, LLS Cor. 1.1: n₂(p) ≤ (log p)² under GRH).

Unconditionally only a power of p is known for the least prime in C (Linnik-type bounds); a log-power bound is the
same kind of open problem as n₂(p) ≤ (log p)^C. Data: the least admissible e is ≤ 199 for every hard p < 10¹⁰
(histogram: 11–15: 50.0%, 16–31: 43.8%, 32–63: 5.5%, 64–127: 0.75%, 128–199: 618 primes) [computed].

## 2. Analysis of the second half

### 2.1 What reciprocity forces, and why it is not enough [paper]

Lemma 1 of Brief 82 (`he-records.md`): for p ≡ 1 (mod 8), e ≡ 3 (mod 4) and a prime q | N = (p + e)/4,
(q/e) = (q/p). Parity: (N/p) = (p/e). So for admissible e, (N/p) = −1 and **N has an odd number (with multiplicity)
of prime factors q with (q/e) = −1**, i.e. in the non-residue coset mod e. HypQ asks that one of them lie in the
single class −1.

* e = 3: the non-residue coset is {2} = {−1}, so it would be automatic. But hard p ≡ 1 (mod 3), so (p/3) = 1 and
  e = 3 is **never admissible**. Likewise (p/7) = 1 (p is a square mod 840). So every admissible e is ≥ 11
  (`adm_1201_ge` is the instance p = 1201 in Lean).
* e ≥ 11 prime: the non-residue coset has (e − 1)/2 ≥ 5 classes, and nothing in the parity argument selects −1. If
  N = s·r with s built from residues mod p and r prime (the typical shape in Brief 82, 68% + 30% of failures), r is a
  non-residue mod e in an arbitrary non-residue class; it is ≡ −1 with conditional probability 2/(e − 1).
* There is no "−1 is the only non-residue class up to squares" phenomenon for prime e: up to squares there is exactly
  one non-residue class for every prime e ≡ 3 (mod 4), and that class contains −1. The point is that HypQ asks for a
  prime factor *in the class −1 itself*, not up to squares. A divisor (HypED) can reach −1 from other non-residue
  classes by multiplying with residues; a single prime factor cannot.

So **no admissible e makes HypQ automatic** [paper].

### 2.2 The two-quantifier form is inconsistent [Lean]

p = 1201 is hard (1201 mod 840 = 361). (1201/3) = (1201/7) = 1, (1201/11) = −1, and (1201 + 11)/4 = 303 = 3·101 with
divisors 1, 3, 101, 303 ≡ 1, 3, 2, 6 (mod 11): none ≡ −1. HypE B forces B(1201) ≥ 11, and then HypQ B (even its
divisor form) fails at (1201, 11). Hence `not_hypE_and_hypQ`, `not_hypE_and_allD`: **¬(HypE B ∧ HypQ B) for every B**.
In the data, only 14.85% of hard p < 10¹⁰ are good at their least admissible e, and a typical p has many bad
admissible e, so no reasonable "for all e" statement survives. The meaningful form is the existential HypEQ
(`hypEQ_iff_select`: it is HypE + HypQ along a choice of one e per prime).

### 2.3 Is HypEQ plausible? [heuristic, checked against data]

Model N = (p + e)/4 as a random integer of size p/4 whose prime factors q ≡ −1 (mod e) occur independently with
probability ≈ 1/q (Kubilius model). Then P(no prime factor ≡ −1 mod e) ≈ exp(−Σ_{q ≡ −1 (e), e < q ≤ N} 1/q)
≈ exp(−(log log N − log log e)/(e − 1)). Admissible e have relative density 1/4 among primes (e ≡ 3 mod 4 and
(p/e) = −1 independent), so treating different e as independent,

  P(no admissible e ≤ B works) ≈ exp(−¼ Σ_{e ≤ B prime} (log log N − log log e)/e)
                              ≈ exp(−¼ ∫_{u₀}^{u₁} (L − u) du),  L = log log N, u₀ = log log 11, u₁ = log log B.

The integral is largest at B = N (larger e cannot have a prime factor ≡ −1 in N < e anyway): then the failure rate
is ≈ **exp(−(L − u₀)²/8)**. Comparison with the samples (B = 10⁵, so u₁ = log log 10⁵):

| p near | predicted failure (B = 10⁵) | observed | B = ∞ prediction |
|---|---|---|---|
| 10⁸ | 0.63 | 0.565 | 0.62 |
| 10⁹ | 0.60 | 0.543 | 0.58 |
| 10¹⁰ | 0.57 | 0.515 | 0.55 |
| 10¹¹ | 0.55 | 0.504 | 0.52 |
| 10¹² | 0.53 | 0.499 | 0.49 |

The model is ~0.05 high at every scale and has the right slope. Its prediction for the count of hard p ≤ x with no
good admissible e is ≈ (x/(32 log x))·exp(−(log log x)²/8) → ∞, since exp(−(log log x)²/8) ≫ (log x)^{−A}
for every A. **So HypEQ B should fail for infinitely many p for every B, even B(p) = p [heuristic].** Compare
Brief 77's almost-all bound (all e, both kinds, divisors): exponent 0.648·C·(log log x)² for e ≤ (log x)^C; here the
restriction to kind II, prime e with (p/e) = −1 and a prime factor cuts the sieve dimension by a factor ≈ 4 and
makes the exceptional set infinite.

Under Schinzel's H one can presumably make this unconditional-in-H for each fixed E: choose p = Qt + c with c fixed
modulo 840 and modulo every admissible e ≤ E so that p ≢ −4 (mod e), and require (p + e)/4 prime for each admissible
e ≤ E; a prime N = (p + e)/4 is good iff N ≡ −1 (mod e) iff p ≡ −4 (mod e). That gives infinitely many hard p
violating HypEQ(E) [sketch; the no-fixed-divisor check is as in Brief 33's `forms_admissible`, not redone here].

### 2.4 Standard conjectures [paper]

* Equidistribution of prime factors of shifted primes in residue classes (Erdős–Kac/Halberstam-type laws in
  progressions; Elliott-type results on prime factors of p + a): these give, for fixed e, that the number of prime
  factors q ≡ −1 (mod e) of p + e is ~ Poisson with mean (log log p)/(e − 1). That is the model of §2.3, so these
  conjectures **predict failures**, not HypEQ.
* Chowla/Elliott-type (multiplicative functions along shifted primes): the condition "some prime factor in a
  class" is not a multiplicative-function sum condition at a single shift, and the needed statement is per prime p,
  not on average. Nothing in this family implies HypEQ or HypED.
* For HypED (divisors) the heuristic is different: N has ≈ 2^{ω(N)} ≈ (log N)^{log 2} divisors, spread over
  (ℤ/e)^×, so a divisor ≡ −1 is expected while e ≲ (log p)^{log 2}·(something); with the constraint to kind II and
  (p/e) = −1 this is the same mechanism as Brief 66's model for e₁ (exponent 2 log 2 for two kinds). No standard
  conjecture implies it; it is (H_e) in a restricted form.

## 3. Computation [computed]

`scripts/analysis/cond_clean.c` (this branch): segmented sieve of hard primes; for each p the admissible e in
increasing order (Euler's criterion), N = (p + e)/4 factored completely (trial division to N^{1/3}, then
Miller–Rabin + Pollard rho on the ≤ 2-prime cofactor). Modes: `least` (test only the least admissible e), default
(search admissible e ≤ 10⁵ for a good one), `… div` (good = some divisor ≡ −1, by enumerating divisors mod e).
Checked against an independent Python script (trial-division factorisation) on all hard p < 3·10⁶ (prime-factor mode,
1,500 primes; the 7 differences are exactly the p whose least good e exceeds the script's 3,000 limit) and on all hard
p < 3·10⁵ (divisor mode, 765 primes, 0 differences).

**Full range, hard p < 10¹⁰ (14,215,707 primes; `least` mode, ~1.5 min on 2 cores):**

| quantity | value |
|---|---|
| max least admissible e | 199 (p = 7,698,983,209) |
| least admissible e has a prime factor ≡ −1 | 2,111,030 (14.85%) |
| least admissible e has a divisor ≡ −1 | 9,697,584 (68.2%) |

**Samples** (all hard p in the window; admissible e ≤ 10⁵):

| window | hard p | least adm. e good (prime) | no good e ≤ 10⁵ (prime) | max least good e (prime) | no good e ≤ 10⁵ (divisor) | max least good e (divisor) |
|---|---|---|---|---|---|---|
| [10⁸, 1.02·10⁸) | 3,332 | 13.6% | 56.5% | 94,331 | – | – |
| [10⁹, 1.01·10⁹) | 14,955 | 14.3% | 54.3% | 99,707 | 11 | 75,323 |
| [10¹⁰, +2·10⁶) | 2,696 | 16.7% | 51.5% | 98,323 | – | – |
| [10¹¹, +2·10⁶) | 2,409 | 15.7% | 50.4% | 90,203 | – | – |
| [10¹², +2·10⁶) | 2,282 | 16.0% | 49.9% | 99,079 | 0 | 1,627 |

Reproduce:

    gcc -O3 -march=native -o cond_clean scripts/analysis/cond_clean.c -lm
    ./cond_clean 1000 5000000000 least & ./cond_clean 5000000000 10000000000 least      # ~1.5 min
    ./cond_clean 1000 5000000000 least div & ./cond_clean 5000000000 10000000000 least div
    ./cond_clean 1000000000 1010000000          # ~1 min; add "x div" for the divisor form

## 4. What remains

* The Lean reduction is complete and clean: `conjecture_of_hypEQ`, `conjecture_of_hypED` (standard axioms).
* GRH ⇒ HypE is a citation (LLS Thm 1.4) plus the coset identification of §1; check the "10⁹" exception in the journal.
* HypEQ is heuristically false (infinitely many exceptions for every B); so "GRH + a statement about prime factors of
  shifted primes" in the brief's sense is **not** a viable route to ES.
* HypED (divisor form) is the viable hypothesis, but it is just (H_e) restricted to kind II and (p/e) = −1; its data
  are worse than (H_e)'s (e up to 7.5·10⁴ needed near 10⁹ versus e₁ ≤ 143). A cleaner candidate would keep both kinds
  and divisors, i.e. (H_e) itself; the GRH split does not simplify it.
