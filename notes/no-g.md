# Primes in no G_ℓ (Brief 75)

Branch `delegate/no-g` (from `research-notes`), 2026-12-13. Labels: **paper** (proved here by hand, not in
Lean), **computed**, **computed-bounded**, **heuristic**. Nothing here bears on the conjecture's truth: every
prime below has a witness (Brief 15); the question is only whether the Lean G families can reach it.

**Short answer.** (1) p lies in no G_ℓ iff, for every e ≡ 3 (mod 4), no prime ℓ ≥ 5 dividing (p + e)(ep + 1)
falls in an explicit set R_e of at most nine classes mod e (Prop. 1). Only non-residues ℓ can count (Lemma 2),
and a hit needs a non-residue cofactor too (Lemma 4). (2) Whether there are infinitely many such primes is open.
Schinzel's H does not settle it, nor does a sieve, because the condition involves every shift e up to ≈ 78p.
What can be proved: for every fixed bound L (even L ≈ (log p)/5.2) infinitely many hard primes are in no G_ℓ
with ℓ ≤ L, and the primes in no G_ℓ have relative density zero. The data and a fitted model **[heuristic]**
point to finitely many. (3) Below **10¹¹** there is exactly one: **p = 40,238,641**. Its least witness is
Type II with a = 1, b = 265 = 5·53, e = 19, which is a G-shaped witness except that b is composite.

So G with prime ℓ is a dead end for an all-primes argument: 40,238,641 is a counterexample (computed,
complete), and covering "almost all" primes by G would need a prime-factor form of (H_e), which is harder than
(H_e). The composite version of G (b = (k/a)·d with any d) is exactly the set of witnesses with a | 6. With a = 1 it
is Brief 60's a = 1 divisor condition, which covers every hard prime below 10¹⁰ (§4).

## 0. The definition used

As in Lean (`gEnum`, `G_general`) and `gshare_one.c`: for a prime ℓ ≥ 5, r ∈ G_ℓ iff there is a row
(k, a, e) with k ∈ {1, 2, 3, 6}, a | k, a′ = k/a, b = a′ℓ, e | a + b, e ≡ −1 (mod 4k), and r ≡ −e (Type II)
or r·e ≡ −1 (Type I) (mod ℓ). A **G hit** of p is such a (ℓ, type, k, a, e) with p mod ℓ ∈ G_ℓ via that row;
then p has the witness (a, b, e), since 4k | p + e (resp. ep + 1) for p ≡ 1 (mod 24), and ℓ ∤ 4k.

## 1. Characterisation (question 1)

For e ≡ 3 (mod 4) put K(e) = {k ∈ {1, 2, 3, 6} : e ≡ −1 (mod 4k)} and

  R_e = { −a/a′ mod e : a·a′ = k ∈ K(e) } ⊂ (ℤ/e)^×,

that is, R_e = {−1}, plus {−2, −1/2} if e ≡ 7 (mod 8), plus {−3, −1/3} if e ≡ 11 (mod 12), plus
{−6, −1/6, −2/3, −3/2} if e ≡ 23 (mod 24). (R_e = R_e⁻¹; gcd(e, 6) = 1, so these are units.)

**Proposition 1 [paper].** Let p ≡ 1 (mod 24) be prime. Then p lies in no G_ℓ iff for every e ≡ 3 (mod 4),
every prime ℓ ≥ 5 dividing p + e or ep + 1 has ℓ mod e ∉ R_e. Only e ≤ 78p + 6 matter.

*Proof.* e | a + a′ℓ with gcd(e, a′) = 1 is a′ℓ ≡ −a (mod e), i.e. ℓ mod e ∈ R_e for the row's k. Type II at ℓ
is ℓ | p + e, Type I is ℓ | ep + 1. Every hit has ℓ ≤ 13p (`g-share.md` §3), so e ≤ a + a′ℓ ≤ 78p + 6. ∎

(The condition ℓ ≥ 5 is needed: 2 ∈ R₃ and 3 ∈ R₇, and 2 | p + 3; those give no witness because 8 ∤ p + 3.
Checked: for e < 10⁵ these are the only cases of 2 or 3 in R_e [computed]. For p = 40,238,641, e = 19:
p + 19 = 2²·5·7·11·17·29·53, R₁₉ = {18}, and no prime factor is ≡ 18 (mod 19), but 5·53 = 265 ≡ 18 is.)

**Lemma 2 [paper].** If p ∈ G_ℓ then (p/ℓ) = −1. So ℓ(p) ≥ n₂(p), the least non-residue of p.

*Proof.* Type II: p ≡ −e (mod ℓ). Since e ≡ 3 (mod 4), Jacobi reciprocity gives (−e/ℓ) = (ℓ/e), and
a′ℓ ≡ −a (mod e) gives (ℓ/e) = (−aa′/e) = −(k/e). For each k ∈ K(e), (k/e) = 1 (e ≡ 7 (8) ⇒ (2/e) = 1;
e ≡ 11 (12) ⇒ (3/e) = 1). So (p/ℓ) = −1. Type I: p ≡ −1/e, same symbol. ∎
Checked against the tables for ℓ ≤ 3000: no residue lies in any G_ℓ [computed, `nog_nr_check.py`].

**Lemma 3 (dual form) [paper].** Let c = (a + a′ℓ)/e. Then Type II hits have ℓ | cp + a, and Type I hits
have ℓ | ap + c (from c(p + e) = cp + a + a′ℓ and c(ep + 1) = p(a + a′ℓ) + c). Since ec ≤ 78p + 6, every hit
has e ≤ 4B + 3 or c ≤ B (B = ⌈√(19.5p)⌉ + 2). So all hits of p are found by factoring p + e and ep + 1
for e ≤ 4B + 3, and cp + a and ap + c for c ≤ B, a | 6: O(√p) numbers instead of ℓ up to 13p.
This is `nog_exact.c`.

**Lemma 4 [paper].** In a Type II hit write cp + a = ℓm; in a Type I hit write ep + 1 = ℓm. Then
(m/p) = −1, so m ≥ n₂(p). (Type II: (ℓ/p)(m/p) = (a/p) = 1 since 2, 3 are residues mod p ≡ 1 (24), and
(ℓ/p) = (p/ℓ) = −1. Type I: (ℓ/p)(m/p) = 1.) So a hit needs a non-residue prime ℓ **and** a
non-residue cofactor. This is why the primes with no small ℓ also have few large ones (§3): primes that are
residues of many small primes lose hits at every size at once.

## 2. Infinitely many? (question 2)

**Open.** What we can say:

- **Fixed range, unconditional [paper].** Every prime p ≡ 1 (mod 840·∏_{11≤ℓ≤L} ℓ) is a residue mod every
  ℓ ≤ L, so by Lemma 2 it lies in no G_ℓ with ℓ ≤ L. These are hard primes, infinitely many by Dirichlet.
  With Linnik's theorem (least prime ≡ 1 mod M is ≪ M^5.2, Xylouris) this gives infinitely many hard p in no
  G_ℓ with ℓ ≤ (1/5.2 − ε) log p. This is far short of 13p.
- **Density zero, unconditional [paper].** For ℓ ≡ 5 (mod 8), e = (ℓ + 1)/2 ≡ 3 (mod 4) divides 1 + ℓ, so
  −1/2 ∈ G_ℓ (row k = a = 1). By CRT and Dirichlet the hard primes in no G_ℓ (ℓ ≤ L) have relative density
  ≤ ∏_{ℓ≡5 (8), ℓ≤L} (1 − 1/(ℓ−1)) → 0. A standard upper-bound sieve gives ≪ x/(log x)^{5/4} of them up to x
  (not written out).
- **Schinzel's H.** `prop3` [Lean, under H as a Prop]: for every finite E, infinitely many hard primes have no
  witness using any e ∈ E, hence no G hit with e ∈ E. But by Prop. 1 being in no G_ℓ constrains all
  e ≤ 78p + 6, and by Lemma 3 equally all c ≤ √(19.5p). That is a family of conditions growing with p, not a fixed
  finite set of polynomials, so H does not apply. I see no way to make H give it.
- **Sieve as in Brief 57.** That sieve gives ≫ x/(log x)^{3/2} hard primes with no kind-2 witness for one fixed e.
  A lower-bound sieve cannot impose a growing number (≈ √p in the dual form) of independent prime-factor conditions,
  so the same obstruction applies. No method I know of gives infinitely many.

**Heuristic and data [computed, heuristic].** Let N(p) be the number of G hits of p over all ℓ (exact, by
`nog_exact.c`).

| sample | primes | mean N | var N | min N |
|---|---|---|---|---|
| random hard p in [10⁶, 2·10⁶) | 1,000 | 19.1 | 28.9 | 3 |
| random hard p in [10⁷, 2·10⁷) | 2,000 | 23.4 | 34.0 | 6 |
| random hard p in [10⁸, 2·10⁸) | 2,000 | 28.1 | 38.2 | 6 |
| all hard p in [10⁶, 10⁷) with no ℓ ≤ 10⁴ | 1 | 1 | — | 1 (3,523,969) |
| all hard p in [10⁷, 10⁸) with no ℓ ≤ 10⁴ | 5 | 6.0 | 14.8 | **0** (40,238,641) |
| all hard p in [10⁸, 10⁹) with no ℓ ≤ 10⁴ | 26 | 12.0 | 11.6 | 5 |
| all hard p in [10⁹, 10¹⁰) with no ℓ ≤ 10⁴ | 198 | 17.1 | 23.1 | 6 |
| all hard p in [10¹⁰, 10¹¹) with no ℓ ≤ 10⁴ | 1,761 | hits with ℓ ≤ 10⁷ only: mean 12.1, min 2 | | ≥ 2; the six with ≤ 3 hits at ℓ ≤ 10⁷ have N = 9–14 |

About half the hits have ℓ > √p (random samples, mean hits with ℓ ≤ √p / ℓ > √p: 9.6 / 9.5 at 10⁶, 11.7 / 11.8
at 10⁷, 13.9 / 14.2 at 10⁸). Mean N grows like ≈ 1.35–1.5 ln p. The survival function P(no hit with ℓ ≤ L) is ≈ 1.5·10⁻⁵·(L/10⁴)^−1.6 for 10⁴ ≤ L ≲ √p, with the
same constant in every decade (scan to 10¹¹, local exponents 1.55–1.61). Beyond √p the tail flattens (exponent
0.6–1.2 on thin data): this is the correlation of Lemma 4. A Poisson model (P(N = 0) ≈ e^−1.4 ln p) badly
underestimates the tail: at 10⁷ it predicts 10⁻¹⁰ per prime, and we see one zero and one N = 1 among
177,000 primes. But the tail moves the right way. Among the primes with no ℓ ≤ 10⁴, the least N per decade
is 1, 0, 5, 6 for 10⁶, …, 10¹⁰, and the mean rises 1 → 6 → 12 → 17. A negative binomial fitted to the
198 tail primes of [10⁹, 10¹⁰) gives P(N = 0 | tail) ≈ 4·10⁻⁷, i.e. ~10⁻⁴ expected no-G primes in that decade. If
P(N = 0) ≈ p^−β, the zero counts in [10⁸, 10¹¹) (0 of 128.5M hard primes; β = 0.7 would predict ≈ 11) exclude
β ≲ 0.8, and the decline of P(N ≤ 5) (1.3·10⁻⁵, 7·10⁻⁷, 0 per hard prime in the decades 10⁷, 10⁸, 10⁹) suggests β > 1,
i.e. a convergent sum. (Those counts see only the primes with no ℓ ≤ 10⁴. Low-N primes outside that tail exist,
e.g. N = 3 in the 10⁶ sample, so they are lower bounds; the random samples' minimum is 3, 6, 6 at 10⁶, 10⁷, 10⁸.) **Heuristic verdict: probably finitely many, and 40,238,641 may well be the only one.**
The model cannot be trusted far, and nothing here is close to a proof either way.

## 3. The list below 10¹⁰, and to 10¹¹ (question 3)

**Below 10¹⁰: exactly one, p = 40,238,641** [computed; reproduces Brief 71]. **Below 10¹¹: still only this one**
[computed]; every other hard prime < 10¹¹ has ℓ(p) ≤ 4,891,027 (attained at p = 89,759,552,089).

How: (i) `nog_scan.c` builds G_ℓ (ℓ ≤ 10⁴) from the definition and scans all 128,671,219 hard primes
< 10¹¹ (92 s, 2 cores). It reproduces Brief 71's 230 primes < 10¹⁰ with no ℓ ≤ 10⁴ exactly, and finds 1,991 below
10¹¹ (`no-g-data/scan-1e11.txt`, `tail-1e11.txt`). (ii) `nog_lmin.c` (direct test, ℓ ≤ 10⁷) finds ℓ(p) for all
of them except 40,238,641 (`lmin-tail-1e11.tsv`; the 230 values < 10¹⁰ equal Brief 71's `least_ell` column).
(iii) `nog_exact.c`, an independent algorithm (Lemma 3, complete factorisation by sieving), lists every hit of all
230 primes < 10¹⁰ (`exact-tail-1e10.tsv`). It agrees with Brief 71 on every least ℓ, and N = 0 only for
40,238,641. (That file was made by an earlier build of `nog_exact.c` that printed only its first 7 columns; the
same algorithm.) It was validated against `nog_brute.c` (every prime ℓ ≤ 13p tried) on 154 primes < 10⁶: hit counts,
distinct ℓ and least ℓ all agree (`brute-check-154.tsv`). In all 230, the largest hit has ℓ ≤ 0.27p, so the 13p
bound is loose.

Least witnesses (Brief 15's `least_witness.c`; n₂, q₂ = least two non-residues, eII/eI = least e per type, PII/PI =
least ab per type, Mmin = least witOK modulus) of the no-G prime and of the near misses (fewest hits, < 10¹⁰):

| p | N (hits) | n₂, q₂ | eII | eI | PII (a·b) | PI (a·b, c) | Mmin | least witness |
|---|---|---|---|---|---|---|---|---|
| **40,238,641** | **0** | 29, 31 | 19 | 31 | 265 = 1·265 | 1036 = 7·148, c = 5 | 1060 | II: a = 1, b = 5·53, e = 19 |
| 3,523,969 | 1 | 13, 17 | 19 | 11 | 390 = 6·65 | 65 = 1·65, c = 6 | 1560 | II: a = 6, b = 5·13, e = 19 |
| 37,316,161 | 3 | 17, 41 | 19 | 15 | 355 = 5·71 | 284 = 1·284, c = 19 | 1420 | II: a = 5, b = 71, e = 19 |
| 139,846,249 | 5 | 37, 47 | 35 | 19 | 2345 = 7·335 | 3546 = 2·1773, c = 25 | 9380 | II: a = 7, b = 5·67, e = 35 |

What solves 40,238,641 instead: the G row k = a = 1 with "ℓ" = 265 composite: 4·265 | p + 19 and 265 ≡ −1
(mod 19). Neither factor works alone: 5 is a residue mod p (n₂ = 29), and 53 ≡ 15 ∉ R₁₉ = {18}. The near misses are
solved the same way, by witnesses whose b is composite or whose a ∉ {1, 2, 3, 6} (a = 5, 7).

## 4. What this decides

- **G with prime ℓ cannot prove ES for all primes** [computed, complete]: 40,238,641 has a witness but no G hit
  at any ℓ. Hits need ℓ ≤ 13p [paper], and two independent programs (`gshare_one.c` to 10⁹, `nog_exact.c` by
  Lemma 3) find none.
- Even "G covers all but finitely many" would be very hard. A k = a = 1 G hit is a **prime** factor ℓ ≡ −1 (mod e)
  of p + e; (H_e) asks only for a divisor ≡ −1 (mod e) of (p + e)/4. So the G route is a strictly stronger
  (prime-factor) form of (H_e), which is already the open core.
- **The composite extension is the right object.** Replace ℓ by any d with 4kd | p + e (resp. ep + 1). Then
  "p ∈ G_d for some d" is exactly "p has a witness (a, b, e) with a ∈ {1, 2, 3, 6}" (take k = a, a′ = 1, b = d;
  e ≡ −1 (mod 4a) is automatic from 4a | p + e). With a = 1 this is Brief 60's divisor condition C(T, e, 1),
  which every hard prime below 10¹⁰ satisfies [computed-bounded, Brief 60], and which Lean already turns into
  witnesses (`witOK_of_condII`, `witOK_of_condI`). **Recommendation:** treat `G_general` as a coverage tool, not a
  route to all primes. Any all-primes argument should go through divisor conditions (H_e), with composite b.

## Reproduce (about 5 minutes, 2 cores)

```
cd scripts/analysis
gcc -O3 -march=native -fopenmp -o nog_scan nog_scan.c -lm
./nog_scan 100000000000 10000 tail.txt > scan.txt          # 92 s; 1e10 in 8 s
sort -n tail.txt > t.txt
gcc -O3 -march=native -o nog_lmin nog_lmin.c && ./nog_lmin 10000 10000000 < t.txt   # 1 s; 0 only for 40238641
gcc -O3 -march=native -o nog_exact nog_exact.c -lm
awk '$1<1e10' t.txt | ./nog_exact                         # every hit of the 230 primes < 1e10, ~10 min
./nog_exact -v 40238641                                     # no hits
gcc -O3 -o nog_brute nog_brute.c && ./nog_brute 14000000 < ../../notes/no-g-data/brute-check-primes.txt
python3 nog_nr_check.py 3000                                # Lemma 2 on the tables
python3 nog_sample.py 2000 10000000 75 | ./nog_exact > h7.tsv && python3 nog_hstat.py h7.tsv
gcc -O3 -march=native -o nog_hits_upto nog_hits_upto.c && ./nog_hits_upto 0 10000000 < t.txt
```

Not done: an exact (all-ℓ) hit count for all 1,761 tail primes in [10¹⁰, 10¹¹) (≈ 30 s each; done only for the
six with ≤ 3 hits at ℓ ≤ 10⁷, `exact-low-1e11.tsv`); a rigorous form of the sieve upper bound in §2; any proof
for question 2.
