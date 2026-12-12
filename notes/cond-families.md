# Divisor-conditional families on the hard primes (Brief 31)

Roadmap target C1. Labels: **paper** (proof written here), **computed**, **heuristic**, **conditional** (on a
named conjecture). Nothing here is Lean. "Hard prime" means p prime with p mod 840 in Mordell's six classes
{1, 121, 169, 289, 361, 529}; so p ≡ 1 (mod 24), p ≡ ±1 (mod 5), p ≡ 1, 2, 4 (mod 7).

Witnesses are those of `witOK` (Brief 14): for e | a + b,

* Type II: 4ab | p + e, witness kind 2 = (2, a, b, e);
* Type I: 4ab | ep + 1, witness kind 1 = (1, a, b, (a+b)/e) at modulus 4ab(a+b)/e.

Both force e ≡ 3 (mod 4) because p ≡ 1 (mod 4). Write N_II(p, e) = (p + e)/4 and N_I(p, e) = (ep + 1)/4.

## 1. The conditions and their witnesses [paper]

**Definition.** For T ∈ {II, I}, e ≡ 3 (mod 4) and a ≥ 1, let C(T, e, a) be the condition on p:

> a | N_T(p, e), and N_T(p, e)/a has a divisor d with d ≡ −a (mod e).

**Lemma 1.** If C(T, e, a) holds with divisor d, then (a, d, e) is a witness: kind 2 = (2, a, d, e) for
T = II, kind 1 = (1, a, d, (a+d)/e) for T = I.

*Proof.* ad | N_T, so 4ad | p + e (T = II) or 4ad | ep + 1 (T = I); and a + d ≡ 0 (mod e). For kind 1,
with c = (a+d)/e: p(a+d) + c = c(ep + 1), and 4adc | c(ep+1). ∎

Every witness (a, b, e) satisfies C(T, e, a) and C(T, e, b), so the conditions with all a are exactly the
witnesses; the point is that a fixed small a gives a one-divisor condition. For a = 1 it reads:
**N_T(p, e) has a divisor d ≡ −1 (mod e)**. Brief 20's family is C(II, 3, 1) with d = q prime. Brief 22's
Theorem 1 is C(T, e, k) with d = ℓ prime and k ∈ {1, 2, 3, 6}.

**Forced small factors.** On hard primes N_T(p, e) has a fixed part s fixed by e mod 24. A divisor ≡ −1 (mod e)
can then be s'·q with s' | s and q a prime factor of N/s, q ≡ −1/s' (mod e). This gives the prime-divisor
form of the conditions that matter most (each a corollary of Lemma 1 with d = s'q):

| condition | forced part of N on hard p | sufficient: N has a prime factor q ≡ … | witness |
|---|---|---|---|
| C(II, 3, 1) | N odd, 3 ∤ N | 2 (mod 3) (equivalent) | (2, 1, q, 3) |
| C(I, 3, 1) | N odd, 3 ∤ N | 2 (mod 3) (equivalent) | (1, 1, q, (1+q)/3) |
| C(II, 7, 1), C(I, 7, 1) | 2 ∣ N | 6, or 3 (d = 2q) (mod 7) | (2, 1, d, 7) / (1, 1, d, (1+d)/7) |
| C(II, 11, 1), C(I, 11, 1) | 3 ∣ N, N odd | 10, or 7 (d = 3q) (mod 11) | (2, 1, d, 11) / kind 1 |
| C(II, 15, 1), C(I, 15, 1) | 2 ∣ N, 3, 5 ∤ N | 14, or 7 (d = 2q) (mod 15) | (2, 1, d, 15) / kind 1 |
| C(II, 23, 1), C(I, 23, 1) | 6 ∣ N | 22, 11, 15, 19 (d = q, 2q, 3q, 6q) (mod 23) | (2, 1, d, 23) / kind 1 |
| C(II, 31, 1) | 2 ∣ N, 3 ∤ N | 30, or 15 (d = 2q) (mod 31) | (2, 1, d, 31) |
| C(II, 39, 1) | 2 ∣ N, 3 ∤ N | 38, or 19 (d = 2q) (mod 39) | (2, 1, d, 39) |
| C(II, 47, 1) | 6 ∣ N | 46, 23, 31, 39 (d = q, 2q, 3q, 6q) (mod 47) | (2, 1, d, 47) |
| C(II, 11, 3) | 3 ∣ N | N/3 has a divisor ≡ 8 (mod 11) | (2, 3, d, 11) |

(Forced parts: p ≡ 1 mod 24 gives p + e ≡ 1 + e and ep + 1 ≡ e + 1 (mod 24); e.g. 1 + 11 = 12 gives 3 | N, N odd.)
For C(T, 3, 1) "a divisor ≡ 2 (mod 3)" and "a prime factor ≡ 2 (mod 3)" are the same thing.

None of these is a finite union of congruence classes: each depends on the factorisation of one shifted
integer. With d = 1 allowed (a ≡ −1 mod e) the condition contains the congruence class p ≡ −e (mod 4a)
(resp. ep ≡ −1); those are polynomial families.

## 2. Coverage below 10⁹ [computed]

Program: `scripts/analysis/cond_families.c` (catalogue T ∈ {II, I}, e = 3, 7, …, 99, a ≤ 64: 3,200
conditions); `scripts/analysis/cond_greedy.py` (coverage, greedy cover). Every witness found is re-checked
against the witOK equations before it is counted. Full output: `cond-families-data/greedy-1e9.txt`.

* 1,587,581 hard primes below 10⁹ (same count as Brief 15). **Every one satisfies some condition**
  (min 2, median 57 conditions per prime).
* Cross-check: least e of each type (any a, b) agrees with `least_witness.c` (research-notes) on all
  1,587,581 primes, 0 mismatches (a value > 99 there is "none" here; 3 such cases).
* **a = 1 alone** (both types, e ≤ 99) covers all but 4 primes: 21841, 830041, 684370801, 817777801.
  Type II alone with a = 1 misses 406, Type I alone misses 422.

Single conditions (share of the 1,587,581 primes):

| condition | share | condition | share |
|---|---|---|---|
| C(II, 11, 1) | 0.610 | C(II, 11, 3) | 0.475 |
| C(II, 23, 1) | 0.592 | C(II, 47, 1) | 0.462 |
| C(I, 15, 1) | 0.520 | C(II, 7, 1) | 0.461 |
| C(I, 3, 1) | 0.506 | C(I, 23, 1) | 0.460 |
| C(I, 7, 1) | 0.502 | C(I, 7, 2) | 0.452 |
| C(II, 3, 1) | 0.491 | C(II, 31, 1) | 0.444 |

The best e are 11, 23, 47 (3 | N forced, so q and 3q both count). The worst a = 1 conditions are at
e = 43, 67, 91 (share < 0.09 for both types); I have no explanation for these.

**Greedy cover: 33 conditions cover all 1,587,581 primes.**

| steps | conditions (in order) | still uncovered |
|---|---|---|
| 1–6 | II11·1, II23·1, I15·1, I7·1, I11·1, II3·1 | 619,645 → 21,881 |
| 7–16 | II47·1, I3·1, II7·1, II31·1, II15·1, II39·1, I23·1, I47·1, II71·1, II19·1 | 12,413 → 255 |
| 17–28 | I31·1, I19·1, I71·1, I39·1, II27·1, II79·1, I63·1, II47·3, II55·1, II63·1, II23·3, II75·1 | 185 → 5 |
| 29–33 | II11·9, II27·7, II35·27, II43·1, II59·1 | 4 → 0 |

(Notation T e·a = C(T, e, a).) The uncovered count falls by a factor per step that rises from 0.45 (first steps) to about 0.75 (steps 15–23),
so the conditions are not independent: the leftover primes are increasingly hard for every condition.
The first 23 conditions all have a = 1.

**Which primes need the most conditions.** The last greedy steps are forced by single primes: 118801 (step 33;
least e is 59 for Type II, 79 for Type I), 352690321 (32), 817777801 (31), 301102201 (30), 22067161 (29).
The primes satisfying the fewest conditions are 8803369 and 817777801 (2 each), then 30529321, 142361209
(3 each). Their shape is uniform: **for every small e, N_T(p, e) is the forced small part times one large
prime**. Example, p = 817777801 (≡ 1 mod 5 and mod 7):
(p+3)/4 and (3p+1)/4 are prime; (p+11)/4 = 3·68148151; (p+19)/4 = 5·40888891; (19p+1)/4 = 5·776888911.
With one large prime q in N, the divisors are s'·q^j, and whether one is ≡ −1 (mod e) depends only on q mod e:
roughly a coin toss per (T, e). The hard primes are those that lose many tosses. They are not marked by
p ≡ 1 modulo many small primes below 10⁹ (share with least e ≥ 23 rises only from 0.13% to 0.49% as the
number of ℓ ∈ [11, 47] with p ≡ 1 mod ℓ goes from 0 to 4); the section 3 mechanism needs both.

## 3. What hypothesis would make a finite list suffice?

A finite list of conditions C(T, e, a), e ∈ E, would cover every hard prime iff no hard prime has all its
N_T(p, e), e ∈ E, with every divisor pair missing −1 mod e. The natural hypothesis would be something like
"for every hard p some (p + e)/4 or (ep + 1)/4, e ∈ E, has a prime factor outside a given subgroup mod e".
**That hypothesis is false under Schinzel's Hypothesis H, for every finite E** (and the data trend agrees):

**Proposition 3 [paper, conditional on Hypothesis H].** Let E be a finite set of e ≡ 3 (mod 4). Then there are
infinitely many hard primes p with no Type I or Type II witness with e ∈ E (any a, b). In particular no finite
list of conditions C(T, e, a) with e ∈ E covers all hard primes, and the least e of a witness is unbounded.

*Proof.* Take L ≥ max(7, max E, 2|E| + 1) and Q = ∏_{ℓ ≤ L} ℓ^{k_ℓ} with k_ℓ = 1 + max_{e ∈ E} v_ℓ(e(e+1)).
Consider the linear forms in t: f(t) = 1 + Qt, and for e ∈ E, f_e(t) = 1 + (Q/(e+1))t, g_e(t) = 1 + (eQ/(e+1))t.
For ℓ ≤ L each form is ≡ 1 (mod ℓ), since v_ℓ(Q) > v_ℓ(e+1). For ℓ > L the leading coefficients are prime to ℓ,
so the 2|E| + 1 < ℓ forms have at most 2|E| + 1 roots mod ℓ. So the product has no fixed prime divisor, and
Hypothesis H gives infinitely many t ≥ 1 with all the forms prime. For such t, p = f(t) ≡ 1 (mod Q) is a hard
prime, and with s_e = (e+1)/4:
  N_II(p, e) = s_e · f_e(t),  N_I(p, e) = s_e · g_e(t),
where f_e(t), g_e(t) are primes > s_e and ≡ 1 (mod e), since e | Q/(e+1). Let ab | N_T(p, e). At most one of a, b
contains the large prime, so a ≡ a', b ≡ b' (mod e) with a'b' | s_e. Then 2 ≤ a' + b' ≤ a'b' + 1 ≤ s_e + 1 =
(e+5)/4 < e, so e ∤ a + b. ∎

The proof uses less than primality: it is enough that p ≡ 1 (mod Q) and every prime factor of f_e(t), g_e(t)
is ≡ 1 (mod e). [heuristic] Such p should have counting function ≍ X/(log X)^c with c = 1 + Σ_e 2(1 − 1/φ(e)),
so infinitely many, but this is not known unconditionally (it asks for primes p with simultaneous
restrictions on the prime factors of several shifts).

[computed] Illustration for E = {3, 7, 11}, Q = 2⁴·3²·5·7²·11²: `scripts/analysis/cond_hypH.c` finds the first
five p = 1 + Qt with all seven forms prime (997714095841, …, 10083816000721; t ≤ 2.4·10⁶). `least_witness.c`
gives least e (II, I) = (15, 23), (19, 19), (23, 23), (31, 35), (31, 19): none ≤ 11, as Proposition 3 says.
Data: `cond-families-data/hypH-examples.txt`.

**Consequences.**
* Proposition 3 is an integer counterpart of the wall: p ≡ 1 (mod Q) is the integer shadow of the profinite point 1
  (squares of units), and the prime cofactors make every condition reduce to a congruence on p, which a
  finite union of polynomial families cannot cover. It also shows n₂(p) > L for these p, matching Brief 19.
* So **any hypothesis that proves ES this way must let e grow with p.** The plausible form is
  *(H_e) for every hard p there is e ≤ (log p)^C, e ≡ 3 (mod 4), such that (p + e)/4 or (ep + 1)/4 has a
  divisor ≡ −1 (mod e)* (a = 1 already suffices for all but 4 primes below 10⁹).
  [heuristic, weak] If the ≍ (log p)^C conditions with e ≤ (log p)^C failed with probability bounded by some
  θ < 1 and with bounded dependence, the expected number of exceptions would be finite. The greedy decay (ratio
  rising to 0.75) shows real dependence, so this is only a guide. The least e records (59 below 10⁹, 71 below
  10¹¹, Brief 15) grow very slowly, consistent with least e ≪ log p.
  (H_e) is a statement about one integer p and many shifts, like least-prime-in-progression questions for
  shifted primes; GRH-type tools control averages over p or a single character, not this (Brief 15 §4).
  I see no route to it with current methods; its value is as the precise conditional target C2 should name.

## 4. How to reproduce

```
git show origin/research-notes:scripts/analysis/least_witness.c > /tmp/lw.c
gcc -O3 -march=native -o /tmp/lw /tmp/lw.c -lm
gcc -O3 -march=native -o /tmp/cf scripts/analysis/cond_families.c -lm
/tmp/cf 2 520000000 /tmp/c0.bin & /tmp/cf 520000000 1000000000 /tmp/c1.bin; wait   # ~2.5 min on 2 cores
/tmp/lw 2 500000000 > /tmp/a.tsv & /tmp/lw 500000000 1000000000 > /tmp/b.tsv; wait
(cat /tmp/a.tsv; tail -n +2 /tmp/b.tsv) > /tmp/w9.tsv
python3 scripts/analysis/cond_greedy.py /tmp/out.txt /tmp/c0.bin /tmp/c1.bin --lw /tmp/w9.tsv   # 10 s, numpy
gcc -O3 -march=native -o /tmp/hyp scripts/analysis/cond_hypH.c && /tmp/hyp 300000000 5
for p in $(/tmp/hyp 300000000 5); do /tmp/lw $p $((p+1)) | tail -1; done
```

## 5. Not done

* No Lean. Lemma 1 is a one-line `witOK` statement per (T, e, a) and is Lean-ready; Proposition 3 could be
  stated in Lean with Hypothesis H as an explicit hypothesis.
* The prime-divisor table in §1 lists sufficient forms for the main conditions only; the catalogue in §2
  uses general divisors.
* Greedy is not optimal; I did not search for a smaller cover. The catalogue stops at e ≤ 99, a ≤ 64.
* Nothing above 10⁹ for the cover (Brief 15's 10¹¹ data could be reused; ~1 hour on 2 cores).
