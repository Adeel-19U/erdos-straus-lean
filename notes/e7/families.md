# Whole families of lcms excluded at once: Theorem B in the limit (Brief 133, E7)

Branch `delegate/e7-families` (from `research-notes`), 14 Dec 2026. **Erdős Problem 7 is open; nothing here proves
it.** Labels: **paper** (proved here by hand), **computed** (exact rational arithmetic + a Sturm root count; a guide
until certified in Lean), **computed-screen** (a heuristic search found nothing; "not excluded" means "no rule set
found", not "a covering exists"). Everything rests on Theorem B of `beyond-bff.md` §4 (Brief 127), which Brief 132
is auditing; if that audit finds a gap, every claim below inherits it.

## Summary

* **Lemma 1 (paper).** For a rule-set enlargement φ (Brief 127's class: "drop p_a from moduli with support exactly S
  and v_a = 1"), every Theorem B weight ū_I is a product of one-variable factors, each **strictly increasing in one
  exponent s_i** and converging, in closed form, to ū_I^∞. So ū_I(s) ≤ ū_I^∞ for **every** exponent vector.
* **Theorem C (paper).** If Z(λ ū^∞) > 0 on [0,1] for the prime set S, then **no odd covering has all its moduli
  built from the primes of S, with any exponents**. The same certificate also excludes every set obtained from S by
  enlarging primes (S' with sorted primes ≥ S's coordinatewise) and every subset. One rational computation per family.
  Monotonicity never fails; the limit is the exact threshold for a fixed rule set (§3), so the kill criterion is not
  met. What does fail is the *strength* of the limit at 6 primes: see the next item.
* **ω(Q) ≥ 6, re-derived (paper + computed):** one certificate, S = {3,5,7,11,13} with BFF's own φ:
  Z^∞(λ) = 1 − (65/64)λ + (103/1920)λ², Z^∞(1) = 73/1920 > 0. This is BFF 1987's ω ≥ 6 (Churchhouse's
  {3,…,13} conjecture). Largest k with {3,…,p_k}-smooth excluded for all exponents: **k = 5** (p₅ = 13). At k = 6
  the best rule set found has Z^∞(1) = −0.0487 (computed-screen, 40+ starts): **ω ≥ 7 is out of reach this way.**
* **New structural results (computed exact certificates; completeness of the lists is computed-screen):**
  1. **ω(Q) = 6 ⇒ the primes of Q are {3,5,7,11,13,q} with q ∈ {17,19,23}**, and 3⁴, 5², 7² ∣ Q
     (for q = 23: 3⁵, 5³, 7², 11², 13² ∣ Q). Six certificates cover every other 6-set.
  2. **ω(Q) = 7 ⇒ 3·5·7 ∣ Q**, and the prime set is one of 82 explicit sets or {3,5,7,11,13,q,q′} with
     q ∈ {17,19,23}, q′ any. Nineteen certificates cover every other 7-set (including (5,7,11,13,17,19,23), which is
     not density-excluded).
  3. ω(Q) = 8: not finished (the enumeration did not end within the 20-minute cap; §6).

## 1. Setting

As in `beyond-bff.md` §1–4: N = ∏ p_i^{s_i}, rule set R = set of pairs (a, S), a ∈ S ⊆ [n], |S| ≥ 2, **at most one
rule per support S** (as in Brief 127's search). φ(m) = m/p_a if supp m = S, (a, S) ∈ R and v_a(m) = 1; else φ(m) = m.
α(I), y_i, ū_I = α(I)/∏_{i∈I} y_i, Z(λ) as in Brief 127. Theorem B: all y_i > 0 and Z(λū) > 0 on [0,1] ⇒ no
covering with distinct moduli > 1 dividing N.

**Remark (paper; used throughout).** Theorem B's proof uses only P(A_I) ≤ q_I and Z(λq) > 0 on [0,1] for the vector
q it is applied with; it never uses q = ū(s) exactly. So **any q ≥ ū(s) coordinatewise with Z(λq) > 0 on [0,1] also
excludes N** (with the same rules, as long as all y_i(s) > 0). No monotonicity of the Shearer region is needed.

## 2. Lemma 1: closed form and monotonicity (paper)

Put t_i = p_i^{s_i}, E_i = (t_i − 1)/(p_i − 1) = Σ_{k=1}^{s_i} p_i^{s_i−k}, E′_i = (t_i/p_i − 1)/(p_i − 1) (the same sum
over k ≥ 2), and d_i = #{b : (b, {b, i}) ∈ R} (rules that drop another prime b and leave the prime power p_i^k).

*α by cases.* The moduli m with supp φ(m) = I are: (i) those with supp m = I and no rule acting — all of them, or,
if (a, I) ∈ R, those with v_a ≥ 2; their blocks sum to ∏_{i∈I} E_i, resp. E′_a ∏_{i∈I∖a} E_i; (ii) for each b ∉ I with
(b, I ∪ b) ∈ R, those with supp m = I ∪ b and v_b = 1; φ(m) has the same I-exponents, and they range over all
1 ≤ k_i ≤ s_i, so they add ∏_{i∈I} E_i each. Let ext(I) be the number of such b. For I = {i}: α = (1 + d_i)E_i, so

  y_i = t_i − (1 + d_i)E_i = ((p_i − 2 − d_i) t_i + 1 + d_i)/(p_i − 1) > 0 whenever d_i ≤ p_i − 2.

*Weights.* With r_i(s_i) = E_i/y_i = (t_i − 1)/(B_i t_i + C_i) and r′_i(s_i) = E′_i/y_i = (t_i/p_i − 1)/(B_i t_i + C_i),
B_i = p_i − 2 − d_i, C_i = 1 + d_i,

  ū_I(s) = [∏_{i∈I∖a} r_i] · r′_a   (if (a, I) ∈ R)   or   ∏_{i∈I} r_i   (otherwise),   plus ext(I) · ∏_{i∈I} r_i.

*Monotonicity.* d/dt of (t − 1)/(Bt + C) has the sign of (Bt + C) − B(t − 1) = B + C = p − 1 > 0; d/dt of
(t/p − 1)/(Bt + C) has the sign of (Bt + C)/p − B(t/p − 1) = C/p + B > 0 (if B ≥ 0). Both are positive for s ≥ 1
(r′ = 0 at s = 1). So, **if d_i ≤ p_i − 3 for all i** (B_i ≥ 1), every factor is positive, strictly increasing in its
own exponent, and tends to r_i^∞ = 1/(p_i − 2 − d_i), r′_i^∞ = 1/(p_i(p_i − 2 − d_i)). Hence ū_I(s) is nondecreasing
in each s_i and

  **ū_I(s) ≤ ū_I^∞ := [∏ r_i^∞ or the r′_a-version] + ext(I) ∏_{i∈I} r_i^∞   for all s ≥ 1.**   ∎

(For BFF's φ, R = {(1, {1, i})}: d₁ = 0, d_i = 1, so z̄_i → 1/(p_i − 3), w̄ → 1/(p₁ − 2), z̄₁ → 1/(p₁(p₁ − 2)).
d_i ≤ p_i − 3 forbids dropping anything onto the prime 3, which is why 3 must be the hub.)

Computed cross-checks: `check_limits.py` (13,104 random comparisons: ū(s) ≤ ū^∞ and monotone in each s_i, by divisor
enumeration; N₀'s Z(1) = 105124/3828825 reproduced), `check_coord.py` (closed form = divisor enumeration on 99
random cases), `check_127.py` (closed form = Brief 127's `general.ubar` on all 122 non-BFF records of
`pass_2e9.txt`/`pass_2e10.txt` and 150 random BFF records, and ū ≤ ū^∞ on each).

## 3. Theorem C and the two closure properties (paper)

**Theorem C.** Let S = {p₁, …, p_n} be odd primes and R a rule set with d_i ≤ p_i − 3 for all i. If
Z(λ ū^∞) > 0 for all λ ∈ [0, 1], then no covering with distinct moduli > 1 has all moduli S-smooth.

*Proof.* Such a covering has lcm M with supp M ⊆ S. Put N = M · ∏_{p ∈ S, p ∤ M} p; its prime set is exactly S, and
all moduli divide N. By Lemma 1, ū(s) ≤ ū^∞ and y_i > 0; by the Remark of §1, Theorem B with q = ū^∞ excludes N. ∎

**Closure under larger primes.** Fix R as index pairs. Replacing p_i by q_i ≥ p_i (keeping the constraint, which only
gets easier) decreases every r_i^∞ and r′^∞, so ū^∞ decreases coordinatewise; Z(λq) > 0 then holds for the smaller q
by the Remark (apply Theorem B with the larger vector). So **if the sorted tuple P is excluded, so is every sorted
tuple Q ≥ P coordinatewise**. The density condition (∏ p/(p−1) < 2 ⇒ Σ 1/m < 1 for distinct moduli ⇒ no covering)
has the same closure. **Closure under subsets** is in the proof of Theorem C.

**The limit is the exact threshold.** For a fixed R, if Z(λ₀ ū^∞) < 0 for some λ₀, then by continuity Z(λ₀ ū(s)) < 0
once all s_i are large, so no bound uniform in s can do better with that R. One can only gain by restricting some
exponents (§5).

**Finiteness.** On sorted k-tuples the excluded set is an up-set, so by Dickson's lemma it has finitely many minimal
elements; `tuples.py` finds a generating set by looping each coordinate upward until the tail (prefix, q, next
primes, …) is excluded. If every (k−1)-set is excluded, the non-excluded k-sets are finite.

## 4. Initial segments (computed; `segments.py`, `deep6.py`)

Z^∞(1) for S_k = {3, …, p_k} (the ray condition was checked by Sturm where Z^∞(1) > 0):

| k | p_k | φ = id | BFF's φ | template | best found | verdict |
|---|---|---|---|---|---|---|
| 3 | 7 | 0.333 | 0.500 | 0.422 | 47/90 | excluded |
| 4 | 11 | 0.111 | 0.255 | 0.208 | 229/840 | excluded |
| 5 | 13 | −0.078 | **73/1920** | 0.019 | 1/15 | **excluded** |
| 6 | 17 | −0.216 | −0.122 | −0.112 | −0.0487 | not excluded (40+ starts) |
| 7 | 19 | −0.333 | −0.260 | −0.217 | −0.140 | not excluded |

* k = 4 (φ = id: Z = 1/9) is Brief 101 / Hough–Nielsen Thm 3 from 3 (ρ = 1/32 there, a weaker weight) and BFF 1986.
* **k = 5 with BFF's φ, by hand:** ū^∞ has r₁ = 1, r′₁ = 1/3 (prime 3), r = 1/2, 1/4, 1/8, 1/10 (5, 7, 11, 13). The
  linear coefficient is 2(∏(1 + r_i) − 1 − Σr_i) + (1/3)Σr_i = 2·0.3453125 + 0.325 = 65/64; the quadratic one (sum
  over disjoint pairs) is 103/1920; there are no three disjoint sets of size ≥ 2 in [5]. Z^∞′ = −65/64 + (103/960)λ < 0,
  so the minimum on [0,1] is Z^∞(1) = 73/1920. With the larger-primes closure this is exactly **ω(Q) ≥ 6**
  (BFF 1987; Churchhouse's conjecture). Theorem B here gives the same k as BFF II, not a larger one.
* The literature: Churchhouse 1968 / BFF 1986 ({3,5,7,11}), BFF 1987 (ω ≥ 6), Hough–Nielsen 2019 (3 ∣ Q), Dai–Li–Li–Yi
  2026 preprint (45 ∣ Q; some modulus ≤ 9). None states ω ≥ 7, nor the refinements of §5–6 (as far as `literature.md`
  records; a fresh search was not done in this brief).

## 5. Six primes (computed; `tuples.py 6`, `expo.py`, `verify.py 6`)

**Exclusion (computed exact):** every sorted 6-tuple of odd primes dominates one of these six certified generators,
unless it is one of the three tuples below:

| generator | how | Z^∞(1) |
|---|---|---|
| (3,5,7,11,13,29) | 17 rules | 677/90720 |
| (3,5,7,11,17,19) | 17 rules | 7703/458640 |
| (3,5,7,13,17,19) | 17 rules | 8441/143325 |
| (3,5,11,13,17,19) | 19 rules | 140633/552825 |
| (3,7,11,13,17,19) | 5 rules | 1583/3072 |
| (5,7,11,13,17,19) | density, ∏ p/(p−1) < 2 | — |

(Rule sets printed in `out_k6.txt` and `tuples_k6.json`.) **Not excluded (computed-screen):** (3,5,7,11,13,q) with
q = 17, 19, 23 (best Z^∞(1) = −0.0487, −0.0335, −0.0119 after 28 starts each).

**Exponent conditions for the survivors (computed exact; `expo.py`).** Since ū(s) is nondecreasing in each s_i, a
certificate at (∞, …, b, …, ∞) (s_j = b, the other coordinates at the limit) excludes every exponent vector with
s_j ≤ b. The largest b certified (b + 1 fails the screen):

| S | 3 | 5 | 7 | 11 | 13 | q |
|---|---|---|---|---|---|---|
| {3,5,7,11,13,17} | ≤ 3 (Z = 0.0109) | ≤ 1 (0.137) | ≤ 1 (0.028) | — | — | — |
| {3,5,7,11,13,19} | ≤ 3 (0.026) | ≤ 1 (0.157) | ≤ 1 (0.043) | — | — | — |
| {3,5,7,11,13,23} | ≤ 4 (0.0084) | ≤ 2 (0.021) | ≤ 1 (0.065) | ≤ 1 (0.013) | ≤ 1 (0.0045) | — |

**Corollary (computed exact):** *if an odd covering has exactly six distinct prime factors, they are 3, 5, 7, 11, 13
and q ∈ {17, 19, 23}, and 3⁴·5²·7² ∣ Q; for q = 23 even 3⁵·5³·7²·11²·13² ∣ Q.* (These lcms, ≥ 241,215,975, are
already below Brief 127's 4,583,103,525, so this does not raise the lcm bound; it says *where* a 6-prime covering
would have to live.) Joint conditions (two coordinates restricted at once) would give more; not done.

## 6. Seven and eight primes (computed; `tuples.py 7`, `tuples.py 8`)

**k = 7:** 19 certified generators (`out_k7.txt`); one is (5,7,11,13,17,19,23), which is **not** density-excluded
(∏ p/(p−1) ≈ 2.04) but Shearer-excluded with 6 rules (5 as hub), Z^∞(1) = 15382649/21504000. Two others are
(3,7,11,13,17,19,23) and (3,5,11,13,17,19,23). So **every 7-prime odd covering has 3·5·7 ∣ Q**, and 11 or 13 ∣ Q. Not excluded (computed-screen):
82 explicit tuples: (3,5,7,11,13,q,q′) with (q, q′-range) = (29, 31–181), (31, 37–113), (37, 41–67), (41, 43–53),
(43, 47) [62 tuples]; (3,5,7,11,17,19,q′), q′ = 23–83 [15]; (3,5,7,11,17,23,q′), q′ = 29–37 [3];
(3,5,7,11,19,23,29); (3,5,7,13,17,19,23); plus the open families (3,5,7,11,13,q,*) with q ∈ {17,19,23} (supersets of non-excluded 6-sets).

**k = 8:** `tuples.py 8` did not finish within the 20-minute cap (it searches rules for every 8-tuple near the
boundary; 247 index sets each). Left for a follow-up: cache rule sets per prefix, or start the hill climb from the
7-level winner with the new prime appended.

## 7. What a Lean certificate needs

1. **Theorem B** in Lean (Brief 127 §9, items 1–2: product-space Shearer with P(A) ≤ q; enlargement and blocks for a
   rule set). Prerequisite for everything here.
2. **Lemma 1** as a statement about rationals: for each rule set given as data, α(I) = the case formula of §2
   (a sum over divisors regrouped; `Finset.prod_sum`-style), and two one-variable monotonicity facts
   (t − 1)/(Bt + C) ≤ 1/B and (t/p − 1)/(Bt + C) ≤ 1/(pB) for t ≥ 1, B ≥ 1, C ≥ 1 — cross-multiplication, `nlinarith`.
   No limits are needed: only the inequality ū(s) ≤ ū^∞.
3. **The Remark** (Theorem B with any q ≥ ū): free if Theorem B is stated with P(A_I) ≤ q_I.
4. **Per family:** one rational vector ū^∞ (≤ 2^k − k − 1 entries), Z's ≤ ⌊k/2⌋ + 1 coefficients, and λ-positivity
   (for k = 5 with BFF's φ: Z′ < 0 is one linear inequality). Closure under larger primes and subsets: monotonicity
   of r^∞ in p, and the lcm-padding argument of Theorem C.
5. **ω(Q) ≥ 6** then needs one certificate plus "sorted k-tuple of distinct odd primes ≥ (3,5,7,11,13) coordinatewise"
   (an easy lemma on `Nat.Prime`, via `List.Sorted`). That is a clean first Lean target; ω = 6/7 structure needs the 6
   resp. 19 generator certificates and the domination bookkeeping.

## Files (`notes/e7/families-data/`)

`families.py` (closed forms ulimit/ucoord, divisor-enumeration ufinite, search, exact certify), `check_limits.py`,
`check_coord.py`, `check_127.py` (cross-checks), `segments.py`, `deep6.py`, `deep.py` (initial segments, harder
searches), `tuples.py` (domination enumeration; writes `tuples_k*.json`, `out_k*.txt`), `verify.py` (re-certifies every
generator from its printed rules and re-checks coverage by brute force over all sorted k-tuples of primes up to a
bound: k = 5 up to 200, k = 6 up to 110, k = 7 up to 60), `expo.py` (exponent conditions).
