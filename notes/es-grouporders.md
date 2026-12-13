# Group-order shifts of p, and objects of ℚ(√−p) (Brief 124)

Branch `delegate/es-grouporders` (from `research-notes`). Labels: **[Lean]**, **[paper]**, **[computed]**,
**[computed, bounded]**, **[heuristic]**, **[literature, recalled]** (a published statement recalled here, not re-read).
Nothing here proves the conjecture or any new case. Data and scripts: `notes/es-grouporders-data/`.

## 0. Answer in short

* **Kill criterion: met, with one qualification.** Every group-order chart is a "divisor in a class" condition on one
  integer X = m·p + 1, and its failure is (up to a subset effect) "every prime factor of X lies in the kernel of the
  character (−m/·)", a sum-of-two-squares-type condition (§1.3) [paper]. The charts do complement one another
  mildly better than independence (union failure 0.64–0.79 × the stratified-independence prediction), but the deficit
  shrinks steadily as the null is matched on more small primes (0.64 → 0.70 → 0.79 for mod 11·13, ·17, ·19), so it is
  a local effect (a prime q > 12 divides at most one X_m) and not group structure [computed]. The union of all 13
  charts still fails for **482 hard p < 10⁹** and for **85 of the 10,349 hardest primes < 10¹¹ (0.82%)** [computed].
* **ℚ(√−p): no excess.** Class-group invariants of the prime above an admissible e (does it generate Cl(−4p)? its
  2-power class relative to the least admissible e₀?) and of h(−4p) (8 | h, 16 | h, 3 | h, 5 | h, 7 | h) show no
  dependence on witness existence: CMH z between −0.6 and +1.6 on 420,496 (p, e) pairs and 38,012 primes; a placebo
  gives z = −0.7. The one signal (L(1, χ₋₄ₚ) large ⇒ smaller e₁, z = 2.7 after matching on n₂(p)) is the residue
  information about small primes that L(1) encodes, i.e. ℚ(√p)-information (Proposition 1's territory) [computed].
* **Square test: passed exactly, as it must be.** Every chart firing is a Lean-valid CondII/CondI instance (checked,
  §1.4), so no chart fires on an odd square: 0 of 7,227 squares s² < 10⁹, gcd(s, 210) = 1 [paper + computed].
* **Literature [recalled]:** the only per-prime theorem tying 𝔽_p*/𝔽_{p²}*/cyclotomic structure to the prime factors of
  Φ_k(p) is the classical one (q | Φ_k(p), q ∤ k ⇒ q ≡ 1 mod k; Bang–Zsigmondy primitive divisors). Nothing about the
  residue classes of the prime factors of p ± 1 for a single p is known beyond congruences. Deuring: dropped (§1.5).

## 1. The charts [paper; checked]

### 1.1 Two linear readings of every solution

From the project's definitions (CondFamilies.lean): CondII(e, a, p): p + e = 4·a·d·k with e | a + d; CondI(e, a, p):
e·p + 1 = 4·a·d·k with e | a + d. Put a + d = c·e.

* **Type II, reading II(c, a):** c·p + a = d·(4akc − 1). Proof: 4akc·d = c(p + e) = cp + a + d. Conversely, if
  c·p + a has a divisor f ≡ −1 (mod 4ac), put d = (cp + a)/f; then d ≡ −a (mod c) **automatically** (reduce mod c), and
  e = (d + a)/c, k = (f + 1)/(4ac) give CondII(e, a, p). So **Type II ⟺ some c·p + a has a divisor ≡ −1 (mod 4ac).**
* **Type I, reading I(a, c):** a·p + c = d·(4akc − p). Proof: 4akc·d = c(ep + 1) = (a + d)p + c. Conversely a divisor
  g of a·p + c with g ≡ −p (mod 4ac) gives d = (ap + c)/g, again d ≡ −a (mod c) automatically, e = (a + d)/c.
* **Type II, quadratic reading:** (4akc − 1)(4dkc − 1) = 4kc²·p + 1, so 4Kc²·p + 1 has a divisor ≡ −1 (mod 4Kc);
  conversely such a divisor gives a, d with c | a + d automatically.
* All readings factor a **positive** shift M·p + r (M, r ≥ 1). **p − 1 and 2p − 1 are never the factored integer of a
  Type I/II solution**: there is no chart for them.

### 1.2 The group-order charts

For X = m·p + 1 the readings are IIlin (II(c = m, a = 1): divisor ≡ −1 mod 4m; this is Brief 65's
`condII_one_iff` form m·p + 1 = (4km − 1)(em − 1)), Ilin (I(a = m, c = 1): divisor ≡ −p mod 4m), IIquad (if 4 | m,
for each m = 4Kc²: divisor ≡ −1 mod 4Kc) and Idir (if m ≡ 3 mod 4: CondI(m, a, p) for some a).

* **m = 1 (p + 1 = |torus of 𝔽_{p²}|):** IIlin = Ilin: p + 1 has a divisor ≡ 3 (mod 4). For p ≡ 1 (mod 8), (p+1)/2 is
  odd, so: **fires ⟺ (p + 1)/2 has a prime factor ≡ 3 (mod 4)**; fails ⟺ (p+1)/2 is a sum of two coprime squares.
* **m = 2:** IIlin = Ilin (since −p ≡ −1 mod 8): 2p + 1 has a divisor ≡ 7 (mod 8). As 2p + 1 ≡ 3 (mod 8), this
  **fails ⟺ every prime factor of 2p + 1 is ≡ 1 or 3 (mod 8)** (= represented by x² + 2y²).
* **m = 3..12:** the four readings as above (computed directly from the divisors of m·p + 1).
* **Φ_k(p), 3 ≤ k ≤ 12.** For X ≫ p only the representation X = m·p + 1 with m = (X − 1)/p can occur (if c·p + a = X
  with a > 1 then a·c ≥ X − p − 1 > (X + 1)/4, too large for a divisor ≡ −1 mod 4ac). Then: IIlin is impossible
  (a divisor ≡ −1 mod 4m forces a cofactor ≡ −1 mod m, so X ≥ (4m − 1)(m − 1) > mp + 1 once m ≥ p − 1); Ilin is
  impossible (it forces m | p·d + 1 with d ≤ p/3, false for m ≳ p², and checked by hand for k = 3, 4, 6); Idir needs
  m ≡ 3 (mod 4) but m ≡ Φ_k(1) − 1 ∈ {0, 1, 2} (mod 4). Only IIquad is left, for k ∈ {5, 6, 10, 12}; for k = 5, 10, 12 a
  size bound (e·(c − ¼) ≤ p/4 + 1 with c ≳ p) excludes it. **So the only cyclotomic chart beyond p + 1 is Φ₆(p) =
  p² − p + 1, firing iff some c with 4c² | p − 1 gives a divisor ≡ −1 (mod (p − 1)/c).** It fired for p = 5, 17, 101,
  677 (all p < 3,000, all ≡ 1 mod 4; always with e = 3, a, d consecutive Fibonacci numbers) and **for none of the
  1,587,581 hard p < 10⁹** [computed]. Φ₁ = p − 1: no chart.

### 1.3 What a failure means [paper]

For a prime q | m·p + 1 with q ∤ 2m: p ≡ −m⁻¹ (mod q), so (q/p) = (p/q) = (−m/q). **The residue character of every
prime factor of X_m is fixed by its class mod 4m**, independently of how many small residues p has. Proposition 1
(Brief 120) says a firing needs some q | X with (q/p) = −1, i.e. (−m/q) = −1. So chart m fails whenever every prime
factor of m·p + 1 is in the kernel of (−m/·) (the analogue of obstruction R; m = 1: q ≡ 1 mod 4; m = 2: q ≡ 1, 3 mod
8), and otherwise only by a subset effect. Failure sets are norm-form / sum-of-two-squares sets: each has density
≍ (log p)^(−1/2) heuristically, and a fixed finite union cannot cover all p under Schinzel-type heuristics [heuristic].
Mordell's classes make 3, 5, 7 residues, so for hard p a factor 3, 5 or 7 of X_m is always in the kernel; this is why
charts fail more often for hard p (52%) than for the control (39%) and still more for the hardest (67%).

### 1.4 Check against the Lean definitions [computed, bounded]

`verify.py`: for all n ≡ 1 (mod 4) in [5, 2000) (composite n included): the set of CondII triples (e, a, d) equals the
set produced by the II(c, a) reading (10,818 triples, set equality); every CondI triple with e < min(4n, 400) satisfies
the I(a, c) identity and every I-reading instance is CondI-valid (17,114 triples); 6,320 group-order chart firings
(IIlin, Ilin, IIquad for m ≤ 12) each give a Lean-valid triple. 0 failures. `cyclo_check.py`: all Type II solutions of
the 211 primes p ≡ 1 (mod 4) below 3,000 (6,376 solutions): the only hits with 4Kc² = (Φ_k(p) − 1)/p are the four Φ₆
cases above.

### 1.5 Elliptic curves (Deuring) [paper; literature recalled]

Every N = p + 1 − a with |a| ≤ 2√p is #E(𝔽_p) for some E (Deuring). By §1.1 such an N is a factored integer only as
c·p + r with c = 1, r = 1 − a ≥ 1, i.e. N = p + e with e ≤ 2√p + 1: the ordinary Type II integers. Since every value
occurs, the curve structure adds no constraint on the factors. Dropped, as the brief expected.

## 2. Failure sets and complementarity [computed]

Hard primes 10³ < p < 10⁹: 1,587,581; control: every third prime ≡ 1 (mod 24) outside Mordell's classes (1,589,113).

| chart (X) | p+1 | 2p+1 | 3p+1 | 4p+1 | 5p+1 | 6p+1 | 7p+1 | 8p+1 | 9p+1 | 10p+1 | 11p+1 | 12p+1 | Φ₆ |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| fail, hard | 51.1% | 52.0 | 49.4 | 48.5 | 47.7 | 55.8 | 49.8 | 50.3 | 60.4 | 69.9 | 36.4 | 57.1 | 100 |
| fail, control | 39.0% | 26.0 | 32.5 | 37.2 | 22.5 | 60.5 | 24.3 | 25.2 | 54.6 | 63.3 | 31.8 | 53.9 | 100 |

* **Union of all charts fails** for 482 hard p (0.030%); control: 0. By size: 0.17%, 0.088%, 0.050%, 0.027% for
  [10³,10⁶), [10⁶,10⁷), [10⁷,10⁸), [10⁸,10⁹) — roughly halving per decade, never zero. List:
  `union-failures-hard-1e9.txt`.
* **Against independence** (exact stratified permutation, 30 shuffles; strata p mod 840 × size band × p mod q):
  obs/null = 0.75 (no q), 0.56 (11), 0.64 (11, 13), 0.70 (11, 13, 17), 0.79 (11, 13, 17, 19). Pairwise lifts are all
  0.99–1.00; the deficit is the product of many tiny negative pairwise dependences, which matching on more small
  primes removes step by step. Mechanism: a prime q > 12 divides at most one X_m, so a factor q in the useful class
  mod 4m helps exactly one chart [paper].
* **The ordinary charts do the opposite:** the charts "witness at e" (e = 11, 15, …, 47; same 352,028 hard p in
  [10⁸, 10⁹)) fail jointly 2.1–2.2 × more than independence (5 vs 2.3; residue-richness is a common cause), while each
  single e-chart fails less often (33% vs 52%). Group-order charts are blind to the residue-richness of p (§1.3) but
  individually weaker; their union is the weaker cover.
* **Hardest primes** (`notes/per-prime-data/extremes.tsv`, the 10,349 hardest < 10¹¹): single-chart failure 67%,
  union fails for 85 (0.82%), on average 3.95 charts fire. Every one of these primes has a witness (computed, Brief 42).

## 3. Literature [recalled; not re-read]

* Cyclotomic: a prime q | Φ_k(p) with q ∤ k has ord_q(p) = k, so q ≡ 1 (mod k); Bang–Zsigmondy give a primitive
  prime divisor for k ≥ 3 (except 2⁶ − 1). This is the only structural statement about single values, and §1.2 shows
  that the Φ_k(p) are not chart integers except Φ₂ and (degenerately) Φ₆.
* p ± 1: nothing per-prime beyond q | p + 1 ⟺ p ≡ −1 (mod q). Results on the prime factors of p ± 1 (Erdős–Pomerance,
  Fouvry, Baker–Harman on shifted primes, Goldfeld on largest prime factors) are all averages over p, the same
  "almost all" barrier as CORE §3.
* ℚ(√−p): Rédei (4 | h(−4p) for p ≡ 1 mod 8) and Barrucand–Cohn (8 | h(−4p) ⟺ p = x² + 32y²) are criteria in terms
  of p's own representations, i.e. information about p; no theorem gives prime factors of p + e or e·p + 1.

## 4. Objects of ℚ(√−p) as witness sources [computed]

Primes ℓ inert in ℚ(√p) but split in ℚ(√−p) are exactly the admissible e (e ≡ 3 mod 4, (p/e) = −1), so ℚ(√−p) does see
them and Proposition 1 does not rule it out. Test (`qf.c`, `qf_analyse.py`): all 18,143 hard p in [10⁶, 10⁷) and
19,869 sampled from [10⁷, 10⁸); h(−4p) by reduced forms (checked: h(−68) = 4, h(−164) = 8, h(−356) = 12), Gauss
composition (Cohen 5.4.7); for every admissible prime e < 200 the class [𝔢] of the prime form above e, its order, and
for t = v₂(h) ≥ 3 its 2-power class relative to e₀ (u mod 8 up to sign); witness at e = CondII or CondI for some a.
CMH tests stratified by (e, decade):

| feature | n(F=1) | witness rate F=1 / F=0 | z |
|---|---|---|---|
| [𝔢] generates Cl(−4p) (2-part is always cyclic and full) | 320,709 | 0.547 / 0.543 | 1.07 |
| [𝔢] in the same 2-power class as [𝔢₀] (t ≥ 3) | 95,969 | 0.513 / 0.514 | −0.52 |
| 8 \| h | 210,634 | 0.546 / 0.546 | 0.34 |
| 16 \| h | 103,585 | 0.545 / 0.546 | −0.55 |
| 3 \| h | 180,359 | 0.546 / 0.546 | −0.42 |
| placebo (p mod 840 ∈ {1, 121, 169}) | 210,882 | 0.546 / 0.547 | −0.71 |

Prime level (e₁ = least e with a witness; stratified by decade, p mod 840 and n₂(p)): 8 | h z = 0.5, 16 | h 1.6,
3 | h −0.1, 5 | h −0.5, 7 | h 0.6; h/√p above median (L(1, χ) large) z = 2.7 (mean e₁ 4.51 vs 4.76). L(1, χ₋₄ₚ) is
an Euler product over (−4p/q) = (−1/q)(q/p), so it re-encodes the count of small non-residues beyond n₂ — information
about p, not a source of non-residue factors of N_T(e). **No excess from ℚ(√−p).**

## 5. Not done

* Charts m·p + r with r > 1 and small m (e.g. 3p + 2) were not measured; they are not group orders.
* The permutation refinement stopped at mod 19; the e-chart comparison used e ≤ 47 only.
* Φ₆ on the hardest primes > 4.3·10⁹ (needs 128-bit factoring).
