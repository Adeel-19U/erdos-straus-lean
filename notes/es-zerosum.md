# Zero-sum / subset-product theory for the subset effect (Brief 113)

Branch `delegate/es-zerosum` (from `research-notes`). Data and scripts: `notes/es-zerosum-data/`.
Labels as in RULES.md. Nothing here proves anything about the conjecture.

**Verdict: kill.** The subset effect is exactly a ±-weighted subsequence-product problem in (ℤ/e)ˣ with
target −1. For that target there is no logarithmic constant of Davenport type: the best possible
"length" theorems are linear in e (or fail outright), and the best "spread" theorem (Balandraud) needs
≈ √(e/2) distinct residue classes among the prime factors. The prime factors of (p + e)/4 number about
log log p (≈ 3–5 in the data), so the deterministic thresholds are met only at e ≤ 31 (Kneser form) or
at safe primes e ≤ 83 (Balandraud form), never at the e that hard primes need. What actually produces
witnesses is the random-like size of the ratio set, τ(N²)/2 against |H|, which is a counting heuristic,
not a theorem. Combining several e does not help (§5). Zero-sum theory moves the difficulty into the
input (many, spread prime factors of one shifted prime, for every p), which is CORE §7's Linnik-type wall.

## 1. Exact formulation [paper, elementary; computed check]

Let T ∈ {I, II}, e ≡ 3 (mod 4), N = N_II = (p + e)/4 or N_I = (ep + 1)/4.

* **Lemma 1.** gcd(N, e) = 1 for both kinds (4N_II = p + e gives gcd | p, and p ∤ e; 4N_I = ep + 1 gives
  gcd | 1). So every divisor of N is a unit mod e, also for composite e.
* **Lemma 2.** {a·d⁻¹ mod e : a·d | N} = R(N) := {∏ q^{j_q} : |j_q| ≤ v_q(N)}. (Given exponents α, δ ≥ 0
  with α + δ ≤ k, the difference α − δ takes every value in [−k, k].) Equivalently R(N) = Σ±(S_N), the set
  of ±1-weighted subsequence products of the sequence S_N of prime factors of N **with multiplicity**.
* **So: a witness of kind T with this e exists (any a) ⟺ −1 ∈ Σ±(S_N).** |R(N)| ≤ τ(N²) = ∏(2k_q + 1).

Check [computed]: the least e with −1 ∈ R(N) reproduces the least Type II and Type I e of
`notes/per-prime-data/extremes.tsv` for all 10,349 primes there (10⁹–10¹¹), 0 mismatches.

Note the target is −1, not the identity: ratio 1 means a ≡ d, and a + d ≡ 2a ≢ 0. Zero-sum theorems
produce the identity; this is the root of the problem (§3).

## 2. Structure at a prime e ≡ 3 (mod 4) [paper]

G = (ℤ/e)ˣ is cyclic of order 2m with m = (e − 1)/2 odd. QR is the unique subgroup of index 2 and is the
odd-order part; −1 is the unique involution and a non-residue.

* **Lemma 3.** A subgroup H contains −1 ⟺ |H| is even ⟺ H ⊄ QR. So −1 ∈ ⟨S_N⟩ iff N has a prime factor
  that is a non-residue mod e.
* **At an admissible e** ((p/e) = −1, Type II) N has such a factor (CORE §7: (N/p) = −1 and (q/e) = (q/p)).
  So at admissible e the generated subgroup **always** contains −1; the subset effect is purely a
  length / exponent-box effect, never subgroup containment. Data: ⟨S_N⟩ = G in 84–100% of cases (table §4).
* **Parity form.** Replace each non-residue factor g by −g ∈ QR ≅ ℤ/m. Then −1 ∈ Σ±(S) ⟺ there is a
  ±-weighted zero-sum in ℤ/m using an odd number of (flipped) non-residue terms (with multiplicity).

## 3. Literature, and the right statements for target −1

Recalled, with the key statements checked against abstracts:

* Davenport constant D(C_n) = n; Olson: D(G) for p-groups; Erdős–Ginzburg–Ziv s(C_n) = 2n − 1; survey
  Gao–Geroldinger (Expo. Math. 2006). All are zero-sum (target identity), unweighted.
* ±-weighted Davenport constant: D±(C_n) = ⌊log₂ n⌋ + 1 (Adhikari–Chen–Friedlander–Konyagin–Pappalardi,
  Discrete Math. 2006, pigeonhole); general G: Adhikari–Grynkiewicz–Sun, Marchan–Ordaz–Schmid (arXiv
  1308.3316). These give a ±-zero-sum, i.e. a/d ≡ 1: **useless here**, since ratio 1 never gives a + d ≡ 0.
* Cauchy–Davenport, Kneser's theorem (the growth tool below).
* Erdős–Heilbronn, proved by Dias da Silva–Hamidoune 1994 (|h^∧A| ≥ min(p, h|A| − h² + 1)); Olson 1975 and
  **Balandraud 2012** (Israel J. Math., arXiv 0907.3492): A ⊆ ℤ/p with A ∩ (−A) = ∅ has
  |Σ(A)| ≥ min(p, 1 + |A|(|A| + 1)/2), Σ(A) including the empty sum.

For target −1 the length question has a sharp, negative answer:

**Proposition 4 [paper, complete; computed checks].** Let e ≡ 3 (mod 4) be prime, m = (e − 1)/2.
1. If m is composite, there are arbitrarily long sequences containing a non-residue with −1 ∉ Σ±(S):
   take K a proper non-trivial subgroup of QR, a non-residue n ∉ −K (exists: −K has |K| < m elements),
   then S = n, k, k, k, … with k ∈ K; Σ±(S) ⊆ K ∪ nK ∪ n⁻¹K ∌ −1. (Computed: e = 43, n = 3, 500 copies of
   k = 4: −1 not hit.)
2. If m is prime (safe prime e): every sequence of ≥ m elements ≢ 1 containing a non-residue hits −1, and
   m − 1 copies of a generator do not. So the exact length threshold is Ω′ ≥ (e − 1)/2, Ω′ counting
   prime factors ≢ 1 (mod e) with multiplicity. (Proof: Theorem Z with K ∈ {1, QR}. Computed: exhaustive
   for e = 7, 11; 2·10⁵ random sequences for e = 23, 47; 0 failures.)

So no theorem of the shape "length ≥ L(G), not in a coset of a proper subgroup ⇒ −1 is a product" with L
sublinear exists; with composite m none exists at all without per-subgroup conditions. The right general
form is:

**Theorem Z (Kneser certificate) [paper; proof below; computed: 0 violations in 3.03·10⁶ cases].**
G finite abelian, S = g₁ … g_L, c_i(K) = |{g_i⁻¹K, K, g_iK}| − 1. If for every subgroup K ∌ −1
  Σ_i c_i(K) ≥ [G : K] − 1,
then −1 ∈ Σ±(S). For prime e: K runs over odd-order subgroups, c = 0 if g ∈ K, 1 if g ∈ −K, 2 otherwise.

*Proof.* Σ±(S) = B₁ ⋯ B_L with B_i = {g_i⁻¹, 1, g_i}. Kneser (iterated): with K = stab(Σ±(S)),
|Σ±(S)| ≥ Σ|B_iK| − (L − 1)|K| = |K|(1 + Σ c_i). If −1 ∉ Σ±(S) then −1 ∉ K and, Σ±(S) being K-periodic,
it misses the whole coset −K, so |Σ±(S)| ≤ |G| − |K|. Hence Σ c_i ≤ [G : K] − 2. ∎

At K = {1} this needs 2Ω′ ≳ φ(e) − 1: linear in e.

**Theorem B (Balandraud certificate) [paper, from Balandraud + Cauchy–Davenport; computed: 0 violations].**
Safe prime e. If S has a non-residue and k distinct residue classes ≠ 1, no two mutually inverse, with
k(k + 1) + 1 ≥ m, then −1 ∈ Σ±(S). (In ℤ/m: Σ±(A) = Σ(A) − Σ(A), so |Σ±(A)| ≥ min(m, k(k + 1) + 1) = m;
then n·r = −1 for r = −n⁻¹ ∈ QR.) Threshold ≈ √(e/2) distinct, spread factors; only for safe primes
(for composite m, per-subgroup conditions as in Theorem Z come back).

## 4. Measured on hard primes [computed]

Inputs: 20,000 random hard primes < 10⁹ (`sample-1e9.txt`, seed 113) and the 10,349 primes of
`extremes.tsv` (10⁹–10¹¹, the hardest by least e / least ab). Every e ≡ 3 (mod 4), 3 ≤ e ≤ 199, both
kinds: 3,034,900 (p, e, kind) cases (`zs.c`). Type II, admissible prime e, random sample:

| e | hit % | Z cert % | B cert % | mean Ω | mean ω | mean τ(N²) | 2Ω ≥ e − 2 % | ⟨S⟩ = G % | model % |
|---|---|---|---|---|---|---|---|---|---|
| 11 | 94.5 | 28.8 | 64.1 | 4.08 | 3.43 | 103 | 33.6 | 100 | 94.0 |
| 19 | 66.5 | 0.01 | – | 3.08 | 2.86 | 52 | 0.01 | 92.8 | 67.0 |
| 23 | 98.1 | 1.43 | 42.1 | 5.47 | 3.96 | 239 | 1.47 | 100 | 96.5 |
| 31 | 84.1 | 0.02 | – | 4.98 | 3.79 | 218 | 0.04 | 95.3 | 85.9 |
| 43 | 20.4 | 0 | – | 2.15 | 2.12 | 17 | 0 | 83.7 | 23.1 |
| 83 | 41.2 | 0 | 0 | 3.95 | 3.35 | 93 | 0 | 100 | 41.6 |
| 163 | 4.9 | 0 | – | 2.19 | 2.15 | 18 | 0 | 85.2 | 6.7 |
| 199 | 37.3 | 0 | – | 5.02 | 3.80 | 222 | 0 | 100 | 39.4 |

(– : e not a safe prime. "model": mean of min(1, τ(N²)/(2|⟨S⟩|)). Full tables:
`stats-*.txt`, `extra-*.txt`.)

* **Certificates die at small e.** Over all 3.03·10⁶ cases: the largest e with a Theorem Z certificate is
  31; with a Theorem B certificate 59 (sample) / 83 (extremes, 11 cases). Over admissible prime e < 200,
  Z certifies 1.38% (sample) and 0.04% (extremes), B 4.98% / 0.63%; the hit rate is 50% / 47%.
* **Hard primes are exactly the uncertified ones.** Extremes with least witness e ≥ 43 (any kind): 297;
  certified at some e < 200: 6; certified at an e ≤ their least e: 1. With least e 23–39: 123/716 and 101.
* **The random-set model fits.** At each admissible e the hit rate ≈ τ(N²)/(2|⟨S⟩|) (model column; on the
  extremes the hit rate is lower at small e, the selection effect). Witnesses come from the abundance of
  ratios, ~3^ω, not from structure.
* **Even maximised over e.** Mean over primes of max_{admissible e < 200} ω(N_e): 5.34 (sample), 5.41
  (extremes); largest Ω seen 23.

## 5. Combining several e [paper]

1. **Different e give different integers.** N_e = (p + e)/4 changes with e, so the e's give unrelated
   sequences, and success is an OR over them. Zero-sum theorems are about one sequence; they give no
   amplification across independent sequences. Only a probabilistic count does (Brief 66's model).
2. **One modulus E = ∏ e_i** (condition a + d ≡ 0 mod E for a single N = (p + E)/4) is an AND over the
   components with the same exponent vector, in a group of order φ(E): every threshold above gets worse.
3. **Forcing factors by CRT** (e ≡ −p mod 4Q, Q = q₁⋯q_r, so all q_i | N_e) guarantees only e ≤ 4Q, i.e.
   r ≈ log e / log log e forced factors, below √(e/2) for every e. Asking the forced small primes to give
   −1 means e | (∏_{I} q_i + ∏_{J} q_j) together with e ≡ −p mod 4Q: this is the polynomial witness
   family (Mordell / G_ℓ), which the Lean square wall (`no_poly_of_unit_square`) kills.

## 6. The gap, quantified [paper + heuristic]

The needed e is unbounded (Schinzel's H, Lean `prop3`); observed least-e records are 71 (< 10¹¹) and 87
(< 10¹²); Brief 66's model puts the record e near (log p)^{1.39} [heuristic].

| p | log log p | record-size e ≈ (log p)^{1.39} | Theorem B needs ω ≳ √(e/2) | Theorem Z needs Ω ≳ e/2 |
|---|---|---|---|---|
| 10⁹ | 3.0 | 68 | 5.8 (distinct, spread) | 34 |
| 10¹² | 3.3 | 101 | 7.1 | 50 |
| 10²⁰ | 3.8 | 205 | 10.1 | 103 |
| 10¹⁰⁰ | 5.4 | 1921 | 31.0 | 960 |

Even the best case needs (log p)^{0.69} spread prime factors of one shifted prime, against
ω ≈ log log p; and to supply it for **every** p one must show that some (p + e)/4 with e small has many
prime factors in spread residue classes mod e, which is a per-prime statement about prime factors of
shifted primes in classes, i.e. CORE §7's open Linnik-type problem. **Kill criterion met.**

Small positive by-products: the exact reformulation (Lemma 2), Proposition 4 (no sublinear threshold
for target −1; exact threshold (e − 1)/2 at safe primes), and the two certificates. None is formalised.

## Reproduce

    gcc -O3 -march=native -o zs notes/es-zerosum-data/zs.c
    cd notes/es-zerosum-data
    ./zs 199 < sample-1e9.txt > s.txt; ./zs 199 < extremes-p.txt > x.txt   # ~2 min each, 2 cores
    python3 analyse.py validate x.txt; python3 analyse.py stats s.txt; python3 extra.py s.txt
    python3 smallcheck.py

`zs` writes a line per (p, e, kind): p e kind jacobi(p,e) Ω ω τ τ(N²) |⟨S⟩| hit Zcert Bcert #nonres
(certificates −1 when not computed); it prints any certificate without a hit to stderr (none occurred).
Per-prime summaries: `per-prime-*.tsv.gz`.
