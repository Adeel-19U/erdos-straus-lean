# Class B for almost all τ: the sieve over Theorem 4's forms (Brief 92)

Follows `notes/nonsq.md` (Brief 64: (★), Lemma 1, S(a, c), Theorem 3 sketch) and `notes/nonsq-b.md` (Brief 68: the
eleven full residues, Theorem 4). Labels: **paper** (argument written here, not formalised), **computed** (exact),
**computed-bounded**, **heuristic**. Nothing here is in Lean. Open-list item 14.

Programs (in `scripts/analysis/`), data in `notes/classB-sieve-data/`:

    gcc -O3 -march=native -o cbs scripts/analysis/classb_sieve.c -lm && ./cbs 9 /tmp/l9.txt   # 90 s -> survivors-1e9.txt
    python3 scripts/analysis/classb_sieve_check.py 1000000 /tmp/l9.txt                       # 30 s, independent check
    gcc -O3 -o cbw scripts/analysis/classb_W.c -lm && ./cbw 9                                 # 3 min -> W-1e9.txt
    python3 scripts/analysis/classb_kappa.py                                                  # 30 s -> kappa.txt
    xargs python3 scripts/analysis/nonsq_extra.py < /tmp/l9.txt                               # 1 min (sympy) -> survivors-resolved-1e9.txt.gz

## 0. Summary

| | statement | status |
|---|---|---|
| Thm 5 | #{τ ≤ x : τ has no exceptional prime} ≪ x/(log x)^{11/2}, using only the eleven forms qτ + p of Theorem 4 (prime factors, not Jacobi symbols). In particular the class-B non-squares without an exceptional prime number O(x/(log x)^{11/2}) = o(x) | paper (large sieve + Mertens in progressions; full proof §2; effective constant, not computed) |
| Thm 6 | the same with exponent κ(R) = 11/2 + Σ \|S(a, c)\|/φ(4ac) for any finite set of extra pairs; κ = 12.0, 29.5, 59.8, 106.2 for 4ac ≤ 10², 10³, 10⁴, 10⁵, and κ → ∞. So O_A(x/(log x)^A) for every A | paper (Brief 64's Thm 3, now written out); κ values computed |
| Comp 1 | class-B non-squares ≤ X surviving the eleven-form sieve: 1, 5, 25, 146, 834, 4,507, 25,160 for X = 10³ … 10⁹ (fraction of class B 4.6·10⁻³ → 1.0·10⁻⁴); no class-A τ survives | computed (C sieve; independent Python check with explicit (★) tuples to 10⁶) |
| Comp 2 | every non-square τ ≤ 10⁹ has an exceptional prime (extends Brief 64's 10⁸) | computed-bounded (sieve hits by Thm 4, the 25,160 survivors by an explicit (★) tuple, all with 4ac ≤ 120) |
| Rate | W(X)·(log X)^{11/2} = 38.37 ± 0.01 for X = 10³ … 10⁹ (Mertens step, numerically); survivors/W(X) still rising (18 → 46), local exponent of log X 3.6 → 5.0, consistent with 11/2 approached slowly | computed; the reading is heuristic |
| Open | class B for every τ (unchanged; `nonsq-b.md` §3 no-go) | open |

So the converse of Brief 55 now holds **for almost all τ with an explicit power saving (log x)^{−11/2}**, with a proof that
only uses the eleven explicit forms of Theorem 4, and with every power of log by adding fixed pairs. It does not give any
individual τ.

## 1. Set-up

Let R be the eleven full residues r = p/q ∈ {1, 2, 1/2, 4, 1/4, 3, 1/3, 7, 1/7, 15, 1/15} and χ_r = (−pq/·), a real
non-principal character (−pq ∈ {−1, −2, −4, −3, −7, −15}, none a square; as a character of odd primes it has modulus
dividing 4pq). For an odd prime ℓ put

  Ω(ℓ) = {−p·q⁻¹ mod ℓ : r = p/q ∈ R, ℓ ∤ pq, χ_r(ℓ) = −1},  ω(ℓ) = |Ω(ℓ)|.

**Lemma 1.** (a) If τ mod ℓ ∈ Ω(ℓ), then ℓ is an exceptional prime of τ.
(b) Ω(ℓ) consists of quadratic non-residues mod ℓ, so ω(ℓ) ≤ (ℓ − 1)/2.
(c) Let D = 3·5·7·∏(pq′ − p′q) over pairs of distinct r, r′ ∈ R (all differences are non-zero). For ℓ ∤ 2D,
ω(ℓ) = Σ_{r∈R} (1 − χ_r(ℓ))/2.

*Proof.* (a) τ ≡ −p/q (mod ℓ) means ℓ | qτ + p. Since χ_r(ℓ) = −1 and r is full (`nonsq-b.md`, Proposition), ℓ ∈ P_r, i.e.
ℓ is exceptional for every τ ≡ −p/q (mod ℓ), with the explicit (★) solution of the Proposition and Lemma 1 of `nonsq.md`.
(b) −p/q ≡ −pq·q⁻² is a square mod ℓ iff (−pq/ℓ) = 1. (c) For ℓ ∤ 2D every r has ℓ ∤ pq, and the eleven residues −p/q
are distinct mod ℓ. ∎

Exceptional primes are odd by definition, so "an odd exceptional prime" in the brief is the same thing.

Let A(x) = {τ ≤ x : τ mod ℓ ∉ Ω(ℓ) for every odd prime ℓ}. By Lemma 1(a), every τ ≤ x without an exceptional prime is in
A(x). (Every square is in A(x), by Brief 55; so is every τ the full computation of `nonsq.md` §5 needed extra pairs for.)

## 2. Theorem 5 (paper)

**Theorem 5.** |A(x)| ≪ x/(log x)^{11/2}. Hence #{τ ≤ x : τ has no exceptional prime} ≪ x/(log x)^{11/2}, and the same
holds for the non-square τ ≤ x in class B (τ ≡ 1 (mod 8), 4 (mod 16), 0 (mod 16)). The implied constant is effective.

*Proof.* **Step 1 (large sieve).** Arithmetic form of the large sieve: if a set of integers in an interval of length N
avoids ω(ℓ) < ℓ residue classes mod ℓ for every prime ℓ, then for every Q ≥ 1 its size is at most (N + Q²)/L(Q), with
L(Q) = Σ_{q≤Q} μ²(q) ∏_{ℓ|q} ω(ℓ)/(ℓ − ω(ℓ)). References: Montgomery, "A note on the large sieve", J. London Math. Soc. 43
(1968) 93–98 (the arithmetic form); Montgomery–Vaughan, "The large sieve", Mathematika 20 (1973) 119–134, Theorem 1
(constant N − 1 + Q² in the analytic inequality) and Corollary 1 (arithmetic form); the statement with N + Q² is quoted as
Theorem 15 of arXiv:2512.01087 (Appendix A), derived there from MV's Corollary 1 with MV's (1.4) in place of (1.6).
I checked the statement through that quotation, not in MV's paper itself; any constant C(N + Q²) suffices here. Set ω(2) = 0 and apply it with N = x, Q = √x
(Lemma 1(b) gives ω(ℓ) < ℓ):

  |A(x)| ≤ 2x / L(√x).

**Step 2 (lower bound for L; elementary).** Let g be multiplicative on squarefree odd q with g(ℓ) = ω(ℓ)/ℓ ≤ ω(ℓ)/(ℓ − ω(ℓ)).
For z ≥ 3 let P(z) = ∏_{2<ℓ<z} ℓ and G(z) = Σ_{q|P(z)} g(q) = ∏_{2<ℓ<z} (1 + ω(ℓ)/ℓ). Then

  L(Q) ≥ Σ_{q|P(z), q≤Q} g(q) = G(z) − T,  T = Σ_{q|P(z), q>Q} g(q) ≤ (1/log Q) Σ_{q|P(z)} g(q) log q.

Writing log q = Σ_{ℓ|q} log ℓ and q = ℓm,

  Σ_{q|P(z)} g(q) log q = Σ_{ℓ<z} g(ℓ) log ℓ · Σ_{m|P(z)/ℓ} g(m) ≤ G(z) Σ_{ℓ<z} ω(ℓ) log ℓ/ℓ ≤ 11·G(z)·(log z + 2),

using ω(ℓ) ≤ 11 and Mertens' first theorem in the form Σ_{p≤z} log p/p ≤ log z + 2 (Mertens 1874; explicit versions
in Rosser–Schoenfeld, Illinois J. Math. 6 (1962) 64–94, §3; theorem number not checked). Take z = Q^{1/44}: then
T ≤ (1/4 + 22/log Q)·G(z) ≤ G(z)/2 once log Q ≥ 88, so L(Q) ≥ G(z)/2.

**Step 3 (Mertens in progressions).** log G(z) ≥ Σ_{2<ℓ<z} ω(ℓ)/ℓ − ½ Σ ω(ℓ)²/ℓ² ≥ Σ_{2<ℓ<z} ω(ℓ)/ℓ − 13
(ω² ≤ 121, Σ_{ℓ≥3} 1/ℓ² < 0.21). By Lemma 1(c), up to the finitely many ℓ | 2D (an O(1) change),

  Σ_{ℓ<z} ω(ℓ)/ℓ = (11/2) Σ_{ℓ<z} 1/ℓ − ½ Σ_{r∈R} Σ_{ℓ<z} χ_r(ℓ)/ℓ + O(1) = (11/2) log log z + O(1),

because Σ_{p≤z} 1/p = log log z + O(1) (Mertens) and Σ_{p≤z} χ(p)/p = O(1) for each non-principal χ, which follows from
Mertens' theorem for progressions, Σ_{p≤z, p≡b (k)} 1/p = log log z/φ(k) + O_k(1) (Williams, "Mertens' theorem for
arithmetic progressions", J. Number Theory 6 (1974) 353–359, Theorem 1, taking logarithms of the product form). All O(1)
here are effective (fixed moduli, no Siegel zero issue). So G(z) ≫ (log z)^{11/2} = 44^{−11/2}(log Q)^{11/2}.

**Conclusion.** |A(x)| ≤ 2x/L(√x) ≤ 4x/G(x^{1/88}) ≪ x/(log x)^{11/2}. The class-B statement is the restriction. ∎

*Remarks.* (1) Class B plays no role in the proof: the eleven conditions are at odd primes. Class A τ in fact never lie in
A(x) (Theorem 2 of `nonsq.md` forces a prime of Ω for r ∈ {1, 2, 1/2}); A(x) lives in class B and, inside class B, in the
≈ 10.6% where every Jacobi symbol of Theorem 4 is +1 (computed: every survivor in §4 is class B). This is a reciprocity
constraint the sieve bound does not see; it changes only the constant.
(2) The exponent 11/2 is the sieve dimension: each full residue removes the primes of one half-set of classes (Landau's
x/√(log x) per form), and distinct forms share no prime beyond 2D, so the eleven halves add.
(3) Step 3 checked numerically [computed, `W-1e9.txt`]: Σ_{2<ℓ≤X} ω(ℓ)/ℓ − 5.5 log log X = −4.31 for every X = 10³ … 10⁹,
and W(X) = ∏ (1 − ω(ℓ)/ℓ) satisfies W(X)·(log X)^{5.5} = 38.23, 38.38, 38.38, 38.38, 38.37, 38.37, 38.37.

## 3. Theorem 6: any power of log (paper; Brief 64's Theorem 3 written out)

Add to R a finite set P of coprime pairs (a, c) whose ratios a/c are not among the eleven. For an odd prime ℓ, put into
Ω(ℓ) also the residues −a·c⁻¹ mod ℓ for (a, c) ∈ P with ℓ ∤ 2ac and ℓ mod 4ac ∈ S(a, c) = {−d mod 4ac : d | a + c,
gcd(d, 4ac) = 1}. Then:

* (a) holds: ℓ | a + τc and ℓ ≡ −d (mod 4ac) with d | a + c is Lemma 1 of `nonsq.md` with Z = ℓ (μ = (a + τc)/ℓ,
  k = (ℓ + d)/(4ac), b = (a + c)/d), and ℓ ∤ τ since ℓ ∤ a;
* (b) holds by Brief 55 through Lemma 1 (S(a, c) ⊆ NR(a, c), `nonsq.md` §3), so ω(ℓ) < ℓ;
* (c) becomes: for ℓ larger than every a, c and every cross difference, ω(ℓ) = Σ_R (1 − χ_r(ℓ))/2 + Σ_P 1[ℓ mod 4ac ∈ S(a, c)].

Steps 1–3 go through verbatim with 11 replaced by |R| + |P| in Step 2 (z = Q^{1/(4(11+|P|))}) and with Mertens in
progressions mod 4ac in Step 3. So

**Theorem 6.** #{τ ≤ x : τ has no exceptional prime} ≪_P x/(log x)^{κ(P)}, κ(P) = 11/2 + Σ_{(a,c)∈P} |S(a, c)|/φ(4ac).

Since |S(a, c)| ≥ 1 (d = 1) and Σ 1/φ(4ac) over coprime pairs diverges, κ is unbounded. Taking P = all admissible coprime
pairs with 4ac ≤ M [computed, `kappa.txt`]:

| M | 10² | 10³ | 10⁴ | 10⁵ |
|---|---|---|---|---|
| κ | 12.0 | 29.5 | 59.8 | 106.2 |

For example: the non-squares without an exceptional prime number ≪ x/(log x)^{29} (pairs with 4ac ≤ 1000). The constants
grow with P and are not computed; as before they are effective.

**Relation to Brief 64.** Brief 64's sketch used only fixed pairs and the Wirsing-type bound L(Q) ≫ (log Q)^κ without
proof; Step 2 above is that bound with explicit constants, and Theorem 4's full residues add 11/2 on top of the fixed
pairs (for r = 4, 3, 7, 15 the pair (a, c) depends on ℓ, so these are not fixed-pair classes; e.g. the fixed pair (4, 1)
gives only half of the classes ℓ ≡ 3 (mod 4) that r = 4 gives).

## 4. Comparison with the computed counts

`classb_sieve.c` decides, for every τ ≤ X, whether some N = qτ + p (r ∈ R) has an odd prime factor ℓ ∤ pq with
χ_r(ℓ) = −1 (segmented sieve to √(15X + 15); the cofactor, a prime, is classified by the character table mod 4pq).
`classb_sieve_check.py` recomputes this independently to 10⁶ (full factorisation, Euler's criterion), builds the
(a, c, d) of the Proposition for **every** such (τ, ℓ) (13,575,924 pairs), checks Lemma 1 and (★) in exact integers, and
gets the same survivor list. [computed]

Class-B non-squares in A(X) (`survivors-1e9.txt`; list in `survivor-list-1e9.txt.gz`):

| X | 10³ | 10⁴ | 10⁵ | 10⁶ | 10⁷ | 10⁸ | 10⁹ |
|---|---|---|---|---|---|---|---|
| survivors | 1 | 5 | 25 | 146 | 834 | 4,507 | 25,160 |
| fraction of class B | 4.6e-3 | 2.1e-3 | 1.0e-3 | 5.9e-4 | 3.3e-4 | 1.8e-4 | 1.0e-4 |
| fraction / W(X) | 4.9 | 10.9 | 18.1 | 28.6 | 38.0 | 42.8 | 45.7 |

* No class-A τ and no non-square outside class B survives, to 10⁹ (survivors among all non-squares = class-B survivors).
  Squares all survive (31,622 of the 56,782 survivors ≤ 10⁹).
* Against Brief 68: the Jacobi-symbol version of Theorem 4 covers a **stable** 89% of class B (it sees only τ's residues
  mod 2⁵·3·5·7); the prime-factor version decays to 10⁻⁴. The first survivors (105, 3705, 4785, 5985, 9121, …) start
  Brief 68's list of uncovered τ (105, 240, 385, …): most of that list is caught here by a prime factor that the Jacobi
  symbol cannot see.
* Against Brief 64 (`nonsq-data/stats-1e7.txt`): at 10⁷ the eleven forms leave 3.3·10⁻⁴ of class B, between the first
  10 fixed pairs (1.5–2.8·10⁻³ by class) and the first 20 (1–2·10⁻⁴). The two sieves overlap (the first fixed pairs
  include (1, 1), (1, 2), (2, 1), whose classes are inside those of r = 1, 2, 1/2), so the counts are not additive.
* **Rate [heuristic].** If the true order is C·x/(log x)^{11/2}, the last row should tend to a constant. It is still
  rising, but more slowly each decade (×1.33, ×1.13, ×1.07 for the last three); the local exponent of log X in the survivor
  fraction is 3.6 (10⁶→10⁷), 4.6 (10⁷→10⁸), 5.0 (10⁸→10⁹), approaching 5.5. Some lag is expected: the forms qτ + p reach
  15X, and the half-set-of-primes counts (Landau type) have secondary terms of relative size 1/log X. Nothing here is evidence against 11/2,
  and the upper bound of Theorem 5 does not need the rate to be sharp.
* **Every non-square τ ≤ 10⁹ has an exceptional prime** [computed-bounded]. The sieve hits are exceptional by Lemma 1(a)
  (Theorem 4, paper; the C classification is cross-checked with explicit (★) tuples to 10⁶ only), and each of the 25,160
  class-B survivors is resolved by `nonsq_extra.py` with an explicit (★) tuple that the script asserts
  (`survivors-resolved-1e9.txt.gz`; the largest pair needed is (5, 6), 4ac = 120, for τ = 9121). This extends Brief 64's
  10⁸.

## 5. Not done

* Class B for every τ: open. Theorem 5/6 give no individual τ, and `nonsq-b.md` §3's no-go stands.
* The constants of Theorems 5 and 6 are effective but not computed (Step 2 is explicit; Step 3 would need explicit
  Mertens-in-progressions constants for the moduli 4pq and 4ac, e.g. Bordellès, JIPAM 6 (2005) art. 67, Theorem 1.1, for
  k ≥ 37).
* A lower bound of the same order (that A(x) really has ≍ x/(log x)^{11/2} non-squares) is not proved; the data suggest it.
* Lean: not attempted (paper brief). Lemma 1 here is Brief 68's Theorem 4 per prime; the large sieve is not in Mathlib.
