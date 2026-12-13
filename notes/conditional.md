# Conditional routes to the conjecture (Brief 52)

Roadmap Track C, target 2. Written 2026-12-13, branch `delegate/conditional` (from `research-notes`).
This is a literature scout with a few short arguments. Nothing here is Lean, and nothing proves the
conjecture or any new case of it.

Labels:
- **lit**: stated in a paper or preprint. I read the statement, not the proof, unless I say otherwise.
- **folklore**: standard, or an immediate consequence of standard results, that I have not seen stated for ES.
- **paper**: an argument written here and not checked by anyone else. **paper (sketch)** means steps are missing.
- **computed**: a script in `scripts/analysis/` that anyone can rerun.
- **heuristic**: not a proof.
- **Lean**: on main.

Words used throughout (as in `notes/cond-families.md` and `optimality/Optimality/CondFamilies.lean`):
- A *hard prime* is a prime p with p mod 840 in Mordell's six classes.
- N_II(p, e) = (p + e)/4 and N_I(p, e) = (ep + 1)/4.
- **Kind 2** (Type II) witness (2, a, b, e): 4ab | p + e and e | a + b.
- **Kind 1** (Type I) witness (1, a, b, c): 4ab | ep + 1, where c = (a + b)/e.
- Lemma 1 (`witOK_of_condII`, `witOK_of_condI`): the condition C(T, e, a) holds when a | N_T(p, e) and
  N_T/a has a divisor d ≡ −a (mod e). It gives a witness of kind 2 (T = II) or kind 1 (T = I).
- By `ES_prime_iff_witness` [Lean], ES(p) holds exactly when some witness of either kind exists.

## 0. Answer, in short

1. **I found no paper that proves ES for all primes, or for all but an explicit finite set, from any
   standard hypothesis.** This covers GRH, Elliott–Halberstam (EH), Hooley-type statements,
   Chowla/Elliott-type statements and Schinzel's H. Brief 15 searched more loosely and found the same
   (`per-prime.md` §3(iii)). Searching again in December 2026 turned up only:
   - obstruction results under GRH (Murakami, §2.1(c));
   - explicit sparse exceptional sets without any hypothesis (§4).
2. **Every standard hypothesis I looked at controls the wrong kind of quantity.** ES(p) asks about the
   factorisation of the integers p + e and ep + 1 for one p, using at least one e that may have to
   grow with p (Brief 31). The hypotheses control other things:
   - GRH, EH and Hooley's method control averages over p, or the characters mod p.
   - Chowla/Elliott-type statements control densities of patterns along shifts.
   - Schinzel's H controls when shifts are prime.

   This gives density results and exceptional-set bounds, which are already known without any
   hypothesis (Vaughan; Trybushnyi, Brief 35). It does not give "every p".
3. **Several hypotheses point the other way.** They prove that the witnesses do *not* exist for some
   primes:
   - Schinzel's H: for any finite list E, infinitely many hard primes have no witness using any e in E.
     This is Brief 31's Proposition 3, Lean in `CondFamilies.lean`.
   - GRH (Murakami's preprint; the main step is checked in Lean in his repository): many primes have no
     Type II witness of the "dual congruence" kind up to exp((log p)^α).
   - With no hypothesis at all, a half-dimensional sieve should show [paper (sketch)]: for each fixed
     prime e ≡ 3 (mod 4), infinitely many hard primes have no kind-2 witness using e (§2.5).
4. **Reading by witness kind (Lemma 1).** GRH's one positive input is the least non-residue,
   n₂(p) ≤ 2 log² p. Brief 19 shows that some prime q ≥ n₂(p) must divide ab, for witnesses of both
   kinds. So GRH bounds the *size* a witness must have, never whether one exists. Residue information
   at a small prime is provably not enough: the W_ℓ results are Lean for τ ≤ 13 at all ℓ > 47 (Briefs 32,
   36, 39), with the Brief 37 corollaries.
5. **What is missing is always the same thing:** a statement about one integer p, not about averages.
   The honest conditional target stays Brief 31's **(H_e)**: for every hard p there is
   e ≤ (log p)^C such that N_II(p, e) or N_I(p, e) has a divisor ≡ −1 (mod e). (H_e) implies ES for
   every prime, through Lemma 1 with a = 1, for either kind. It is *not* implied by any standard
   conjecture I know of. Under the Poisson/Kubilius model it is heuristically true (§3).
6. **Small findings:**
   - The simplest "GRH-shaped" sufficient route fails heuristically: G-chains (§2.1(a), computed).
   - Brief 31's unexplained weak conditions (e = 43, 67, 91) are the e ≡ 3, 19 (mod 24). For those e,
     N_T(p, e) has no forced factor 2 or 3 (§2.6, data from Brief 31; the explanation is heuristic).

## 1. Constraints any conditional route must meet

These are why most hypotheses miss. All are proved, or are the project's own Lean results.

- **(S) Squares.** Elsholtz–Tao (Prop. 1.6) [lit]: Type I and Type II counts vanish for odd perfect
  squares n. A hypothesis H, and an argument H ⇒ "every prime has a Type I/II solution", must use
  something that is false for odd squares. Here is why:
  - Odd squares in Mordell's classes have every finite set of residues that hard primes have. This is
    the wall [Lean, Limit.lean / Squares.lean].
  - So any statement that depends only on p mod finitely many moduli applies to squares too, and
    cannot be enough.
  - GRH for the characters mod p passes this test (a square has no non-residues).
  - "Every integer N in a family has a divisor in a given class" fails it, when the family includes
    (m² + e)/4.
- **(E) e must grow.** Brief 31 Prop. 3 [paper; Lean as `HypH → …` in `CondFamilies.lean`]: under
  Schinzel's H, every finite set E of shifts misses infinitely many hard primes. So a hypothesis that
  works with e ≤ E₀ fixed is false if H is true.
- **(Q) ab must grow.** Brief 19 [Lean]: every witness has a prime q | ab with (q/p) = −1, so
  ab ≥ n₂(p).
  - Unconditionally, n₂(p) ≥ c log p log log log p infinitely often (Graham–Ringrose) [lit].
  - Under GRH, n₂(p) is Ω(log p log log p) infinitely often (Montgomery) and ≤ 2 log² p always
    (Ankeny, Bach) [lit].
- **(W) A residue at one small prime is never enough** [Lean, Briefs 32/36/37/39]. For τ ≤ 13 and every
  prime ℓ > 47 (τ = 1, 4, 9: every ℓ ∤ 2τ), ξ_ℓ(τ) lies in no witness class. For τ = 2, 3, 5, 13 this
  means: for every X, infinitely many primes p ≡ τ (mod ℓ) have no witness of modulus ≤ X.

## 2. Hypothesis by hypothesis

| hypothesis | what it gives for ES | through which witnesses | what is missing |
|---|---|---|---|
| GRH: least non-residue | n₂(p) ≤ 2 log² p: a lower bound for the witness size that is not too large (§1 (Q)) | both kinds (Brief 19) | sufficiency: (W) shows p mod n₂ does not decide |
| GRH: least prime in a progression, ≪ (q log q)² | builds primes *with* many solutions (Elsholtz–Planitzer use Linnik) | kind 2, p ≡ −e (mod 4ab) | per-p use: here p is given, not chosen |
| GRH: zero-free / equidistribution | Murakami: *obstructions* (§2.1(c)); would repair Dahan's Prop. 7.7, giving 5/7 < 3/4 | dual kind-2 regime; density | anything per prime |
| Elliott–Halberstam (also BFI, well-factorable) | sharper averages (Titchmarsh-type sums of f(p)); sieve lower bounds that create exceptions to single conditions | kind 2 / kind 1 counted on average | per-p statements; the integer exceptional set is already sieved at level N by the large sieve |
| Hooley (GRH-Titchmarsh; Artin method) | densities of primes in unions of Chebotarev sets of Q(ζ_{4ab}) = exceptional-set bounds | kind 2 classes p ≡ −e (mod 4ab) | emptiness: Hooley-type results give densities, never "all p" |
| Chowla / Elliott (correlations along shifts) | density of p failing k conditions at once ≈ product of densities | C(T, e, 1) at several e | density → emptiness |
| Schinzel H, Bateman–Horn | the **opposite**: infinitely many hard p with no witness using e ∈ E, for each finite E | both kinds | (it disproves fixed-E routes) |
| divisors of p + e in progressions (H_e) | ES for every prime | both kinds, a = 1 | a proof; no standard conjecture implies it |

### 2.1 GRH

(a) **Least non-residues** [lit + Lean].
- n₂(p) ≤ 2 log² p (Bach's explicit Ankeny bound). By Brief 19 this is a necessary-side fact: the
  forced non-residue prime factor of ab can be taken small. It does not make a witness exist.
- The natural way to use it: follow the chain of small non-residue primes ℓ = q₁ < q₂ < … of p, and
  hope that p mod ℓ ∈ G_ℓ for one of them. Brief 22's Theorem 1 would then give a witness with
  ab ≤ 6ℓ.
- GRH puts the first k non-residue primes below O_k(log² p) [lit, standard]. So call the statement
  "some q_i ≤ (log p)^C has p mod q_i ∈ G_{q_i}" a G-chain hypothesis. Is it plausible?
- **[computed]** `scripts/analysis/cond_gchain.py` (3 s). Let S(Y) = Σ_{5 ≤ ℓ ≤ Y prime} |G_ℓ|/(ℓ − 1).
  This is the expected number of chain primes ℓ ≤ Y that hit G_ℓ, if p mod ℓ were uniform among the
  non-residues and half the ℓ were non-residues.

  | Y | S(Y) | mean \|G_ℓ\| |
  |---|---|---|
  | 10² | 4.04 | 5.2 |
  | 10³ | 7.76 | 9.5 |
  | 10⁴ | 11.71 | 14.0 |
  | 10⁵ | 15.84 | 18.7 |

  Brief 22 gives a mean of 14.1 for ℓ ≤ 10⁴; the mean here is 14.0.
- So S(Y) ≈ 1.74 ln Y. [heuristic] If misses at different ℓ were independent, a prime would miss the
  whole chain up to Y = (log p)^C with "probability" about (log p)^(−1.74C). That leaves about
  π(X)/(log X)^(1.74C) failures up to X, which is infinitely many for every C.
- So the G-chain route needs ℓ up to a power of p (exponent > 0.58 on this heuristic). That is far
  outside anything GRH controls for a single p.
- This matches Brief 22's data: the 10⁹–10¹¹ extremes miss G at about 60 consecutive non-residue
  primes. GRH is not the missing piece. The missing piece is witnesses that depend on more than
  p mod ℓ, i.e. on the factorisation of p + e.

(b) **Least primes in progressions** [lit].
- Under GRH, the least prime ≡ a (mod q) is < 2(q log q)² (Bach–Sorenson). Chowla's conjecture puts
  it at q^(1+ε); Linnik's theorem is unconditional.
- These choose p. Elsholtz–Planitzer construct primes with many solutions by taking p ≡ −k modulo a
  product of chosen primes (`per-prime.md` §3(i)).
- For a given p, they say nothing. I see no way to turn them round.

(c) **GRH as a source of obstructions** [lit; preprint, not refereed; not checked here].
- T. Murakami, `github.com/planicrand/erdos-straus-depth-lean` (preprints dated December 2026; the
  repository says the main declarations are Lean-checked with GRH as an explicit hypothesis).
- Claim: under Dirichlet GRH, for fixed α < 1/4, at least X·exp(−C(log X)^((4+ε)α)) primes
  p ∈ (X/2, X] with p ≡ 1 (mod 840) have no "Type II witness modulus" R ≤ exp((log X)^α). There are
  earlier versions with α < 1/5, 1/6, 1/7, 1/83, and one about R ≤ (log p)²(log log p)^(1−δ).
- His witness is Dahan's: s | an + u with s ≡ −1 (mod 4ua) (arXiv 2608.24035, Thm 3.9).
- **[paper] Dictionary.** Write Type II as cp = 4abcd − a − b (Elsholtz–Tao), so in our terms
  e = (a + b)/c and d = (p + e)/(4ab).
  - Dahan's (u, v, a) is our (a, b, c), and his s = (cp + a)/b = 4acd − 1.
  - So a small s means a, c and d are all small. That is the dual congruence regime: p ≡ −a/c
    (mod 4acd − 1). There b ≈ p/(4ad) is huge, and our kind-2 modulus 4ab is about p.
  - It is **not** our small-(a, b, e) regime, and not the divisor regime of (H_e). So it does not
    contradict our data (least ab ≤ 0.75 log³ p, least e ≤ 71 below 10¹¹), and it does not touch (H_e).
  - I matched the definitions on Dahan's statement only. Murakami's own definition (R | pt + a,
    a | (R + 1)/4) looks like Dahan's with one condition dropped. If so, his avoidance statement is the
    stronger one. Not checked.
- Relevance: this is the only GRH-conditional ES result I found. It is an obstruction, and it bounds
  how far a congruence search must go. It is an analogue of (Q) and (W) in a different regime.
- [lit, not checked] He also cites Dahan 2611.08717 Thm 9.7(a) for an unconditional logarithmic lower
  bound along a sequence of primes. That is the analogue of our Brief 19 corollary.

(d) **GRH and the density preprints** [my judgement].
- Brief 30 found that Dahan's exponent 5/7 rests on
  Σ_{m ≤ x^0.28} max_r |Δ(x; m, r)| ≪ x·exp(−c√log x) (Prop. 7.7, Step 2).
- Under GRH, |Δ(x; m, r)| ≪ x^(1/2) log² x for each m, so the sum is ≪ x^0.78 log² x. So GRH
  supplies the missing step, and 5/7 plausibly holds under GRH, provided the rest of §7 is right.
- It is still below Trybushnyi's unconditional 3/4. An open small question is whether GRH lets
  Dahan's optimisation (cofactor range Q) go further. I did not try.
- Neither result says anything about whether the exceptional set is empty.

### 2.2 Elliott–Halberstam and levels of distribution

[lit + folklore]
- EH (level 1 − ε), or the unconditional Bombieri–Friedlander–Iwaniec / Fouvry levels beyond 1/2 for
  a fixed residue with well-factorable weights, improve averages. Examples: the Titchmarsh divisor
  problem in progressions (Fiorilli; Drappeau; Assing–Blomer–Li, `per-prime.md` §3(ii)), and so the
  asymptotics of Σ_{p ≤ N} f(p). Elsholtz–Tao need only Bombieri–Vinogradov there.
- Exceptional sets.
  - For integers n ≤ N, Vaughan's large-sieve argument already sieves with moduli up to √N, i.e.
    level N. Its limit is combinatorial: how many classes mod q the witnesses of modulus q cover.
    Better levels for primes do not change that limit.
  - For primes, Trybushnyi's 3/4 is unconditional.
  - I found no paper in which EH improves an ES exceptional-set bound. [heuristic] I expect none: the
    bottleneck is the size of the covered set, not the error terms.
- EH works *against* per-condition hypotheses (§2.5). Better sieve levels prove that individual
  conditions C(T, e, ·) fail infinitely often.
- Verdict: no route to "every p". EH is irrelevant to emptiness.

### 2.3 Hooley-type statements

[lit + folklore]
- Hooley used GRH for (i) Titchmarsh-type divisor sums over shifted primes (1957, before
  Bombieri–Vinogradov made them unconditional) and (ii) Artin's primitive root conjecture (1967).
- (i) is about averages, as in §2.2.
- (ii) is the closest in form. "p has a kind-2 witness with ab ≤ Y" means Frob_p lies in a union of
  Chebotarev sets of Q(ζ_{4ab}), one per class p ≡ −e (mod 4ab).
  - Hooley's method computes the density of primes in or out of such unions, with GRH error terms.
  - The outcome is an exceptional-set bound of the Vaughan/Trybushnyi type.
  - Artin's conjecture asks for a positive density, never for all p. Hooley's method cannot give "for
    every p" when the union depends on p only through Frob_p: by (S), odd squares share every Frob_p
    pattern for the cyclotomic fields involved.
- Hooley's Δ-function (divisors in short intervals) controls concentration of divisors in
  *intervals*. The ES condition is about divisors in *residue classes* mod e. The analogous object,
  the largest number of divisors of N in one class mod e, is studied on average (Hall–Tenenbaum,
  *Divisors*, Ch. 4–5, as I recall; not re-read). I found nothing pointwise for shifted primes.
- Verdict: density only.

### 2.4 Chowla- and Elliott-type statements

[folklore + heuristic]
- Fix a prime e ≡ 3 (mod 4) and let H_e be the quadratic residues mod e.
- The event "N_II(p, e) has all prime factors in H_e" forces C(II, e, a) to fail for every a. Proof
  [paper]: if ab | N with e | a + b, then (ab/e) = (−a²/e) = −1. But every divisor of N is a residue.
  Here e ∤ N because e ∤ p.
- The indicator of that event is a multiplicative function of N, which is not pretentious.
- Elliott-type conjectures for correlations along shifts (the Chowla, Matomäki–Radziwiłł–Tao,
  Tao–Teräväinen line) would say that the failure events at different shifts e₁, …, e_k are
  asymptotically independent *on average over p*. That gives the density of primes failing all k as
  a product, i.e. a density, and density zero is already known.
- "Chowla's conjecture" on the least prime in a progression is §2.1(b).
- Verdict: no route to "every p".

### 2.5 Schinzel's Hypothesis H and sieve lower bounds: the opposite direction

- Brief 31 Prop. 3 [paper], `CondFamilies.lean` [Lean, with HypH as an explicit Prop]: for every finite
  E, infinitely many hard primes have no witness of either kind using any e ∈ E.
- **[paper (sketch); not checked; standard technique]** For one fixed prime e ≡ 3 (mod 4), *without* H:
  - Claim: infinitely many hard primes have no kind-2 witness using e.
  - Argument: by §2.4, it is enough that every prime factor of N_II(p, e) is a residue mod e.
  - The primes 2 and 3 are automatically residues when they divide N_II (p ≡ 1 mod 24):
    - 2 | N_II forces e ≡ 7 (mod 8), so (2/e) = 1;
    - 3 | N_II forces e ≡ 2 (mod 3), so (3/e) = −(e/3) = 1.
  - What is still needed: infinitely many hard p with N_II(p, e) free of primes q ≥ 5 with (q/e) = −1.
    That is a sieve of dimension κ = 1/2 on the shifted primes p + e.
  - This is exactly Iwaniec's half-dimensional sieve situation, as in his proof that infinitely many
    primes p have p − 1 = x² + y² (Iwaniec 1972, *Acta Arith.*; Bombieri–Vinogradov level 1/2 is
    enough for κ = 1/2).
  - I have not written out the switching step for the large prime factors, so this is a sketch.
  - Kind 1 with the same e is a second shift, so dimension 1. A lower bound there needs a level
    beyond what is known unconditionally (Bombieri–Vinogradov). Under EH two shifts look feasible by the
    same argument (Brief 57, `half-sieve.md` §3.2, heuristic sketch); three or more do not. That is where
    "no witness at all using e" leaves known methods. The single-shift case is now written out in
    `half-sieve.md` (Brief 57).
- Lesson: the more we know about primes in progressions, the more exceptions to fixed finite families
  we can *prove*. Standard hypotheses work against fixed-E sufficient conditions.

### 2.6 Divisors of p + e in residue classes: the real target

- **(H_e)** [Brief 31] for every hard p there is e ≤ (log p)^C, e ≡ 3 (mod 4), with C(II, e, 1) or
  C(I, e, 1).
  - With a = 1 this already covers all but 4 hard primes below 10⁹ for e ≤ 99 (Brief 31, computed).
  - Through Lemma 1 it gives a kind-2 witness (2, 1, d, e) or a kind-1 witness (1, 1, d, (1 + d)/e),
    hence ES(p).
  - It respects (S): for odd squares it fails, because of reciprocity.
  - It respects (E): e grows.
  - It respects (Q): ab = d can be large.
- What is known [lit]:
  - Ford (*Poisson approximation of prime divisors of shifted primes*, arXiv 2408.03803) proves a
    Kubilius model for the prime factors of p + a. It holds in total variation, on average over p ≤ x,
    for prime factors in a range that excludes the smallest and largest. That makes Brief 31's "coin
    toss per (T, e)" rigorous *on average*, for a bounded number of shifts.
  - Pointwise statements about the prime factors of p + e for a single p: none, beyond trivial ones.
- **[heuristic]** Under the Kubilius/Poisson model, a hard p fails C(T, e, 1) roughly when every
  prime factor of N_T(p, e) avoids the classes needed. Brief 31's greedy decay (ratio rising to 0.75)
  shows these events are positively correlated, so no clean product bound holds. The Elsholtz–Tao /
  Pomerance–Weingartner Poisson heuristic for the *total* number of solutions,
  "probability" exp(−c log³ p), is the strongest heuristic support for finiteness. It is not a
  conjecture anyone has reduced to a standard one.
- **Side remark on Brief 31's weak conditions** [computed from `cond-families-data/greedy-1e9.txt`;
  explanation heuristic].
  - Brief 31 found C(T, e, 1) weakest at e = 43, 67, 91 and had no explanation.
  - For e ≥ 27, the lowest shares among the a = 1 conditions are exactly the e ≡ 3 or 19 (mod 24):
    27, 43, 51, 67, 75, 91, 99. Their shares are 0.04–0.19 for Type II and 0.04–0.20 for Type I. For
    the e ≡ 23 (mod 24) (47, 71, 95) they are 0.27–0.46.
  - For p ≡ 1 (mod 24), p + e and ep + 1 are ≡ e + 1 (mod 24). For e ≡ 3 or 19, N_T is then coprime
    to 6, so no forced small factor gives cheap divisors (q, 2q, 3q, 6q). For e ≡ 23, 6 | N_T.
  - This is a partial explanation. It does not separate 43 from 51.

## 3. What a conditional theorem could honestly be

1. **(H_e) ⇒ ES for all n.** This is Lean-ready and small: `ES_of_condII` / `ES_of_condI` plus the
   reduction to primes. It is a reformulation, not progress. Its value is that it names the open
   statement precisely, against `witOK`. I would state it with (H_e) as an explicit `Prop`, as Brief
   33 did with `HypH`. An effective version is "for every hard p some e ≤ B(p) works". With B(p) = 99
   it is checked below 10⁹, except 4 primes that need a > 1 (Brief 31).
2. **GRH ⇒ 5/7 (Dahan).** Plausible, but superseded by the unconditional 3/4. Not worth doing.
3. **Nothing better is in sight.** Every standard hypothesis either (i) yields densities, or (ii) is
   about characters mod p, which by (W) cannot decide existence, or (iii) creates exceptions
   (H; half-dimensional sieve).
   - A genuinely sufficient hypothesis must be pointwise in p and about the multiplicative structure
     of p + e for e up to a growing bound, which is (H_e) or something stronger.
   - I know of no standard conjecture of that shape. Even the strongest uniform Bateman–Horn-type
     conjectures are about counts, not about every p.

## 4. "All but an explicit sparse set": what is unconditional

[lit + folklore]
- **Obláth** (1950; restated by Pomerance–Weingartner, arXiv 2511.16817): ES(n) if n + 1 has a prime
  factor ≡ 3 (mod 4). So every exception is a prime p with all prime factors of (p + 1)/2 ≡ 1 (mod 4).
  That is an explicit set of size O(x/(log x)^(3/2)) (sieve).
- Adding conditions C(T, e, 1) for e ≤ E₀ gives an explicit set of size O_{E₀}(x/(log x)^(1 + κ(E₀))),
  where κ(E₀) is the sieve dimension of the excluded classes.
  - Dahan's E₂(N; J) bound (arXiv 2608.24035, Thm 4.3) is one version of this:
    ≪_J N/(log N)^(1 + 𝔄(J)/2) [lit].
  - Brief 20's Lean density-zero proof uses C(II, 3, 1).
- Rates of the form exp(−c(log N)^θ): Vaughan (θ = 2/3); Trybushnyi (θ = 3/4, Lean in his package,
  Brief 35). These describe the exceptions as an implicit set.
- No hypothesis I found makes any of these sets finite. By §2.5, under H, each fixed-E₀ explicit set
  is infinite.

## 5. Not done

- I did not read Murakami's preprints, only the repository's README. The dictionary in §2.1(c) uses
  Dahan's definition.
- The half-dimensional sieve sketch (§2.5) is not written out. If wanted, it is a self-contained
  research note of a few pages. Its Lean form is far off.
- Hall–Tenenbaum on divisors in residue classes: cited from memory, not re-read.
- Searches (December 2026): GRH / Elliott–Halberstam / Schinzel with Erdős–Straus; divisors of shifted
  primes in residue classes; Hooley; Chowla. Results that only restate known parametric families
  (e.g. arXiv 2605.04551, 2602.20036, 2606.10922, 2609.09204) were skimmed at abstract level and
  contain no conditional theorem.

## 6. Reproduce

```
pip install sympy
python3 scripts/analysis/cond_gchain.py      # the table of §2.1(a), about 3 s
```

## Sources

- C. Elsholtz, T. Tao, J. Aust. Math. Soc. 94 (2013), arXiv 1107.1010: Prop. 1.6 (squares), Remark 1.2
  (Poisson heuristic), use of Bombieri–Vinogradov.
- C. Pomerance, A. Weingartner, *Exceptions to the Erdős–Straus–Schinzel conjecture*, arXiv 2511.16817
  (v2, Jan 2026): Obláth's criterion, O(N/log^{3/2} N), Poisson model.
- B. Dahan, arXiv 2608.24035 (Thm 3.1, 3.9, 4.3) and 2611.08717 (Prop. 7.7; Brief 30's review).
- T. Murakami, github.com/planicrand/erdos-straus-depth-lean (README read 2026-12-13; preprints not read).
- K. Ford, *Poisson approximation of prime divisors of shifted primes*, arXiv 2408.03803.
- H. Iwaniec, primes of the form φ(x, y) + A and the half-dimensional sieve (Acta Arith., 1972/1976), as
  recalled; not re-read.
- E. Bach (explicit Ankeny bound), Bach–Sorenson (least prime in a progression under GRH),
  Graham–Ringrose, Montgomery: as cited in `per-prime.md` §3(iii).
- Project notes: `cond-families.md` (Brief 31), `hard-primes.md` (Brief 22), `per-prime.md` (Brief 15),
  `preprints.md` (Brief 30).
