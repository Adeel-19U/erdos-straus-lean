# (H_e) for almost all hard primes (Brief 73)

Branch `delegate/he-almost-all` (from `research-notes`). Labels: **paper** (proof written here), **lit** (quoted
theorem), **sketch**, **computed**. Nothing here is Lean.

Notation as in `CondHe.lean` / `half-sieve.md`. A hard prime is a prime p with p mod 840 ∈ EXC. For e ≡ 3 (mod 4),
N₂(p, e) = (p + e)/4 and N₁(p, e) = (ep + 1)/4. C(II, e, 1) means N₂ has a divisor d ≡ −1 (mod e), and C(I, e, 1)
is the same for N₁. These are exactly `CondII e 1 p` and `CondI e 1 p`. For a finite set S of such e,

  𝓔_S(x) = #{p ≤ x hard : no e ∈ S has C(II, e, 1) or C(I, e, 1)},   σ(S) = Σ_{e∈S} 1/φ(e).

## 0. Answer

**Yes, and with room to spare. No growing bound on e is needed: e can be bounded.**

* **Theorem 1 [paper; quotes an upper-bound sieve and Mertens' theorem for progressions].** For every finite set S
  of integers e ≡ 3 (mod 4), e ≥ 3:

  > 𝓔_S(x) ≪_S x/(log x)^{1+2σ(S)}.

  The implied constant is effective. No Bombieri–Vinogradov or Siegel–Walfisz is needed: it is a sieve on the
  integers, with trivial remainders.
* **Corollary 2 (e = 3 alone).** S = {3} gives σ = ½, so all hard primes p ≤ x except O(x/(log x)²) = O(π(x)/log x)
  satisfy C(II, 3, 1) or C(I, 3, 1). So (H_e) holds for almost all hard primes **with the constant bound e = 3**
  (`HypHe (fun _ => 3)` holds off a set of relative density ≪ 1/log x). This does not contradict `CondA1.lean`, where
  `HypHe3` is false for every prime: about 20–28% fail e = 3 in the computed range, and that share tends to 0 only like
  1/log x (§3).
* **Corollary 3 (any power of log).** σ(S_E) for S_E = {e ≤ E : e ≡ 3 (mod 4)} is 0.324·log E + O(1)
  (§1.4), so it is unbounded. For every A there is a fixed E_A with

  > #{p ≤ x hard : no e ≤ E_A satisfies C(II, e, 1) or C(I, e, 1)} ≪_A x/(log x)^A.

  The least such E: E_2 = 3, E_3 = 27, E_5 = 551, and in general E_A = exp((A − 1)/0.648 + O(1)) (computed,
  `sigma.txt`). In the brief's terms this is (H_e) for almost all p with C = 0, i.e. with e ≤ E_A, and an
  exceptional set of size O(π(x)/(log x)^{A−1}).
* **What it does not give.** Nothing about *every* prime: (H_e) itself, and hence ES, is untouched. It also gives
  no exceptional-set bound better than a power of log with bounded e; see §2 for growing e.

## 1. Proof of Theorem 1 [paper]

**1.1 The reduction (trivial; Lean-ready).** Let q be a prime with q ≡ −1 (mod e) and q | N_T(p, e). Then d = q is a
divisor of N_T with e | 1 + d, so C(T, e, 1) holds. (The 4-divisibility is automatic: p ≡ 1 (mod 4) and e ≡ 3 (mod 4)
give 4 | p + e and 4 | ep + 1.) So if p is counted by 𝓔_S(x), then for every e ∈ S and T ∈ {I, II}:

  (★) no prime q ≡ −1 (mod e) divides p + e (for T = II) or ep + 1 (for T = I).

For q odd, q | N₂ ⟺ q | p + e and q | N₁ ⟺ q | ep + 1. Only primes are used, not composite divisors; §4
explains what that loses.

**1.2 The sieve set-up.** Let w = max(2·max S + 2, 8). Let P be the set of primes q > w, so q ∤ 840 and q ∤ e for
e ∈ S. For q ∈ P let

  Ω(q) = {0} ∪ {−e, −e⁻¹ mod q : e ∈ S, e | q + 1}.

These residues are distinct:
* −e ≠ −e′ because 0 < |e − e′| < q.
* −e ≠ −e⁻¹ because e² ≢ 1 (mod q): q ∤ e ± 1, since q > e + 1.
* None is 0, since q ∤ e.

So ω(q) = |Ω(q)| = 1 + 2·#{e ∈ S : q ≡ −1 (mod e)} ≤ 1 + 2|S| < q/2.

Fix one of the six classes r mod 840 and let 𝒜 = {n ≤ x : n ≡ r (mod 840)}. Then
S(𝒜, P, z) = #{n ∈ 𝒜 : n mod q ∉ Ω(q) for all q ∈ P, q < z}.

Every hard prime p ∈ (z, x] with p ≡ r counted by 𝓔_S(x) is counted by S(𝒜, P, z):
* p mod q ≠ 0, since p > z > q;
* p ≢ −e and p ≢ −e⁻¹ (mod q) for q ≡ −1 (mod e), by (★).

Hence 𝓔_S(x) ≤ 6 max_r S(𝒜, P, z) + z.

**1.3 Sieve axioms.** By CRT (gcd(d, 840) = 1), for squarefree d with all prime factors in P,
#{n ∈ 𝒜 : n mod q ∈ Ω(q) for all q | d} = ω(d)·X/d + R_d, with X = x/840 and |R_d| ≤ ω(d). The other two axioms:

* (Ω₁) ω(q)/q ≤ ½.
* (Ω₂(κ)) with κ = 1 + 2σ(S): Σ_{w′ ≤ q < z, q∈P} ω(q) log q/q ≤ κ log(z/w′) + O_S(1).
  This is Mertens' theorem for progressions to the fixed moduli e ∈ S [lit: Dirichlet; for example Montgomery–Vaughan,
  *Multiplicative Number Theory I*, Cor. 4.12 / Ex. 4.2 type statement, from memory]:
  Σ_{q ≤ t, q ≡ −1 (e)} log q/q = log t/φ(e) + O_e(1).
  Summing 1 + 2·Σ_{e∈S} 1_{e | q+1} gives (1 + 2σ(S)) log t + O_S(1).

**Upper-bound sieve [lit: Halberstam–Richert, *Sieve Methods* (1974), Thm 2.2, number from memory; Selberg's or
Brun's sieve].** Under (Ω₁), (Ω₂(κ)) and |R_d| ≤ ω(d):

  S(𝒜, P, z) ≪_κ X·W(z)  for 2 ≤ z ≤ X,  where W(z) = ∏_{q∈P, q<z} (1 − ω(q)/q).

Take z = x^{1/2}. By the same Mertens estimates (in the 1/q form, Σ_{q≤t, q≡−1 (e)} 1/q = log log t/φ(e) + O_e(1)):
* log W(z) = −Σ ω(q)/q + O(1) = −κ log log z + O_S(1);
* hence W(z) ≪_S (log x)^{−κ}.

So 𝓔_S(x) ≪_S x/(log x)^{1+2σ(S)} + x^{1/2}. ∎

All constants come from Mertens-type sums to fixed moduli and from the sieve, so they are effective. This contrasts
with Brief 57's lower bounds, which are ineffective through Bombieri–Vinogradov.

**1.4 The constant in σ(S_E).** n/φ(n) = Σ_{d|n} μ²(d)/φ(d). On odd n, and equally on n ≡ 3 (mod 4), its mean is
∏_{p odd}(1 + 1/(p(p − 1))) = (ζ(2)ζ(3)/ζ(6))/(3/2) = 1.2957. Partial summation then gives
σ(S_E) = (1.2957/4)·log E + O(1) = 0.3239·log E + O(1) [paper]. Computed: σ/log E = 0.3155–0.3200 for 143 ≤ E ≤ 10⁶.

## 2. Growing e (the brief's (log p)^C), and the routes it suggested

* **The suggested routes are weaker.**
  * A second moment (Turán–Kubilius) on Z(p) = #{(e, q) : q | N_T, q ≡ −1 (e)}, using BV or BDH, gives only
    𝓔 ≪ π(x)/(C (log log x)²). Its mean is ≍ σ(S_E)·log log x ≍ C (log log x)², and it is the variance bound.
  * The upper-bound sieve beats this by powers of log and needs no level of distribution, so I did not pursue BV.
  * The Elsholtz–Tao Type II averaging counts all witnesses (any a, any e). It gives ES for almost all n, not a
    small-e statement.
* **Diagonal version [paper, from Theorem 1].** There is E(x) → ∞ with
  𝓔_{S_{E(x)}}(x) ≤ x/(log x)^{A(x)}, A(x) → ∞. Theorem 1 gives this, but with no rate.
* **Uniform version with E = (log x)^C [sketch, not checked in detail].** Two changes are needed:
  * sieve with the fundamental lemma (Friedlander–Iwaniec, *Opera de Cribro*, Lemma 6.3: valid for s ≥ 9κ + 1)
    at z = x^{1/(20κ)};
  * get the lower bound Σ_{q<z, q≡−1 (e)} 1/q ≥ (1 − ε) log log x/φ(e) for all e ≤ (log x)^C from Siegel–Walfisz
    (ineffective). Brun–Titchmarsh gives only upper bounds, so it does not suffice.

  With κ ≈ 1 + 0.648·C log log x this should give
  𝓔 ≤ x·exp(−(0.648 C − o(1))(log log x)²), a saving of exp(−c(log log x)²) rather than a fixed power of log.
  The κ-dependence of the sieve constants (e^{O(κ log κ)}) is what I have not checked carefully.

## 3. Numerical check [computed]

`scripts/analysis/he_aa.c` (17 s at 10⁸; output `notes/he-almost-all-data/check-1e8.txt`). It runs over all
179,468 hard primes ≤ 10⁸ and records failure of both kinds for every e ∈ S_E, both for the full condition (any
divisor ≡ −1) and for the prime-factor-only condition (★):

| E | full fail / hard at 10⁶, 10⁷, 10⁸ | prime-only fail / hard at 10⁸ | κ = 1 + 2σ |
|---|---|---|---|
| 3 | .376, .317, .277 | .277 | 2 |
| 7 | .146, .102, .080 | .154 | 2.33 |
| 11 | .052, .033, .023 | .115 | 2.53 |
| 23 | .0076, .0039, .0020 | .058 | 2.99 |
| 27 | .0063, .0028, .0013 | .049 | 3.10 |

* For e = 3 the two conditions coincide (as `cond_three_one` predicts), and (fail/hard)·log x = 5.19, 5.11, 5.10:
  flat, so the exponent 2 in Corollary 2 looks sharp (κ = 1 + 2·½).
* So **both kinds at e = 3 fail together for about π(x)/log x primes**. Brief 57 proved the lower bound only for
  one kind (≫ π(x)/(log x)^{1/2}); for both kinds it is open (κ = 1).
* For E ≥ 7 the full condition fails far less often than the prime-only one. This is the loss in §4.

## 4. Remarks

* **Where the bound is lossy.** For e = 7, (★) only forbids prime factors ≡ 6 (mod 7), so the per-kind exponent is
  1/φ(7) = 1/6. The true one is ½ (Brief 57 and the he-model: failure is dominated by "all prime factors in an
  index-2 subgroup not containing −1"). Getting exponent ½ per kind and per e would need an upper-bound sieve for
  "no product of prime factors is ≡ −1 (mod e)", which is not a congruence condition on n. The exponents would then
  be κ = 1 + |S| rather than 1 + 2σ(S). I did not attempt this, and nothing above depends on it.
* **Comparison with Trybushnyi.** His bound is #{n ≤ N : ¬ES(n)} ≤ N·exp(−(log N)^{3/4}/8689) (`primes_not_ES_density_zero`,
  Lean third-party). It counts n with no ES solution of any kind. Ours counts hard primes failing a much stronger
  requirement: a = 1 and e ≤ E_A (bounded). Since ES fails ⟹ (H_e) fails, his set is contained in ours.
  * Asymptotically his bound is far smaller: exp(−c(log x)^{3/4}) beats every power of log.
  * Because of the constant 8689, it beats x/(log x)² only once log x is roughly 2·10⁷.
  * Ours says something his cannot: almost every hard prime has a solution with **bounded** e and a = 1, i.e. it is
    covered by finitely many divisor-conditional families C(T, e, 1), e ≤ E_A. His says nothing about the size of e.
  * Neither result says anything about the exceptional primes themselves, which is where (H_e) and ES live.
* **Relation to Brief 57.** Theorem 1 is the upper-bound counterpart of Brief 57's lower bound. For S = {e} and one
  kind, Theorem 1's method gives ≪ x/(log x)^{1+1/φ(e)}, against Brief 57's ≫ x/(log x)^{3/2}. They match at e = 3.
* **Lean.** §1.1 is a two-line lemma: a prime q ≡ −1 (mod e) dividing N_T gives `CondII e 1 p` or `CondI e 1 p`.
  Theorem 1 itself needs a Selberg/Brun upper-bound sieve and Mertens in progressions. I did not check whether Mathlib's
  current sieve files cover this; as with `HypH`, it could be stated with the sieve bound as an explicit Prop.

## 5. Files

* `scripts/analysis/he_aa.c`: the check in §3 (`gcc -O3 -march=native -o he_aa he_aa.c -lm; ./he_aa 100000000`,
  17 s, ~2.7 GB for the smallest-prime-factor table up to 27x/4).
* `scripts/analysis/he_aa_sigma.py`: σ(S_E) and E_A (`python3 he_aa_sigma.py`, ~5 s).
* `notes/he-almost-all-data/check-1e8.txt`, `sigma.txt`.
