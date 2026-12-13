# Is e₁ unbounded? Unconditionally, under GRH, under EH (Brief 83)

Branch `delegate/e1-unbounded` (from `research-notes`). Labels: **Lean** (on main), **paper** (proof written here),
**sketch** (main steps written, details not all checked), **lit** (quoted theorem), **computed**, **heuristic**.
Nothing new here is Lean.

Notation as in `CondHe.lean`, `half-sieve.md` (Brief 57) and `he-almost-all.md` (Brief 73). A hard prime is a prime p with
p mod 840 ∈ EXC. For e ≡ 3 (mod 4): N₂(p, e) = (p + e)/4 (kind II) and N₁(p, e) = (ep + 1)/4 (kind I).
χ_e = (·/e), the Jacobi symbol: a real character mod e with χ_e(−1) = −1. P_e = {primes q : χ_e(q) = −1}, R_e = {χ_e = +1}.

* e₁(p) = least e > 0 with `CondII e 1 p ∨ CondI e 1 p` (N_T has a divisor d ≡ −1 mod e). Brief 60.
* e₀(p) = least e of any witness. A condition gives a witness (`witness_of_cond`, Lean), so **e₀(p) ≤ e₁(p)**, and
  "e₁ unbounded" is the weaker statement.
* "e₁ is unbounded" means: for every E, some (equivalently, by the arguments below, infinitely many) hard primes have
  e₁(p) > E. In Lean terms: `HypHe (fun _ => E)` fails for every E. Only e ≡ 3 (mod 4) can occur for hard p.
* S_E = {e ≤ E : e ≡ 3 (mod 4)}, k(E) = |S_E|.

## 0. Answer

| statement | status |
|---|---|
| e₁ (even e₀) unbounded: for every finite E, infinitely many hard p fail every e ∈ E | under Schinzel's H: **Lean** (`prop3`, `prop3_no_cond`, Brief 33) |
| **e₁ ≥ 7 for ≫ x/(log x)² hard p ≤ x** (both kinds fail at e = 3; equivalently `NoWitnessWith p 3`, so also e₀ ≥ 7) | under Elliott–Halberstam, indeed under level θ for some fixed θ < 1 close to 1: **paper** (Theorem A, §2). Order is sharp: ≪ x/(log x)² unconditionally (Brief 73, Cor. 2) |
| the same, unconditionally | **open**, and it is the same type of problem as the lower bound in Friedlander–Iwaniec's hyperbolic prime number theorem (p − 2, p + 2 both sums of two squares), which is still conditional (§4.1) |
| e₁ ≥ 11 (e ∈ {3, 7}, both kinds) | **not reachable even under EH** by any argument I know (sieve dimension 2, §4.2); a fortiori not unconditionally |
| **small-divisor version, any E, unconditional**: ≫_E x/(log x)^{1+k(E)} hard p ≤ x have no a = 1 condition at any e ≤ E using a divisor d < p^{c(E)}; in fact every condition C(T, e, a) at such e has max(a, d) ≥ p^{c(E)} | **paper** (Theorem B, §3; Bombieri–Vinogradov + fundamental lemma; ineffective). For E = 3: c = 1/4 − η (linear sieve) |
| GRH | gives the same level ½ as Bombieri–Vinogradov, so **nothing beyond the unconditional results**; it makes them effective (§4.3) |
| one e, one kind | unconditional (Brief 57, Theorems 1–2) |
| e₁ in place of e₀ | **no gain in sieve dimension**: at e = 3 they coincide (`cond_three_one_iff`, Lean); for e ≥ 7 failure of the a = 1 condition and of all conditions have the same leading obstruction (§1.3). The relaxation changes only constants |

So the strongest statements are: **under H, e₁ unbounded (Lean); under EH, e₁ ≥ 7 infinitely often; unconditionally,
only the one-shift results of Brief 57 and the small-divisor Theorem B.** The ladder is a sieve-dimension count (§1.4):
each (e, kind) costs dimension ½; level ½ (BV, GRH) handles total dimension ½, level → 1 (EH) handles 1, and nothing
known handles more than 1. Under EH the method stops exactly at "both kinds of one e" or "one kind of two e's".

## 1. The reduction in reverse

### 1.1 Sufficient conditions for failure [paper]

Brief 73 used: a prime q ≡ −1 (mod e) dividing N_T gives C(T, e, 1). Reversed, failure of C(T, e, 1) needs N_T to have
**no divisor** ≡ −1 (mod e), which is not a congruence condition on p. The workable sufficient condition is Brief 57's:

**Lemma A (Brief 57).** If gcd(N, e) = 1 and every prime factor of N lies in R_e, then no a, d ≥ 1 with a·d | N have
e | a + d. In particular C(T, e, a) fails for every a when N = N_T(p, e).

More generally (same proof): **if C(T, e, a) holds via a·d | N_T, e | a + d, then χ_e(a)χ_e(d) = −1, so one of a, d has a
prime factor in P_e.** (d ≡ −a, so χ_e(ad) = χ_e(−1)χ_e(a)² = −1.)

**Lemma B (parity, Brief 57).** χ_e(N₁) = 1 always; χ_e(N₂) = χ_e(p). So for p with χ_e(p) = 1, every N_T(p, e) has an
**even** number of P_e-prime factors (with multiplicity).

### 1.2 Lemma D: small P_e-primes are decided by p alone [paper; new here]

**Lemma D.** Let e ≡ 3 (mod 4) and q an odd prime with q ∤ e. Then χ_e(q) = (−e/q). Hence if q | N_T(p, e) with
q ∈ P_e, then (p/q) = −1.

*Proof.* Jacobi reciprocity: (q/e)(e/q) = (−1)^{((q−1)/2)((e−1)/2)} = (−1)^{(q−1)/2} = (−1/q), since (e − 1)/2 is odd.
So (q/e) = (e/q)(−1/q) = (−e/q). If q | p + e then p ≡ −e; if q | ep + 1 then p ≡ −e⁻¹ = (−e)·e⁻² (mod q). Either way
(p/q) = (−e/q) = χ_e(q) = −1. ∎

Consequences:
* **Every killed class is a non-residue mod q.** The classes of p mod q that put a P_e-prime q into some N_T(p, e) are
  −e and −e⁻¹, both quadratic non-residues mod q. So for any finite set of e, at most (q − 1)/2 non-zero classes mod q
  are killed: the sieve problems below are always admissible (p ≡ 1 mod q survives).
* The hard classes are residues mod 3, 5 and 7 (p ≡ 1 mod 3, ±1 mod 5, 1, 2, 4 mod 7). So **3, 5, 7 are never
  P_e-factors of N_T(p, e) for a hard p, for any e** (this is Brief 57's Lemma C for q = 3, 5, 7, now for all e at once).
  For q = 2: p ≡ 1 (mod 8) gives 2 | N_T only when e ≡ 7 (mod 8), where 2 ∈ R_e (Lemma C).
* If p is a quadratic residue mod every odd prime q < y, i.e. (as p ≡ 1 mod 4) the least non-residue n₂(p) is ≥ y, then
  **for every e at once**, no N_T(p, e) has a P_e-prime factor below y. With §1.1 this is the mechanism behind
  `witness_ab_nonres` / `leastNonRes_le_witness` (Lean): every condition uses some a or d ≥ n₂(p). It cannot reach the
  large P_e-primes: n₂(p) ≪ p^{1/(4√e)+ε} (Burgess) and ≤ 2(log p)² under GRH (Bach). [lit, from memory]
  This is relevant to Brief 82's question (residues mod many small primes); it says the small-prime part of the
  obstruction is exactly "n₂(p) large".

Computed check (`scripts/analysis/e1_unbounded_check.py`): χ_e(q) = (−e/q) for all e ≡ 3 (4), e < 60, q < 2000;
and (p/q) = −1 for all 55,464 pairs (P_e-prime q | N_T(p, e)) with p < 10⁶ hard, e < 60. **[computed]**

### 1.3 e₁ versus e₀ [paper + heuristic]

* e = 3: (ℤ/3)^× = {±1}, so C(T, 3, a) ⇔ C(T, 3, 1) (`cond_three_one_iff`, Lean) ⇔ N_T has a prime factor ≡ 2 (mod 3).
  Failure at e = 3 of both kinds is exactly "every prime factor of N₁ and N₂ is ≡ 1 (mod 3)" = `NoWitnessWith p 3`.
* e ≥ 7: failure of all C(T, e, a) and failure of C(T, e, 1) differ only when the prime factors of N_T generate −1 but
  the divisor set misses it (Brief 60 §1.2). Among n ≤ x, those whose divisors avoid −1 (mod e) number ≍ x/(log x)^{1/2}
  in both versions, dominated by "all prime factors in an index-2 subgroup without −1" [heuristic, Brief 66]. So the
  a = 1 relaxation does not lower the sieve dimension; it only shrinks some lower-order configurations by a constant.

### 1.4 The dimension count [paper for the counting; judgement for "nothing known"]

To force e₁(p) > E by sieving, each pair (e, T) with e ∈ S_E needs N_T(p, e) free of P_e-primes. P_e has density ½ among
primes, and each kills one class of p, so each pair adds ½ to the sieve dimension: κ(S_E) = k(E) (two kinds × ½).
Brief 73's (★) only forbids q ≡ −1 (mod e) and has dimension 2σ(S) = Σ 2/φ(e), which is why its *upper* bound is weaker
than the truth for e ≥ 7. To conclude "no P_e-prime at all" from a lower-bound sieve one needs z close to √x (§2), i.e.
sieving limit β_κ ≤ 2θ at level x^θ:

| level θ | source | max κ | what it gives towards e₁ |
|---|---|---|---|
| ½ | Bombieri–Vinogradov; GRH | ½ (β = 1) | one (e, kind): Brief 57 |
| → 1 | Elliott–Halberstam, or A(θ) with θ near 1 | 1 (β = 2) | two pairs: e = 3 both kinds ⇒ e₁ ≥ 7 (Theorem A) |
| any ≤ 1 | — | κ > 1: known sieves have β_κ > 2 (e.g. ≈ 4.27 for κ = 2, Diamond–Halberstam–Richert, from memory) | nothing |
| — | Schinzel's H | all | e₁, e₀ unbounded (Lean) |

## 2. Theorem A: e₁ ≥ 7 infinitely often under EH [paper; standard sieve argument, not refereed]

**Hypothesis A(θ) [lit: standard].** For every A > 0,
Σ_{k ≤ x^θ} max_{(a,k)=1} |π(x; k, a) − li(x)/φ(k)| ≪_A x/(log x)^A. θ = ½ − ε is Bombieri–Vinogradov; EH is A(θ) for all θ < 1.

**Theorem A.** There is an absolute θ₀ < 1 such that A(θ) for some θ ≥ θ₀ (in particular EH) implies

> #{p ≤ x hard : every prime factor of (p + 3)/4 and of (3p + 1)/4 is ≡ 1 (mod 3)} ≫ x/(log x)².

Every such p has `NoWitnessWith p 3` (Lemma A with e = 3, and a witness using e gives a condition: `typeII_of_witOK`,
`typeI_dvd`), so **e₀(p) ≥ 7 and e₁(p) ≥ 7**. The order is sharp: Brief 73 Cor. 2 gives ≪ x/(log x)² unconditionally,
and the data give (failures/hard)·log x ≈ 5.1, flat, to 10⁸ (Brief 73 §3).

*Proof.* Put P = {q ≡ 2 (mod 3) prime} ∖ {2, 5} (2 and 5 never divide N_T(p, 3) for hard p: N_T is odd since p ≡ 1 mod 8,
and Lemma D). Write θ = 1 − δ, take η = δ, z = x^{1/2−η}, W = 840, and fix a hard class r mod 840.

1. *Sequence.* 𝒜 = (N₁N₂ : p ≤ x, p ≡ r mod 840). For squarefree d | ∏_{q∈P, q<z} q, N₁N₂ ≡ 0 (mod d) is
   ω(d) = 2^{ν(d)} classes of p mod d (for q ∈ P, the classes −3 and −3⁻¹ are distinct since q ∤ 8). So
   |𝒜_d| = g(d)X + R_d with X = li(x)/φ(840), g(q) = 2/(q − 1), R_d a sum of 2^{ν(d)} errors π(x; 840d, c) − li(x)/φ(840d).
2. *Dimension 1 [lit: PNT in progressions mod 3].* Σ_{q∈P, w≤q<z} g(q) log q = log(z/w) + O(1): κ = 1, and
   V(z) = ∏_{q∈P, q<z} (1 − g(q)) ≍ (log x)^{−1}.
3. *Level.* D = x^{θ}(log x)^{−B}/840. By A(θ) and Cauchy–Schwarz against the trivial bound,
   Σ_{d<D} μ²(d)|R_d| ≪ x/(log x)^{A}.
4. *Linear sieve lower bound [lit: Rosser–Iwaniec β-sieve, κ = 1, β = 2; Friedlander–Iwaniec, Opera de Cribro, Thm 11.13
   type, number from memory; Halberstam–Richert Ch. 8].* For s = log D/log z ≥ 2:
   S(𝒜, P, z) ≥ X V(z)(f(s) − o(1)) − Σ|R_d|, f(s) = 2e^γ log(s − 1)/s (2 ≤ s ≤ 4). Here
   s → (1 − δ)/(½ − δ) = 2 + 2δ/(1 − 2δ) > 2 + 2δ, and f(s) ≥ e^γ(s − 2)/3 for s ≤ 3. So
   **S ≥ c₁ δ · x/(log x)²** for x ≥ x₀(δ), with c₁ > 0 absolute.
5. *Shape of the survivors.* For a counted p, neither N_T has a prime factor in P below z. N₂ ≡ p/4 ≡ 1
   and N₁ ≡ 1/4 ≡ 1 (mod 3), so each N_T has an even number of prime factors ≡ 2 (mod 3), all ≥ z (2 and 5 excluded
   above). N_T < x < z³ (δ < 1/6), so the number is 0 or 2. If it is 0 for both, p is counted in the theorem.
6. *Switching.* Let 𝒯₂ count p with N₂ = m q₁ q₂, z ≤ q₁ ≤ q₂, q_i ≡ 2 (mod 3), m ≤ x/z² = x^{2δ} with all prime
   factors ≡ 1 (mod 3), and N₁ free of P-primes below z. Fix m, q₁ and let n = q₂ ≤ Y = (x + 3)/(4mq₁) (≥ z):
   p = 4mq₁n − 3 prime, n prime, N₁ = 3mq₁n − 2 free of P-primes below Y^{1/10}. An upper-bound sieve of dimension
   1 + 1 + ½ on the integers n ≤ Y (remainders trivial) [lit: Selberg / β-sieve upper bound; Halberstam–Richert Thm 2.2
   type] gives ≪ Y/(log Y)^{5/2}·(mq₁/φ(mq₁))³. Summing, with Σ_{z≤q₁≤√x} 1/q₁ ≤ 3δ and
   Σ_{m ≤ x^{2δ}, m 1-mod-3-smooth} (m/φ(m))³/m ≪ (2δ log x)^{1/2}:
   **𝒯₂ ≪ δ^{3/2} x/(log x)²**. The same for 𝒯₁ (N₁ = m q₁ q₂, p = (4mq₁q₂ − 1)/3, N₂ = (mq₁q₂ + 2)/3), with q₂ in one
   class mod 3.
7. *End.* #{…} ≥ S − 𝒯₁ − 𝒯₂ ≥ (c₁δ − C₂δ^{3/2}) x/(log x)² > 0 for δ ≤ δ₀ = (c₁/2C₂)². So θ₀ = 1 − δ₀. ∎

This writes out Brief 57 §3.2, which flagged it as a sketch; I checked each step but not the sieve constants'
uniformity in m (they enter only through (mq₁/φ(mq₁))^{O(1)}, which the m-sum absorbs). Label: **paper**, with the
quoted sieve theorems as **lit** (numbers from memory).

**Remark A′ (any two pairs) [sketch].** The same proof works for any two distinct pairs (T, e), (T′, e′): take
r ≡ 1 (mod every prime dividing 840ee′) — then χ_e(r) = χ_{e′}(r) = 1 and, by Lemma D, no prime dividing 840ee′ is a
P-factor — and sieve by P_e on N_T, P_{e′} on N_{T′} (κ = 1). Instances: `NoWitnessWith p e` for one e ≥ 7 (both
kinds); kind II at e = 3 and 7 (least kind-II e ≥ 11). Neither improves "e₁ ≥ 7".

**Relation to the literature.** Friedlander–Iwaniec, "Hyperbolic prime number theorem", Acta Math. 202 (2009) 1–19,
prove Σ_{n≤x} r(n − 2)r(n + 2)Λ(n) ≫ x under a level hypothesis between BV and EH: primes p with p ± 2 both sums of two
squares. [lit; abstract and Theorem 4 seen] Theorem A is the same problem with χ₋₃ in place of χ₋₄ and the shifts
(p + 3)/4, (3p + 1)/4, and needs the same kind of hypothesis. Their method is different (r = 1 ∗ χ, not a sieve), so
their exact θ does not transfer; I did not compare thresholds.

## 3. Theorem B: an unconditional small-divisor version for every E [paper]

**Theorem B.** Let S be a finite set of integers e ≡ 3 (mod 4), κ = |S|. There are c = c(S) > 0 and x₀(S) such that for
x ≥ x₀, at least ≫_S x/(log x)^{1+κ} hard primes p ≤ x have:

> for every e ∈ S and T ∈ {I, II}, N_T(p, e) has no prime factor q < x^c with χ_e(q) = −1.

**Corollary B.** For such p and e ∈ S, every condition C(T, e, a) (a·d | N_T, e | a + d) has max(a, d) ≥ p^c, by §1.1.
In particular every a = 1 condition at e ∈ S uses a divisor d ≥ p^c. Writing e₁(p; y) for the least e with an a = 1
condition via a divisor d ≤ y:

> for every E, ≫_E x/(log x)^{1+k(E)} hard p ≤ x have e₁(p; p^{c(E)}) > E.

So **"e₁ is unbounded" holds unconditionally if one only counts conditions with divisors below p^{c(E)}**; c(E) → 0 as
E → ∞ (c ≍ 1/k(E) from the fundamental lemma). What is missing for e₁ itself is exactly the P_e-primes above p^{c}.

*Proof.* W = 840·rad(∏_{e∈S} e); fix r mod W with r mod 840 ∈ EXC and r ≡ 1 mod every prime q | W, q > 7. By Lemma D
(and Lemma C for q = 2), no prime q | W is ever a P_e-factor of N_T(p, e), e ∈ S. Sift p ≤ x, p ≡ r (W), by the primes
q ∤ W, q < z, with Ω(q) = {−e, −e⁻¹ mod q : e ∈ S, χ_e(q) = −1}. By Lemma D, |Ω(q)| ≤ (q − 1)/2, so g(q) = |Ω(q)|/(q − 1) ≤ ½.
By Mertens in progressions mod e, Σ_{w≤q<z} g(q) log q = κ log(z/w) + O_S(1) (each e contributes two classes on half the
primes; coincident classes only lower it). Level D = x^{1/2}(log x)^{−B}/W by Bombieri–Vinogradov, as in Brief 57 Step 4.
Fundamental lemma [lit: Opera de Cribro Lemma 6.3, as cited in `he-almost-all.md`; Halberstam–Richert Thm 2.5]: for
s = log D/log z ≥ s₀(S), S(𝒜, z) ≥ ½ X V(z) − Σ|R_d|, and V(z) ≫_S (log x)^{−κ}. Take z = D^{1/s₀}, c < 1/(2s₀). ∎

For S = {3} (κ = 1) the linear sieve (Theorem A's step 4 at level ½) allows any s > 2: **c = 1/4 − η for every η > 0**.
Then, by parity, each N_T(p, 3) has 0, 2 or 4 prime factors ≡ 2 (mod 3), all > x^{1/4−η}. Computed: at x = 10⁶, 1,385
hard primes have N₁, N₂(p, 3) free of such primes below x^{1/4}; 890 of them (64%) have none at all (e₁ ≥ 7); the
ratio count·(log x)²/x is 0.229, 0.243, 0.264 at 10⁴, 10⁵, 10⁶, slowly rising, consistent with order x/(log x)².
**[computed]**

Constants are ineffective (Siegel, through BV); under GRH they are effective (§4.3).

## 4. Where each route stops

### 4.1 Unconditionally: two pairs (e = 3, both kinds) [judgement + lit]

Level ½ and κ = 1: the linear sieve needs s > 2, so z < x^{1/4}. The survivors may carry two (or four) P-primes in
[x^{1/4}, x^{3/4}], and the switching sum Σ 1/q₁ over [x^{1/4}, x^{1/2}] is ≈ log 2, not small: the leftover is of the
same order as the main term. A Chen-type numerical comparison (explicit sieve constants, switching with a
Bombieri–Vinogradov theorem for the bilinear sequence 4mq₁q₂ − 3) is the only sieve route I see; I did not try it, and
it is exactly what would be needed for Friedlander–Iwaniec's problem at θ = ½, whose lower bound is still conditional:
Sedunova (arXiv 2609.28200, 2026) proves the square-free and almost-prime analogues unconditionally and says the prime
lower bound needs a level hypothesis close to 1. Nath–Xie (arXiv 2501.16723) get p − 1 a sum of two squares with p + 2
only almost-prime (Ω ≤ 9; ≤ 3 under an EH variant). **[lit, abstracts/intros read]** So "e₁ ≥ 7 infinitely often" is at
the current frontier, unconditionally open; the brief's "e ∈ {3, 7} with both kinds" is further out.

### 4.2 Under EH: three or more pairs

κ ≥ 3/2. With level 1, known sieves have β_κ > 2, so z ≤ x^{1/β_κ} < x^{1/2−c}; the two-large-prime configurations
range over q₁ ∈ [x^{1/2−c}, x^{1/2}] with Σ 1/q₁ ≍ c, which no longer shrinks against the main term. Theorem A's
mechanism (η^{3/2} against η) is gone. The "Generalized EH" (Bombieri–Friedlander–Iwaniec) does not raise the level
beyond 1 either, so it does not help. **e₁ ≥ 11 is not reachable by these methods under any standard distribution
hypothesis.** Under H it is (Lean, `prop3`).

The a = 1 relaxation does not rescue this: at e ≥ 7 it removes only some of the leftover configurations (those whose
P-primes avoid the classes −d⁻¹ for small divisors d), a constant factor, while the obstruction is in the exponent.

### 4.3 GRH

GRH gives |π(x; k, a) − li(x)/φ(k)| ≪ x^{1/2} log² x for each k, so level x^{1/2}/(log x)^{B}: the same as BV, and
no more (no known implication GRH ⇒ A(θ) for θ > ½). So GRH proves nothing beyond Brief 57 and Theorem B, but makes
them **effective** (Siegel's ineffective constant is the only one). GRH also gives n₂(p) ≤ 2(log p)² [lit: Bach 1990,
from memory], so the "n₂(p) large" mechanism of §1.2 reaches only P-primes below 2(log p)².

### 4.4 e₁ in place of e₀

No gain in dimension (§1.3). Every result above is the same for e₀ and e₁: Theorem A gives e₀ ≥ 7, and Theorem B's
Corollary holds for all conditions, not only a = 1.

## 5. Possible next steps

* Lean: Lemma D is short with Mathlib's `jacobiSym.quadratic_reciprocity`; with it, "χ_e(p)-free small factors" lemmas,
  and Corollary B's deduction (sifted ⇒ every C(T, e, a) has max(a, d) ≥ z) are Lean-ready. Theorems A and B need sieve
  inputs that Mathlib lacks; as with `HypH` / Brief 61, they can be stated with the sieve count as an explicit Prop.
* Paper: a Chen-type numerical attempt at §4.1 (level ½, κ = 1) would decide whether e₁ ≥ 7 i.o. is provable
  unconditionally. I expect it to fail for the same reason as Friedlander–Iwaniec's problem, but did not check.

## 6. Files

* `scripts/analysis/e1_unbounded_check.py` (Python + sympy, 5 s at 10⁶): Lemma D, the parity claim, and Theorem B's
  count for S = {3}. Output in §1.2 and §3.
