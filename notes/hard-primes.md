# Hard primes and hard cores (Brief 22)

Branch `delegate/hard-primes`. Track C of `claude/ROADMAP.md`, following Brief 15 (`notes/per-prime.md`)
and Brief 6 (`notes/hard-cores.md`). Nothing here proves the conjecture or any new case of it.

Labels: **[paper]** an argument written out here, not checked in Lean; **[computed]** exhaustive
computation in the stated range; **[computed, bounded]** exhaustive only up to a stated bound;
**[paper + computed]** a proof whose finite part is a computation, exhaustive within bounds proved on
paper; **[heuristic]** not a proof.

## 0. Answer, in short

Throughout, p is a prime in Mordell's six classes mod 840 (so p ≡ 1 mod 24), ℓ = n₂(p) is its least
non-residue prime, and s = p mod ℓ (a non-residue mod ℓ). A *witness* is a `witOK` witness (§1).

1. **A family for every ℓ [paper].** Let G_ℓ be the residues −e and −1/e mod ℓ, where (a, b, e) runs
   over ab = kℓ with k ∈ {1, 2, 3, 6}, e | a + b and e ≡ −1 (mod 4k). Every n ≡ 1 (mod 24) with
   n mod ℓ ∈ G_ℓ has the explicit witness (a, b, e), with ab ≤ 6ℓ, for **every** prime ℓ
   (Theorem 1). G_ℓ is a set of non-residues closed under s ↦ 1/s. It contains −1, −2, −3, −7
   whenever these are non-residues mod ℓ. This explains Brief 15's "ab ≤ 6ℓ outside S_ℓ".
2. **No family at all on the rest, mostly [paper + computed].** Let W_ℓ be the non-residues s for
   which the profinite point ξ_ℓ(s) (s at ℓ, 1 at every other prime) lies in no witness class. A
   reduction plus a bounded Diophantine equation decides this exactly (Theorem 2). For s ∈ W_ℓ, no
   finite set of witnesses covers the primes with n₂(p) = ℓ and p ≡ s (mod ℓ). Quantitatively: for
   every X there are infinitely many such primes all of whose witnesses have ab > X, with n₂ fixed
   at ℓ. For example 2, 3, 5 and 13 lie in W_ℓ for every prime ℓ > 7 at which they are non-residues
   (Theorem 3).
3. **ℓ ≤ 61 [computed].** The non-residues split as **G_ℓ ⊔ W_ℓ ⊔ P_ℓ** (table in §4):
   * S_ℓ ⊆ W_ℓ ∪ P_ℓ always, and S_ℓ = W_ℓ for ℓ = 11, 19, 23, 29, 31, 41, 43, 47, 59, 61.
   * P_ℓ is non-empty only for ℓ = 23, 31, 47, 53, 59 (18 residues). There ξ_ℓ(s) is covered, but
     U(ℓ, s) is not covered at any modulus tried. Each such s has an explicit point of U(ℓ, s) with
     no witness of ab ≤ 10⁶ [computed, bounded].
   * **Answer to question 1 of the brief.** The family exists, and is G_ℓ (one witness per residue),
     exactly for ℓ ∈ {11, 19, 29, 41, 43, 61}, where NR_ℓ ∖ S_ℓ = G_ℓ.
   * For ℓ ∈ {13, 17, 37, 53} there are residues outside S_ℓ in W_ℓ, so no witness family exists
     there [paper + computed]:
     * 13: 5, 8;
     * 17: 3, 6 (the "3 or 6" of Brief 15);
     * 37: 5, 15, 23, 29;
     * 53: 12, 21, 31, 33, 45, 48.
   * For ℓ ∈ {23, 31, 47, 59} the residues outside S_ℓ in P_ℓ have no witness family with
     ab ≤ 10⁶ [computed, bounded].
   * Brief 6's hard core is cut by Elsholtz–Tao *families*, whose witness grows with p. That is why
     it is smaller than W ∪ P at ℓ = 13, 17, 23, 31, 37, 47, 53, 59.
4. **Check on all primes < 10¹¹ [computed].** All 128,671,219 primes of Brief 15's range were
   checked:
   * The 65,113,122 primes with p mod n₂ ∈ G_{n₂} have the table's witness, checked directly:
     0 failures.
   * 16,484,794 primes have p mod n₂ outside both S_{n₂} and G_{n₂}. These are exactly where the
     brief's premise fails.
   * All 4,113 extreme primes of 10⁹–10¹¹ (least ab ≥ 1500) with n₂ ≤ 61 have p mod n₂ ∈ W ∪ P,
     against 82% in S (Brief 15).
   * Below 10⁹, the top 5% by least ab lie in W ∪ P for every ℓ ≤ 61.
5. **The recursion (question 2) [computed; mechanism paper].**
   * Every least witness below 10⁹ has exactly **one** non-residue prime q of p to an odd power in
     ab, with a 7-smooth cofactor in 99.9% of cases.
   * When p mod ℓ ∈ W ∪ P, the least witness avoids ℓ in 95% of cases. It moves to the next
     non-residue: q₂ in 37%, q₃ in 20%, and so on.
   * One level down the same split G / W / P applies at ℓ', unchanged: Theorem 1 does not look at
     p mod ℓ.
   * Two-level covering (s at ℓ, s' at ℓ') at modulus 2⁵·3²·5²·7·ℓ·ℓ':
     * W × W is never covered (1,636 of 1,636 pairs);
     * a pair is covered jointly ("J") only when one side is in P (72 pairs);
     * otherwise hardness is a product.
   * So the hard primes are those that miss G at n₂, at q₂, at q₃, …. The 10⁹–10¹¹ extremes miss it
     at about 60 consecutive non-residue primes.
6. **A uniform statement (question 3).**
   * **True, with C = 6:** "ab ≤ 6·n₂(p) whenever p mod n₂ ∈ G_{n₂}" (Theorem 1). C = 6 is attained.
     This covers 50.6% of the primes with n₂ ≤ 61 below 10⁹.
   * **False:** "ab ≤ C·n₂ outside S_ℓ" fails for every C at ℓ = 13, 17, 37, 53 (W ∖ S, proved). It
     fails for C < 10⁶/ℓ at ℓ = 23, 31, 47, 59 (P ∖ S).
   * **What a uniform statement needs:** an exceptional set containing W_ℓ for every ℓ, so
     essentially NR_ℓ ∖ G_ℓ.
   * **Conjecture A:** U(ℓ, s) is finitely coverable by witnesses iff s ∈ G_ℓ. True for ℓ ≤ 61,
     with P only to depth 10⁶.
   * Since |G_ℓ| grows only like a divisor count, a bound in terms of n₂ alone can reach only about
     half of all primes. A real per-prime bound has to follow the chain n₂, q₂, q₃, … (§7).

## 1. Setting

**Witnesses.** For a, b, e ≥ 1 with e | a + b:
- **Type II:** the class n ≡ −e (mod 4ab). This is `witOK` kind 2, (2, a, b, e), at modulus 4ab.
- **Type I:** the class ne ≡ −1 (mod 4ab). This is kind 1, (1, a, b, (a+b)/e), at modulus 4ab·(a+b)/e,
  since n(a+b) + c = c(ne + 1).

`witOK_sound` [Lean] turns either one into ES(n) for every n in the class. By Brief 14 [Lean], ES(p)
for a prime p is equivalent to p lying in some witness class.

**The sets.** For a prime ℓ ≥ 11 and a non-residue s mod ℓ, let U(ℓ, s) be the set of n with
n ≡ 1 (mod 8), n ≡ 1 (mod 3), n a non-zero square mod every prime 5 ≤ q < ℓ, and n ≡ s (mod ℓ). By
reciprocity (p ≡ 1 mod 4), the primes in U(ℓ, s) are exactly the primes in Mordell's six classes
with n₂(p) = ℓ and p ≡ s (mod ℓ).

**Lemma 1.1 (compactness) [paper].** View classes as clopen subsets of Ẑ. The following are
equivalent:
- (i) finitely many witness classes contain all but finitely many primes of U(ℓ, s);
- (ii) every point of U(ℓ, s) ∩ Ẑ^× lies in some witness class.

*Proof.* (ii) ⇒ (i): U ∩ Ẑ^× is compact, so finitely many of the open classes cover it.
(i) ⇒ (ii): suppose x ∈ U ∩ Ẑ^× lies in none of the finitely many classes. Their union is clopen,
so some class n ≡ x (mod M) avoids it and lies in U. That class contains infinitely many primes,
because x is a unit (Dirichlet). ∎

So a "family of witnesses for the primes with n₂ = ℓ, p ≡ s" exists iff every unit point of U(ℓ, s)
is in a witness class. A single uncovered point kills it.

**Lemma 1.2 (quantitative form) [paper].** Let X ≥ ℓ and let x ∈ U(ℓ, s) ∩ Ẑ^× lie in no witness
class with ab ≤ X. Then infinitely many primes p with n₂(p) = ℓ and p ≡ s (mod ℓ) have no witness with ab ≤ X.

*Proof.* Take p ≡ x modulo lcm{4ab : ab ≤ X} (Dirichlet). A witness of p with ab ≤ X has a class
mod 4ab that contains p, hence x. Such p is ≡ x mod q for every prime q ≤ X, so n₂(p) = ℓ. ∎

**Lemma 1.3 (inversion) [paper].** The map n ↦ 1/n on Ẑ^× sends the Type II class (a, b, e) to the
Type I class (a, b, e) and back, since n ≡ −e ⟺ (1/n)·e ≡ −1. It sends U(ℓ, s) to U(ℓ, 1/s). So
every property below ("covered by one witness", "finitely coverable", "contains an uncovered point")
is the same for s and 1/s. This is the inversion symmetry S_ℓ = S_ℓ⁻¹ that Brief 6 observed, at least
for the witness part. Checked: G_ℓ, W_ℓ and P_ℓ below are closed under inversion for every ℓ ≤ 61
[computed].

## 2. The family G_ℓ (question 1) [paper]

**Theorem 1.** Let ℓ ≥ 5 be prime and k ∈ {1, 2, 3, 6}. Let a·b' = k, b = b'ℓ, and let e | a + b
with e ≡ −1 (mod 4k).
- If n ≡ 1 (mod 24) and n ≡ −e (mod ℓ), then 4ab | n + e. So (2, a, b, e) is a witness for n at
  modulus 4kℓ.
- If n ≡ 1 (mod 24) and n ≡ −1/e (mod ℓ), then 4ab | ne + 1. So (1, a, b, (a+b)/e) is a witness.

*Proof.* 4ab = 4k·ℓ with 4k | 24, and gcd(ℓ, 4k) = 1. Since n ≡ 1 ≡ −e (mod 4k) and n ≡ −e (mod ℓ),
CRT gives n ≡ −e (mod 4kℓ). The Type I case is the same with ne ≡ −1. Here gcd(e, ℓ) = 1, since
e | a + b and ℓ ∤ a + b for k < ℓ. ∎

So G_ℓ := {−e, −1/e mod ℓ : such (k, a, b, e)} is an explicit finite list for every ℓ. Its witnesses
have ab ∈ {ℓ, 2ℓ, 3ℓ, 6ℓ}, and the theorem does not use the residues of n at any other prime.

**G_ℓ consists of non-residues [paper].** Take the Type II residue −e. Since e | a + b, b ≡ −a (mod e),
so the Jacobi symbol (ab/e) = (−a²/e) = (−1/e) = −1, because e ≡ 3 (mod 4). Also (2/e) = 1 when 2 | k,
because e ≡ −1 (mod 8), and (3/e) = (e/3)·(−1) = 1 when 3 | k. So (ℓ/e) = −1, and reciprocity gives
(−e/ℓ) = −1. Type I gives the same character, since −1/e ≡ −e·e⁻² (mod ℓ). In other words a
Brief 15-type non-residue is built in, and G_ℓ ∩ (residues) = ∅.

**Small negative residues [paper].** For every prime ℓ > 11:

| target | condition | witness |
|---|---|---|
| −1 | ℓ ≡ 3 (mod 4) (exactly when −1 is a non-residue) | (1, 2ℓ, 2ℓ+1), Type II: 2ℓ+1 ≡ 7 (mod 8) |
| −2 | ℓ ≡ 5 (mod 8) | (1, ℓ, (ℓ+1)/2), Type I |
| −2 | ℓ ≡ 7 (mod 8) | (1, 3ℓ, (3ℓ+1)/2), Type I: (3ℓ+1)/2 ≡ −1 (mod 12) |
| −3 | ℓ ≡ 2 (mod 3), i.e. (−3/ℓ) = −1 | (1, ℓ, 3), Type II |
| −7 | ℓ ≡ 6 (mod 7) | (1, ℓ, 7) |
| −7 | ℓ ≡ 3 (mod 7) | (1, 2ℓ, 7) |
| −7 | ℓ ≡ 5 (mod 7) | (2, ℓ, 7) |

So −k ∈ G_ℓ whenever −k is a non-residue, for k = 1, 2, 3, 7 [paper; also checked for all ℓ < 3000]. This
explains part of Brief 6's pattern 2. Its other cases, k = 4, 8, 15, are covered there by
Elsholtz–Tao families, not by witnesses: −4 is in P₂₃, for example.

**Size.** |G_ℓ| is at most twice the number of admissible divisors e of ℓ+1, 2ℓ+1, ℓ+2, 3ℓ+1,
ℓ+3, 6ℓ+1, 3ℓ+2, 2ℓ+3, ℓ+6. Its mean over ℓ ≤ 10⁴ is 14.1, against (ℓ − 1)/2 non-residues. So
G_ℓ is a vanishing proportion of the non-residues as ℓ grows.

**Lean.** Theorem 1 is a direct corollary of `witOK_sound` for each fixed (k, a, b, e). The uniform
statement in ℓ is a two-line congruence argument. This is small.

## 3. The obstruction set W_ℓ [paper + computed]

Fix an integer τ ≥ 1 and a prime ℓ ∤ τ. Let ξ = ξ_ℓ(τ) be the point that is τ in Z_ℓ and 1 in Z_q for
every q ≠ ℓ. (Brief 9 treated ℓ = 17, τ = 5, 7; this is the same argument for general τ and ℓ.)

**Lemma 3.1 (reduction).** Suppose a witness class (a, b, e) contains ξ. Write a = ℓ^α a₁ and
b = ℓ^β b₁ with ℓ ∤ a₁b₁, and α ≤ β by symmetry. Then α < β, and (a₁, Z b₁, e) with Z = ℓ^(β−α) is a
witness class of the same type containing ξ. Moreover e = 4a₁b₁k − 1 for some k ≥ 1.

*Proof.* At every prime of 4a₁b₁ the point is 1, so e ≡ −1 (mod 4a₁b₁) for both types. Hence
e ≥ 4a₁b₁ − 1 > a₁ + b₁.
- If α = β = 0, then e | a₁ + b₁ is impossible.
- If α = β ≥ 1, then ℓ ∤ e, because e ≡ −τ or −1/τ (mod ℓ). So e | a₁ + b₁, which is again
  impossible.

So α < β. Then e | ℓ^α(a₁ + Z b₁) and gcd(e, ℓ) = 1 give e | a₁ + Z b₁. The new modulus 4a₁Zb₁ has
the same prime-to-ℓ part and a smaller ℓ-part. ∎

**The equation.** Write c₁e = a₁ + Zb₁ (c₁ ≥ 1, ℓ ∤ c₁).
- The Type II condition τ ≡ −e (mod Z) becomes a₁ + τc₁ = μZ with μ ≥ 1.
- The Type I condition τe ≡ −1 (mod Z) becomes τa₁ + c₁ = μZ.

Multiply c₁e = a₁ + Zb₁ by μ:

  (★) 4μk·a₁b₁c₁ = B_a·a₁ + B_c·c₁, with (B_a, B_c) = (b₁ + μ, τb₁ + μ) (II) or (τb₁ + μ, b₁ + μ) (I).

Conversely, a positive solution of (★) with μ | a₁ + τc₁ (resp. τa₁ + c₁) gives a witness class
(a₁, Zb₁, 4a₁b₁k − 1) containing ξ_ℓ(τ) whenever Z is a power of ℓ.

**Bounds.** Let m = min(a₁, c₁).
1. From (★), M·a₁c₁ ≤ (B_a + B_c)·max(a₁, c₁) with M = 4μkb₁. So
   m ≤ (τ+1)/(4μk) + 1/(2kb₁) ≤ (τ+1)/(4μk) + 1/2.
2. Since m ≥ 1, this gives μk ≤ (τ+1)/2.
3. Fix the variable equal to m. The other one is y = m(λ_x b₁ + μ)/(G b₁ − μ), where λ_x, λ_y ∈ {1, τ}
   are the b₁-coefficients and G = 4μkm − λ_y ≥ 1.
4. Then G·y − mλ_x = mμ(G + λ_x)/(Gb₁ − μ) is a positive integer. So b₁ ≤ μ(1 + m(G + λ_x))/G.

All variables are bounded, so for each τ the set Z(τ) of moduli is finite and computable.
`hp_xi_ab.py` enumerates it exactly within these bounds.

**Theorem 2.** ξ_ℓ(τ) lies in a witness class iff some Z ∈ Z(τ) is a power of ℓ. Define
W_ℓ := {non-residues s : ξ_ℓ(s) lies in no witness class}, with s taken as the integer 1 ≤ s < ℓ.
By Lemmas 1.1 and 1.2, for s ∈ W_ℓ:
- no finite set of witnesses covers the primes with n₂(p) = ℓ and p ≡ s (mod ℓ);
- for every X, infinitely many of them have every witness with ab > X.

Since n₂(p) = ℓ is fixed, **ab/n₂ is unbounded on every residue of W_ℓ.**

**Checks [computed].**
1. A brute force over a box (τ ≤ 40, μ < 8, k < 6, a₁, b₁ < 80) finds 1,058 solutions of (★), all in
   the enumeration.
2. For all 235 pairs (ℓ ≤ 61, s a non-residue), an independent program `hp_point.c` searched every
   witness class with ab ≤ 2·10⁵ for ξ_ℓ(s). It finds one exactly when (★) does, with the same least
   ab. The largest least ab is 1,416.
3. τ = 5, 7 reproduce Brief 9's moduli: {2, 3, 6, 7, 8, 12} and {2, 5, 10, 11, 15, 18, 22, 23, 30, 44}.

**Theorem 3 (a uniform family of hard residues).**
- Z(2) = {3, 5}, Z(3) = {2, 5, 7, 10}, Z(5) = {2, 3, 6, 7, 8, 12}, and Z(13) has no prime-power
  element > 7.
- Hence for every prime ℓ > 7, each of 2, 3, 5, 13 is in W_ℓ whenever it is a non-residue mod ℓ.
- More generally, for each integer τ the primes ℓ with ξ_ℓ(τ) covered form a finite list:

| τ | primes ℓ with ξ_ℓ(τ) covered |
|---|---|
| 6 | {13} |
| 7 | {11, 23} |
| 8 | {11, 19} |
| 10 | {11, 17, 23} |
| 11 | {13, 17, 23, 47} |
| 12 | {17, 19} |
| 14 | {17, 19, 29} |
| 15 | {19, 23, 31, 47, 79} |
| 17 | {23} |

For every other prime ℓ at which τ is a non-residue, τ ∈ W_ℓ. τ up to 40 is in
`notes/hard-primes-data/tau-moduli.txt`.
- Brief 6's pattern 4 (2 ∈ S_ℓ for every ℓ ≡ ±3 mod 8 up to 61) is the case τ = 2. It holds for
  every such ℓ.
- Small positive non-residues are hard and small negative ones are easy (§2). The obstruction is
  the sign.

## 4. ℓ ≤ 61: the table [computed; G, W by theorem]

NR_ℓ = G_ℓ ⊔ W_ℓ ⊔ P_ℓ, with P_ℓ := NR_ℓ ∖ (G_ℓ ∪ W_ℓ) (full data in
`notes/hard-primes-data/classes.json`).

| ℓ | \|NR\| | G_ℓ | W_ℓ | P_ℓ | S_ℓ (Brief 6) vs W_ℓ |
|---|---|---|---|---|---|
| 11 | 5 | 7, 8, 10 | 2, 6 | — | S = W |
| 13 | 6 | 6, 11 | 2, 5, 7, 8 | — | S = W ∖ {5, 8} |
| 17 | 8 | 10, 11, 12, 14 | 3, 5, 6, 7 | — | S = W ∖ {3, 6} |
| 19 | 9 | 8, 12, 14, 15, 18 | 2, 3, 10, 13 | — | S = W |
| 23 | 11 | 11, 15, 20, 21, 22 | 5, 14 | 7, 10, 17, 19 | S = W |
| 29 | 14 | 14, 18, 19, 21, 26, 27 | 8 residues | — | S = W |
| 31 | 15 | 15, 22, 24, 29, 30 | 8 residues | 23, 27 | S = W |
| 37 | 18 | 18, 22, 32, 35 | 14 residues | — | S = W ∖ {5, 15, 23, 29} |
| 41 | 20 | 26, 27, 30, 34, 35, 38 | 14 residues | — | S = W |
| 43 | 21 | 20, 28, 32, 39, 42 | 16 residues | — | S = W |
| 47 | 23 | 20, 23, 31, 40, 44, 45, 46 | 8 residues | 11, 15, 22, 30, 35, 39, 41, 43 | S = W |
| 53 | 26 | 23, 26, 30, 35, 50, 51 | 18 residues | 34, 39 | S = (W ∖ {12, 21, 31, 33, 45, 48}) ∪ {34, 39} |
| 59 | 29 | 39, 42, 44, 47, 52, 54, 55, 56, 58 | 18 residues | 18, 23 | S = W |
| 61 | 30 | 26, 30, 38, 53, 54, 59 | 24 residues | — | S = W |

The witnesses of G_ℓ (Type II = n ≡ −e mod 4ab; Type I = ne ≡ −1 mod 4ab):

| ℓ | s: witness (a, b, e) |
|---|---|
| 11 | 7: I(1,11,3); 8: II(1,11,3); 10: II(1,22,23) |
| 13 | 6: II(1,13,7); 11: I(1,13,7) |
| 17 | 10: II(1,34,7); 11: I(1,17,3); 12: I(1,34,7); 14: II(1,17,3) |
| 19 | 8: I(2,19,7); 12: II(2,19,7); 14: I(1,114,23); 15: II(1,114,23); 18: II(1,38,39) |
| 23 | 11: II(1,69,35); 15: I(1,23,3); 20: II(1,23,3); 21: I(1,69,35); 22: II(1,46,47) |
| 29 | 14: II(1,29,15); 18: II(1,87,11); 19: I(1,29,3); 21: I(1,87,11); 26: II(1,29,3); 27: I(1,29,15) |
| 31 | 15: II(1,93,47); 22: I(1,62,7); 24: II(1,62,7); 29: I(1,93,47); 30: II(1,62,63) |
| 37 | 18: II(1,37,19); 22: II(1,74,15); 32: I(1,74,15); 35: I(1,37,19) |
| 41 | 26: I(3,41,11); 27: I(1,41,3); 30: II(3,41,11); 34: II(1,41,7); 35: I(1,41,7); 38: II(1,41,3) |
| 43 | 20: I(2,43,15); 28: II(2,43,15); 32: II(1,43,11); 39: I(1,43,11); 42: II(1,86,87) |
| 47 | 20: I(2,47,7); 23: II(1,141,71); 31: I(1,47,3); 40: II(2,47,7); 44: II(1,47,3); 45: I(1,141,71); 46: II(1,94,95) |
| 53 | 23: I(2,159,23); 26: II(1,53,27); 30: II(2,159,23); 35: I(1,53,3); 50: II(1,53,3); 51: I(1,53,27) |
| 59 | 39: I(1,59,3); 42: I(1,118,7); 44: II(1,59,15); 47: II(1,354,71); 52: II(1,118,7); 54: I(1,354,71); 55: I(1,59,15); 56: II(1,59,3); 58: II(1,118,119) |
| 61 | 26: I(2,61,7); 30: II(1,61,31); 38: II(1,183,23); 53: I(1,183,23); 54: II(2,61,7); 59: I(1,61,31) |

**No multi-witness families.** For every s ∈ NR ∖ (G ∪ W), I searched witness coverings of
U(ℓ, s) at the moduli 840ℓ, 2⁵3²5²7ℓ, 2⁵3²5²7²ℓ² and 2⁵3²5²7²·11·ℓ². This is exhaustive over all
witness classes with 4ab dividing the modulus. None covers. Every residue covered at any of these
moduli is already in G_ℓ and covered by its one witness at 840ℓ. So in this range "finitely
coverable" = G_ℓ, with P_ℓ only bounded-checked.

**P_ℓ [computed, bounded].** Here ξ_ℓ(s) is covered, but the twisted points are not:
- The uncovered part of U(ℓ, s) at 2⁵3²5²7ℓ is, for example, all of p ≡ 4 (mod 5) for
  (23, 7), (23, 10), (47, 35), (47, 43), (53, 34) and (53, 39).
- It lies inside p ≡ 2, 4 (mod 7) for (47, 11), (47, 30), (47, 39) and (47, 41).
- It is a mixture elsewhere (`unc_share_by_res` in classes.json).
- For every s ∈ P_ℓ, `hp_classify.py` gives an explicit integer r. The point that is r at every
  prime ≤ ℓ and 1 elsewhere lies in U(ℓ, s) and in **no witness class with ab ≤ 10⁶**, an exhaustive
  check by `hp_point`.
- By Lemma 1.2, infinitely many primes with n₂ = ℓ and p ≡ s need ab > 10⁶. An example for
  (23, 7) is r = 486,602,146,408,849.
- Some of these twisted points do have witnesses with ab between 10⁵ and 10⁷, using large residue
  primes in ab. No point is known to be uncovered at every level, so P_ℓ ⊆ "not finitely coverable"
  is **not proved**. A (★)-type argument for points with two special primes leads to
  (DU − τb₁)(DV − τa₁) = a₁b₁(D + τ)² (D = 4a₁b₁k − 1), which I could not bound.

**Conjecture A [heuristic; true for ℓ ≤ 61 modulo P to depth 10⁶].** U(ℓ, s) is finitely
witness-coverable iff s ∈ G_ℓ.

## 5. Check on all primes < 10¹¹ [computed]

`hp_check.c` sieves the primes p < 10¹¹ in Mordell's six classes:
- 128,671,219 primes, the same count as Brief 15. 6 s per half on 2 cores.
- For each prime it computes n₂ and the class of p mod n₂.
- When p mod n₂ ∈ G_{n₂}, it checks the table's witness against p directly: 4ab | p + e or
  4ab | pe + 1, and e | a + b.
- It also computes L(p) (§7) and checks that witness.

| n₂ | G | W | P |
|---|---|---|---|
| 11 | 38,605,482 | 25,735,576 | 0 |
| 13 | 10,726,421 | 21,448,936 | 0 |
| 17 | 8,042,698 | 8,040,348 | 0 |
| 19 | 4,466,244 | 3,574,544 | 0 |
| 23 | 1,828,182 | 730,822 | 1,462,832 |
| 29 | 862,745 | 1,149,288 | 0 |
| 31 | 334,163 | 536,579 | 134,120 |
| 37 | 111,749 | 389,909 | 0 |
| 41 | 75,082 | 175,617 | 0 |
| 43 | 29,470 | 94,317 | 0 |
| 47 | 18,482 | 21,138 | 21,224 |
| 53 | 6,819 | 20,337 | 2,261 |
| 59 | 4,261 | 8,754 | 913 |
| 61 | 1,324 | 5,224 | 0 |

- **G witnesses:** 65,113,122 primes, **0 failures**.
- **The brief's premise fails** for 16,484,794 primes: p mod n₂ is outside S_{n₂} and outside
  G_{n₂}. By n₂: 13 (10,725,006), 17 (4,020,393), 23 (1,462,832), 31 (134,120), 37 (111,523),
  47 (21,224), 53 (6,783), 59 (913).
- **n₂ > 61:** 5,358 primes.
- **Extremes:** all 4,113 extreme primes of 10⁹–10¹¹ with least ab ≥ 1500 have p mod n₂ ∈ W ∪ P
  (3,795 W, 296 P; 22 have n₂ > 61). Their p mod q₂ is also never in G (q₂ ≤ 61: 3,662 W, 245 P).

Below 10⁹ (full least-witness data, `hp_data.py`):

| class of p mod n₂ | primes | max least ab | max ab/n₂ | median ab/n₂ |
|---|---|---|---|---|
| G | 803,859 | 354 | 6.0 | 1.0 |
| W | 763,840 | 2,632 | 218.6 | 3.09 |
| P | 19,859 | 3,657 | 159.0 | 2.70 |

The top 5% by least ab lie in W ∪ P for every n₂ ≤ 61 (share 1.000). Their share in S is 1.000 only
at 11, 19, 29, 41, 43, 61 and as low as 0.35 at 13. The record p = 278,893,729 (ab = 3,657) has
p ≡ 7 (mod 23) ∈ P₂₃ with p ≡ 4 (mod 5): the twisted part of §4.

## 6. Question 2: the next prime, and the recursion

**The shape of the least witness [computed, p < 10⁹].**
- In all 1,587,581 least witnesses exactly one non-residue prime of p divides ab to an odd power.
  An odd number is forced by Brief 15 §4 [paper]; exactly one is the data.
- The cofactor k = ab/(non-residue part) is 1, 2, 3, 5, 4, 10, 6, 14, 9, 7 in that order of
  frequency, and is 7-smooth in 99.90% of cases.
- So the witness is "one non-residue prime q, times a small residue cofactor".

**Which q.** The rank of q among the non-residue primes of p (0 = n₂, 1 = q₂, …):

| class of p mod n₂ | rank 0 | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|---|
| G | 0.889 | 0.070 | 0.026 | 0.007 | 0.003 | 0.002 |
| W | 0.053 | 0.366 | 0.205 | 0.128 | 0.079 | 0.050 |
| P | 0.056 | 0.274 | 0.168 | 0.131 | 0.093 | 0.058 |

So for a hard residue at ℓ = n₂ the witness almost always **skips ℓ**. The 5% that use ℓ are the
conditional coverings of §4, such as ab = 230 = 2·5·23 for p ≡ 7 (mod 23), p ≡ 1 (mod 5).

**The mechanism [paper].** Theorem 1 holds for any non-residue prime q of p, not only for n₂:
- If p mod q ∈ G_q, then p has a witness with ab ≤ 6q, whatever p is modulo the other primes.
- Let L(p) be the least non-residue prime q with p mod q ∈ G_q. Then **least ab ≤ 6·L(p)**.
  Checked on all primes < 10¹¹ with L ≤ 10⁴: 0 failures. L(p) > 10⁴ for 1,991 primes.
- Below 10⁹ the least witness uses q = L(p) in 69% of the hard cases.

**One level down [computed].** Take p hard at ℓ (s ∈ W ∪ P) and the next non-residue ℓ', with all
primes between them residues. The two-level set U(ℓ, s; ℓ', s') was classified at modulus
2⁵·3²·5²·7·ℓ·ℓ' for ℓ ≤ 31 and the next 5 primes ℓ' (`hp_level2.py`, `level2.json`):

| type at ℓ × type at ℓ' | G at ℓ' (paper) | covered jointly (J) | not covered (H) |
|---|---|---|---|
| W × · | 840 | 40 (only with ℓ' type P) | 1,636 (W × W) + 204 (W × P) |
| P × · | 160 | 32 (only with ℓ' type W) | 348 (P × W) + 28 (P × P) |

So the pattern **repeats exactly one level down**: the good residues at ℓ' are G_{ℓ'}, independent
of the conditions at ℓ. A W residue at ℓ' stays hard whatever happened at ℓ. The only interaction
is between a P residue and a W residue. Their uncovered sets sit at complementary residues mod 5
or 7, so witnesses at ℓ and at ℓ' together cover the pair. That happens for 72 of the 2,288 hard pairs.

In the data (primes < 10⁹, hard at n₂, q₂ in the computed range):

| level-2 type | primes | mean least ab | max |
|---|---|---|---|
| G | 336,215 | 33.5 | 318 |
| J | 14,173 | 80.8 | 785 |
| H | 401,465 | 74.9 | 3,657 |

The least ab is at most the level-2 covering bound in every G and J case, as it must be.

**The recursion, as I would state it.** A prime is hard to depth j when p mod q ∉ G_q at its first j
non-residue primes, up to the occasional joint P/W covering.
- At each level the share of escaping residues is |G_q|/|NR_q|, whatever happened below (Theorem 1).
  This is 0.20–0.60 for q ≤ 61 and tends to 0.
- A rough independence model gives Pr(depth ≥ j) ≈ ∏(1 − |G_q|/|NR_q|) [heuristic].
- The extremes of 10⁹–10¹¹ have depth 40–80 (most common ranks of L(p) among their non-residues).
- When the G-chain is long, the least witness is usually a conditional one (cofactor with 5, 7, or
  a residue prime) at an early non-residue, not the G witness at L(p).
- So L(p) is a poor bound in the tail: L(p) reaches 9,973 below 10¹¹ while ab stays below 11,730.

## 7. Question 3: a uniform statement "ab ≤ C·n₂(p) outside S"

- **It needs S_ℓ ⊇ W_ℓ for every ℓ.** On each residue of W_ℓ, ab/n₂ is unbounded (Theorem 2).
  Up to depth 10⁶ it also needs S_ℓ ⊇ P_ℓ.
- With Brief 6's S_ℓ the statement is:
  - **true with C = 6** for ℓ ∈ {11, 19, 29, 41, 43, 61};
  - **false for every C** at ℓ ∈ {13, 17, 37, 53};
  - **false for C < 10⁶/ℓ** at ℓ ∈ {23, 31, 47, 59}.
  The hard core was cut by polynomial families, whose witness grows with p. Those classes are not
  coverable by bounded witnesses.
- **The right version is a theorem:** "if p mod n₂(p) ∈ G_{n₂(p)} then ab ≤ 6·n₂(p)" (Theorem 1).
  C = 6 is attained, for example 6ℓ at (ℓ, s) = (19, 14), (59, 47). Up to Conjecture A, G_ℓ is the
  largest set of residues with any bound of the form ab ≤ C·ℓ.
- **How far it reaches.** Within n₂ ≤ 61 it covers 50.6% of primes below 10⁹. Since
  |G_ℓ|/|NR_ℓ| → 0, the share of primes with n₂ = ℓ that it covers tends to 0 as ℓ grows.
- **What the data support:** exactly this. Within G the maximum of ab/n₂ is 6.0, and outside it 219.
- A useful uniform statement has to follow the non-residue chain instead: ab ≤ 6·L(p) (theorem).
  Better, ab ≤ C·q for the first non-residue q at which p falls in a "good" class with bounded
  cofactor, conditional coverings included. Bounding L(p), or its refinement, for every p is a
  sieve question about p avoiding G_q at all small non-residues q. It is the per-prime problem in
  another form.

## 8. What is not done

- P_ℓ: not proved uncoverable at all levels (only no witness with ab ≤ 10⁶ at an explicit point).
  Conjecture A is open beyond ℓ = 61 and for P.
- The two-level results (§6) are at one modulus (2⁵3²5²7ℓℓ'), not all levels. W × W hardness at
  all levels would need the two-prime version of (★), which I could not bound.
- The depth heuristic (§6) is not a theorem. The tail of L(p) is heavier than the naive independence
  model suggests.
- No Lean. Theorem 1 and the G-tables are Lean-ready (one `witOK` witness per residue). Theorem 2
  needs the (★) enumeration as a certificate.

## 9. Reproduce

```
# on this branch; notes/hard-cores.json and notes/per-prime-data/extremes.tsv come from research-notes
git show origin/research-notes:notes/hard-cores.json > /tmp/hard-cores.json
git show origin/research-notes:notes/per-prime-data/extremes.tsv > /tmp/extremes.tsv
cd scripts/analysis
gcc -O3 -march=native -o hp_point hp_point.c && gcc -O3 -march=native -o hp_check hp_check.c
HARD_CORES=/tmp/hard-cores.json python3 hp_classify.py          # §2–4: classes.json, gtab.txt (4 min)
HARD_CORES=/tmp/hard-cores.json python3 hp_selfcheck.py         # §3 checks (15 s)
./hp_check 0 50000000000 ../../notes/hard-primes-data/gtab.txt &   # §5 (6 s each)
./hp_check 50000000000 100000000000 ../../notes/hard-primes-data/gtab.txt; wait
HARD_CORES=/tmp/hard-cores.json python3 hp_level2.py 11,13,17,19,23,29,31 5   # §6 (5 min)
gcc -O3 -march=native -o /tmp/lw least_witness.c -lm      # Brief 15's program (research-notes)
/tmp/lw 2 500000000 > a.tsv & /tmp/lw 500000000 1000000000 > b.tsv; wait; (cat a.tsv; tail -n +2 b.tsv) > w9.tsv
HARD_CORES=/tmp/hard-cores.json python3 hp_data.py w9.tsv /tmp/extremes.tsv    # §5–6 data (1 min)
```

Files: `hp_cover.py`, `hp_cover2.py` (witness coverings of U(ℓ, s) and the two-level sets),
`hp_xi_ab.py` ((★) enumeration), `hp_sets.py` (G, W, S), `hp_point.c` (least witness of a
profinite point), `hp_classify.py`, `hp_selfcheck.py`, `hp_level2.py`, `hp_check.c`, `hp_data.py`.
Data: `notes/hard-primes-data/` (classes.json, level2.json, level2-summary.txt, check-1e11.txt,
data-summary.txt, tau-moduli.txt; gtab.txt is regenerated by hp_classify.py and not committed).
