# Every witness is at least n₂(p): growth along hard primes (Brief 86)

Labels as in RULES.md: **Lean**, **paper**, **computed**, **heuristic**. Lean code: branch
`delegate/witness-lower-gr` (from main), file `optimality/Optimality/WitnessLowerGR.lean`, six new
lines in `optimality/Audit.lean` (standard axioms only).

## 0. Summary

| statement | status |
|---|---|
| Mordell's six classes mod 840 = the primes p ≡ 1 (mod 4) with n₂(p) ≥ 11 (`exc_iff_leastNonRes`) | **Lean** |
| `HypN2 f` (n₂(p) ≥ f(p) for infinitely many p ≡ 1 mod 4) and f ≥ 11 eventually ⇒ infinitely many hard p with every witness having a non-residue prime q ∣ ab, f(p) ≤ q ≤ ab ≤ M (`hard_witness_lower_of_hypN2`) | **Lean** |
| Theorem A: for every c < 1/5, `HypN2Log c` holds, so infinitely many hard p have **every** witness with ab ≥ c·log p | **paper** (Linnik–Xylouris) + **Lean** |
| Theorem B: under GRH for quadratic characters, for every c < 1/(2 log 2) ≈ 0.72, `HypN2Mont c` holds: every witness has ab ≥ c·log p·log log p for infinitely many hard p | **paper** (Montgomery's argument, adapted below) + **Lean** |
| Theorem C: ab ≫ log p·log log log p unconditionally | **conditional** on Graham–Ringrose holding for p ≡ 1 (mod 4); expected, **not checked** against their text |
| **Brief 88:** Theorem B holds unconditionally (c < 1/(2 log 2)), since GRH for Dirichlet L-functions is now a Lean theorem (Alpöge, Nov 2026); this supersedes Theorems A and C. See §7 | **paper** + **third-party Lean** (not rebuilt here) |
| Ceiling of the method: under GRH, n₂(p) ≤ 2 log² p (Bach), so the n₂ route can never give more than O(log² p); the data have witness records ≈ 0.5–0.75·log³ p | paper (literature) + computed |

## 1. The bridge: hard classes are exactly n₂ ≥ 11 (Lean)

For a prime p ≡ 1 (mod 4): (2/p) = 1 ⇔ p ≡ 1 (mod 8); for odd ℓ, (ℓ/p) = (p/ℓ). The squares mod 3, 5, 7
are {1}, {1, 4}, {1, 2, 4}, and 1·2·3 = 6 classes mod 105 combined with p ≡ 1 (mod 8) are exactly
EXC = {1, 121, 169, 289, 361, 529} mod 840. Since n₂(p) is prime, n₂(p) ≥ 11 ⇔ 2, 3, 5, 7 are residues. Hence

> `exc_iff_leastNonRes`: for a prime p ≡ 1 (mod 4), p mod 840 ∈ EXC ⇔ n₂(p) ≥ 11.

So **any** infinitude theorem "n₂(p) ≥ f(p) with f(p) ≥ 11" among primes p ≡ 1 (mod 4) is automatically a theorem
about hard primes; nothing about mod 840 needs to be added. The only question for the literature is the
condition **p ≡ 1 (mod 4)** (equivalently p ≡ 1 mod 8): the classical constructions make (ℓ/p) = 1 for ℓ ≤ y and
are free to land on p ≡ 7 (mod 8), which (−1 being a non-residue) is not a hard class.

Then `leastNonRes_le_witness` (Brief 19) gives `hard_witness_lower_of_hypN2` and the modulus form
`hard_modulus_lower_of_hypN2` (f(p) ≤ ab and f(p) ≤ M). Specialisations, each for c > 0, with `f ≥ 11
eventually` discharged in Lean through `Tendsto … atTop atTop`:

* `HypN2Log c`: f = c·log p → `hard_witness_lower_log`;
* `HypN2GR c`: f = c·log p·log log log p → `hard_witness_lower_GR`;
* `HypN2Mont c`: f = c·log p·log log p → `hard_witness_lower_Mont`.

`HypN2 f := ∀ X, ∃ p, X < p ∧ p.Prime ∧ p % 4 = 1 ∧ f p ≤ n2 p` (n2 = leastNonRes on primes). An explicit Prop.

## 2. Literature (exact references)

* **Fridlender**, On the least n-th power non-residue, Doklady Akad. Nauk SSSR (N.S.) 66 (1949), 351–352; **Salié**,
  Über den kleinsten positiven quadratischen Nichtrest nach einer Primzahl, Math. Nachr. 3 (1949), 7–8.
  Independently: n₂(p) ≫ log p for infinitely many p. Method: quadratic reciprocity + a least-prime-in-progression
  bound (Linnik). Chowla is also credited by some sources.
* **S. W. Graham and C. J. Ringrose**, Lower bounds for least quadratic non-residues, in: *Analytic Number Theory*
  (Allerton Park, IL, 1989), Progr. Math. 85, Birkhäuser, Boston, 1990, pp. 269–309.
  n₂(p) ≫ log p·log log log p for infinitely many p; no explicit constant in the secondary sources. Method (as
  described by Chang, *Short character sums for composite moduli*, J. Anal. Math. 123 (2014); Granville–Soundararajan,
  GAFA 13 (2003), Lemma 4.2 = GR Theorem 5; Alon's survey): short character sums to **smooth** moduli (a q-analogue
  of van der Corput), which give a wider zero-free region for L(s, χ) with χ mod q having only small prime factors,
  except for a possible exceptional (Siegel) zero. **We could not access the text**; everything said below about
  the inside of their proof is our reading, not a check.
* **H. L. Montgomery**, *Topics in Multiplicative Number Theory*, LNM 227, Springer, 1971, **Theorem 13.5**
  (one recent paper cites it as 13.15): under GRH, n₂(p) ≫ log p·log log p for infinitely many p. Matches the
  heuristic (n₂ ≈ (1/log 2)·log p·log log p at the top; McGown–Treviño survey, 2019).
* Upper bounds, for the ceiling in §5: **Ankeny** (Ann. of Math. 55 (1952), 65–72), GRH ⇒ n₂(p) ≪ log² p;
  **Bach**, Explicit bounds for primality testing and related problems, Math. Comp. 55 (1990), 355–380:
  GRH ⇒ n₂(p) ≤ 2 log² p.
* Linnik's constant: **T. Xylouris**, Über die Nullstellen der Dirichletschen L-Funktionen und die kleinste
  Primzahl in einer arithmetischen Progression, Dissertation, Bonn 2011 (Bonner Math. Schriften 404): the least
  prime ≡ a (mod q) is ≪ q⁵.

## 3. The three proofs in a fixed progression

All three constructions are about the set S_y = {p : (ℓ/p) = 1 for every prime ℓ ≤ y}. By §1 we need
S_y⁺ = S_y ∩ {p ≡ 1 mod 4}. For p ∤ q := 8·∏_{3≤ℓ≤y} ℓ,

  1_{S_y⁺}(p) = ((1 + χ₋₄(p))/2)·((1 + χ₈(p))/2)·∏_{3≤ℓ≤y} (1 + (p/ℓ))/2 = |G|⁻¹ Σ_{χ∈G} χ(p),

where G is the group of real characters mod q generated by χ₋₄, χ₈ and the Legendre characters (·/ℓ),
|G| = 2^{π(y)+1}. (For p ≡ 1 mod 4, (p/ℓ) = (ℓ/p), which is why the generators can be taken mod ℓ.) Without the
χ₋₄ factor this is the classical indicator of S_y (with |G| halved). So the hard-class version is the classical
character sum over a group **twice as large**, all of whose characters have smooth modulus q.

**(A) Fridlender–Salié, in the hard classes (paper, complete).** Every prime p ≡ 1 (mod q) lies in S_y⁺
(p ≡ 1 mod 8 and p ≡ 1 mod ℓ), so n₂(p) > y and p ≡ 1 (mod 840). By Xylouris the least such p satisfies
log p ≤ 5 log q + O(1) = (5 + o(1))·y (log q = θ(y) + log 4 ~ y by the PNT). Hence n₂(p) > y ≥ (1/5 − o(1))·log p.
Since p > n₂(p) > y, letting y → ∞ gives infinitely many such p. So **`HypN2Log c` holds for every
c < 1/5**, and with `hard_witness_lower_log`:

> **Theorem A.** For every c < 1/5 there are infinitely many primes p ≡ 1 (mod 840) every witness (k, a, b, c′) of
> which, at any modulus M, has ab ≥ c·log p and M ≥ c·log p. [paper (Linnik–Xylouris) + Lean]

This is the first growth statement of this kind: Brief 19's `no_uniform_witness_bound` gives only "≥ N for each
fixed N". The constant is not optimised (smooth-moduli Linnik bounds would improve 5).

**(B) Montgomery under GRH, in the hard classes (paper, complete modulo standard GRH estimates).** Let x be large,
and consider Σ_{x<p≤2x} 1_{S_y⁺}(p) log p = |G|⁻¹ Σ_{χ∈G} (ψ(2x, χ) − ψ(x, χ)) + O(√x + log q). The principal
character gives x + O(√x log² x). Each non-principal χ ∈ G is induced by a primitive real χ* of conductor ≤ q, and
GRH for L(s, χ*) gives ψ(t, χ) ≪ √t·log²(qt) + log q·log t (Davenport, *Multiplicative Number Theory*, ch. 20).
So the sum is ≥ x/|G| − O(√x·log²(qx)), which is positive once

  (π(y) + 1)·log 2 + 2 log log(qx) < ½ log x − C.

Take y = κ·log x·log log x: then log q ~ y, π(y) ~ κ log x, and the condition holds for large x when
κ log 2 < ½. Some p ∈ (x, 2x] lies in S_y⁺, so n₂(p) > y ≥ (κ − o(1))·log p·log log p and p ≡ 1 (mod 840).

> **Theorem B.** Assume GRH for real Dirichlet characters. For every c < 1/(2 log 2) ≈ 0.721, `HypN2Mont c`
> holds, so infinitely many hard primes p have every witness with ab ≥ c·log p·log log p. [paper + Lean]

Only quadratic characters enter, and the added character χ₋₄ costs a factor 2 in |G|, i.e. nothing in κ.

**(C) Graham–Ringrose.** The same reduction applies: their theorem is the statement that S_y has a prime p with
log p ≪ y / log log log y, proved from bounds for ψ(x, χ), χ ∈ G, using their smooth-moduli zero-free region; S_y⁺ needs the
same bounds for the group ⟨G, χ₋₄⟩, whose characters have modulus at most 2q, still smooth. In our reading the
only place where the extra character could matter is a possible **exceptional zero** β₁ of some χ₁ ∈ G: it enters
with sign +, so −x^{β₁}/β₁ eats the main term, and any unconditional proof must remove it (e.g. by dropping the
condition at an odd prime ℓ₁ ∣ cond(χ₁), or by Deuring–Heilbronn). Adding χ₋₄ does not create a new problem of this
kind: every real character of conductor 4 or 8 has L(1, χ) bounded below absolutely, so an exceptional χ₁ always
has an odd prime in its conductor and whatever device GR use for G applies to ⟨G, χ₋₄⟩. **Status: expected, not
checked against the text.** Until it is, Theorem C (ab ≫ log p·log log log p unconditionally for infinitely many
hard p) is conditional, and the unconditional result is Theorem A's c·log p.

## 4. Lean form (as asked)

`HypN2 f → (∃ N, ∀ p ≥ N, 11 ≤ f p) → Set.Infinite {p | p.Prime ∧ p % 840 ∈ EXC ∧ ∀ M w, 0 < M → witOK (p % M) M w →
∃ q prime, q ∣ ab, q a non-square mod p, f p ≤ q ≤ ab ≤ M}`. "Infinite" in Lean is the requested
"∀ X, some such p > X" (via `Set.infinite_of_forall_exists_gt`). The three specialisations need only c > 0.

## 5. Comparison with the data

Per decade (`per-prime.md` §2.2, `per-prime-1e12.md`; L = log of the top of the range) [computed]:

| range | max n₂ | max n₂ / (L log L) | max least ab | 0.6·L³ |
|---|---|---|---|---|
| [10⁷, 10⁸) | 67 | 1.25 | 2,388 | 3,750 |
| [10⁹, 10¹⁰) | 97 | 1.34 | 5,777 | 7,325 |
| [10¹⁰, 10¹¹) | 107 | 1.31 | 11,730 | 9,749 |
| [10¹¹, 8·10¹¹) | 131 | 1.44 | 11,035 | 12,353 |

* max n₂ tracks (1/log 2)·L·log L ≈ 1.44·L log L (the Montgomery heuristic) well; Theorem B's constant 0.72 is half of
  it, the usual loss from the √x error term.
* ab ≥ n₂ always (0 exceptions), with equality for about a third of the primes (per-prime.md §4).
* But the witness records are **not** at the largest n₂ (p = 898,716,289 has n₂ = 83 and a small witness), and the
  records grow like 0.5–0.75·log³ p. Between what is proved (log p unconditionally, log p log log p under GRH) and
  what is seen (log³ p) there is a factor ≈ log² p.
* **Ceiling of this route (paper):** under GRH n₂(p) ≤ 2 log² p (Bach), and heuristically n₂ ≍ log p log log p at
  most, so the bound "every witness ≥ n₂(p)" can never explain witnesses of size log³ p. Any stronger lower bound
  must use more than one non-residue: e.g. the residue of p mod n₂ (per-prime.md §4, S_ℓ) or that ab needs a
  non-residue prime factor **and** a matching divisor ≡ −1 (mod e) (CORE.md §2).

## 6. What is left (as of Brief 86; see §7 for Brief 88)

1. Read Graham–Ringrose §§ on the exceptional zero and confirm (C) (a library task).
2. Improve the constant 1/5 in Theorem A via a smooth-moduli Linnik bound (Chang 2014 and successors), if wanted.
3. Prove `HypN2Log c` in Lean? Needs Linnik's theorem; out of reach in Mathlib today.

## 7. Brief 88 update: GRH is now a theorem, so Graham–Ringrose is no longer needed

**What changed.** On 20 November 2026 L. Alpöge released a Lean 4 archive (about 17 million lines) proving RH and
GRH for Dirichlet L-functions; on 21 November the Lean FRO and the Mathlib Initiative certified the statement and the
proof (Buzzard's four criteria). The GRH statement is in `src/Statements.lean` of the archive,

    def PrimitiveDirichletLZerosOnLine : Prop := ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

proved as `LFunction_eq_zero_re_of_isPrimitive` in `src/Main.lean` (community repo
`leanprover-community/riemann-hypothesis`). Status: machine-checked and certified, **not refereed**, no human-readable
proof yet. It covers Dirichlet L-functions only (not Dedekind zeta functions or other families). Sources: the
community statement (Lean community blog, 21 Nov 2026), arXiv 2609.16048 §6.2 and 2611.38553 §8 (secondary accounts).

**Consequence 1: Theorem B is unconditional (paper, given the above).** §3(B) uses GRH only for the primitive real
characters inducing the characters of ⟨G, χ₋₄⟩, exactly the statement above. So

> **Theorem B′.** For every c < 1/(2 log 2) ≈ 0.721 there are infinitely many primes p ≡ 1 (mod 840) with
> n₂(p) ≥ c·log p·log log p; hence (`hard_witness_lower_Mont`) every witness of such p has ab ≥ c·log p·log log p.
> [paper (Montgomery's argument, §3B) + Alpöge's GRH + Lean bridge]

**Consequence 2: there is already a Lean proof of `HypN2Mont (1/8)`, third party (not rebuilt here).** The
repository `github.com/amrehan/paley-nonresidue` (Apache-2.0) formalises Montgomery's theorem on top of Alpöge's
archive (pinned commit f28a764 of leanprover-community/riemann-hypothesis) and states, with standard axioms only
and no sorry (its README and `#print axioms` lines; I read the source, I did not build it: it needs about 110 GB of
disk and 12 GB of RAM, more than this machine has):

    theorem Paley.many_squares_unconditional (X : ℝ) :
        ∃ p : ℕ, p.Prime ∧ X < p ∧ p % 8 = 1 ∧
          ∀ n : ℕ, 0 < n → (n : ℝ) ≤ Real.log p * Real.log (Real.log p) / 8 → IsSquare (n : ZMod p)

Its primes are ≡ 1 (mod 8), so they are ≡ 1 (mod 4), and n₂(p) > (log p·log log p)/8: this is literally
`HypN2Mont (1/8)` (our `HypN2` asks for p % 4 = 1 and f p ≤ n2 p). Its constant 1/8 is below 1/(4 log 2) because it
takes p ∈ (√u, u] rather than (x, 2x] (loses a factor 2 in log p) and does not optimise; §3(B) gives 1/(2 log 2).
A bridge in our repo would be a three-line lemma (proposed Lean follow-up, not done here):

    def ManySquares (c : ℝ) : Prop := ∀ X : ℝ, ∃ p : ℕ, p.Prime ∧ X < p ∧ p % 8 = 1 ∧
      ∀ n : ℕ, 0 < n → (n : ℝ) ≤ c * Real.log p * Real.log (Real.log p) → IsSquare (n : ZMod p)
    theorem hypN2Mont_of_manySquares {c : ℝ} : ManySquares c → HypN2Mont c

Importing the archive into `optimality/` is not realistic (size, toolchain pinning), so in our repo the input would
stay an explicit Prop, but one that is now the verbatim statement of a certified theorem.

**Consequence 3: open-list item 8 is moot.** (1) Graham–Ringrose's log p·log log log p is weaker than Theorem B′, and
under GRH there is no exceptional zero, so the question of how their proof handles a Siegel zero with the extra
condition p ≡ 1 (mod 4) no longer matters for us. I did **not** find an accessible copy of their text (Progr. Math.
85, 269–309; searches found only citations: McGown–Treviño's survey, Moree's Artin survey, Lau–Wu, Chang 2014), so
§3(C) remains unchecked, and is now unnecessary. (2) The constant in Theorem A: Theorem A is superseded by B′ (log p
log log p beats c·log p for every c). For the record, its direct argument with the GRH bound for the least prime in
a progression, P(a, q) ≤ (φ(q) log q)² for q > 3 (Lamzouri–Li–Soundararajan, Math. Comp. 84 (2015), Corollary 1.2),
gives log p ≤ (2 + o(1))·y and so c < 1/2 in place of 1/5. Without GRH I found no Linnik exponent below Xylouris's 5
for primorial-type square-free moduli: the smooth-modulus improvements (Chang, J. Anal. Math. 123 (2014): L ≤ 12/5;
Banks–Shparlinski, J. Anal. Math. 139 (2019): L < 2.1115) are for powers of a fixed prime. So 1/5 is the best
constant that avoids GRH, and it no longer matters.

**Consequence 4: the ceiling is unconditional too.** LLS Corollary 1.1 (GRH): n₂(p) < log² p for every prime p ≥ 5.
So, given Alpöge, the n₂ route provably stops at log² p, while the witness records are ≈ 0.5–0.75·log³ p (§5).
Between proved lower bound and the ceiling there remains only the factor log p / log log p, and the heuristic
(n₂ ≈ 1.44·log p log log p at the top) says Theorem B′ is already the right order for this route.

**For the coordinating chat (not done here):** other GRH-conditional statements in the notes (`cond-clean.md`,
`cond-families.md`, `conditional.md`, `e1-unbounded.md`, `he-records.md`, `nonsq.md`, `per-prime.md`) should be
relabelled where they use GRH for Dirichlet L-functions only. GRH gives level of distribution ½, so Brief 83's
level-near-1 condition is unaffected; it does not give EH or Schinzel's H.
