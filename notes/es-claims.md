# Claimed proofs of Erdős–Straus since 2015: where each one stops (Brief 136)

Branch `delegate/es-claims` (from `research-notes`), 14 Dec 2026. Internal triage, not a rebuttal; nothing here is
published and no author was contacted. **The conjecture is open. Nothing in this note proves it.**

Labels (RULES.md): **lit** = what the paper states; **paper** = argued here, not formalised; **computed** = exact
arithmetic over the stated set; **computed-bounded** = exact, up to a stated bound; **Lean** = theorem on main.
Hard p = prime in Mordell's six classes mod 840. "Squares" = s², s odd, gcd(s, 210) = 1, 11 ≤ s ≤ 2999 (685 numbers,
all in Mordell's classes). Scripts and outputs: `es-claims-data/` (README there).

## 0. Summary

Eight arXiv papers, most recent first (the scout list of Brief 131 plus three older ones found by search; nothing on
viXra-type sites was linked from arXiv or a journal for these). Only **two claim the full conjecture** (Bradford 2026;
Arab 2021 v1, withdrawn in v2). One claims every prime ≡ 1 (mod 4) (Dyachenko 2025). The rest claim partial results that
are correct or harmless.

| paper | claim | first wrong or unjustified step | new usable idea? |
|---|---|---|---|
| Bradford 2602.11774 | full proof | "the last thing we must show is that this is a covering system" — never shown; that statement is the core | no: a sub-family of the e-form (CORE §1) |
| Mballa 2602.20036 | explicit solutions on a density-one set | none found; applies to no prime ≡ 1 (mod 4) | no |
| Dyachenko 2511.07465 | every prime P ≡ 1 (mod 4) (Thm "10.21" = 9.21) | Thm 9.21 (II)/(III): a lattice point in the box b, c ≤ (log P)^{A₀} is taken for a solution; solutions have c > √P/2 | no: ED2 = Type II |
| Mballa 2502.20935 (v2) | "partial resolution" | none: Thm 2 (perfect square) is equivalent to ES, as the author says | no |
| López 2404.01508 | conjecture (Type A/B), no proof claimed | none found | no; its Thm 5 (squares have no Type B solution) agrees with the square test |
| Arab 2108.02024 v1 (v2 retitled) | full proof (v1) | v1 never derives "every n" from its families; v2 withdraws the claim | no: its triangle families are (H_e) with d = N_II |
| Gionfriddo–Guardo 2005.03273 | ES for n ≡ 13 (mod 24) | none: correct, but n ≡ 13 (24) ⊂ n ≡ 5 (8), Mordell's case | no |
| Negash 1812.05684 (math.HO) | explicit solutions except some n ≡ 1 (mod 8) | Lemma 1 eq. (2) is false (3 is on the right, not the left) | no: eq. (5) is Brief 124's chart 4p + 1 |

**Verdict.** Every claimed proof either stops at the step that is the open core, or replaces a nonlinear condition by a
linear-congruence count. Every family that reaches hard primes is a special case of the Type I/II witness form, so the
square test applies: each such family fires on **0 of the 685 squares** (computed, below) while firing on hard primes.
No paper contains a parametrisation, identity or reduction that is not already in CORE §1, §5–10. Out of scope and not
read: Ghermoul 2508.07367 (5/n, Sierpiński); Ventas 2605.04551 (heuristic, no proof claimed); Farnsworth (Math.
Intelligencer 2018) and Ghanouchi (IJSR 2015), not on arXiv.

---

## 1. Bradford, *A solution to the Straus Erdős conjecture*, arXiv 2602.11774 v1 (12 Feb 2026, math.NT)

**Claim [lit].** A full proof, "elementary".
**Route.** Lemma 1 (Type I): for m = 4k + 3, 1 ≤ ℓ ≤ 2m, gcd(ℓ, m) = 1,
4/p = (4m − ℓ)/(mp + 1) + ℓ/(mp + 1) + 4/(p(mp + 1)), unit fractions when 4, ℓ, 4m − ℓ all divide mp + 1. Lemma 2 (Type
II): 4/p = 4/(p + m) + (4m − ℓ)/(p(p + m)) + ℓ/(p(p + m)), unit fractions when 4, ℓ, 4m − ℓ divide p + m (for p > 4m).
Each (k, ℓ) gives a residue class of p; the union over (k, ℓ) "will create our covering system".

**First unjustified step.** The final sentence: "The last thing that we must show is that this is a covering system."
It is never shown (the paper ends with "5, 13, 17, 29 are the first four primes that are 1 modulo 4"). The lemmas
themselves are correct identities [paper, checked]. The missing step is the whole problem:
* **No finite set of the classes covers** [paper + Lean]: each (k, ℓ) is a polynomial identity on a class −m⁻¹ or −m
  modulo M_{k,ℓ} = (16ℓm − 4ℓ²)/gcd(ℓ, 4)²; a prime p ≡ 1 modulo the lcm of finitely many M_{k,ℓ} exists (Dirichlet) and
  lies in none of them, and in general no identity covers a square class (`no_poly_of_square`, Optimality/Squares.lean,
  Mordell–Schinzel).
* **All (k, ℓ) together** = "for some e = m ≡ 3 (mod 4), the shifted number p + e (or e·p + 1) has two divisors summing to
  exactly 4e" — a special case of the e-form witness (CORE §1: a·d | N with a + d ≡ 0 mod e). Covering all primes is a
  strengthened (H_e), open.
* **Square test [computed-bounded, `bradford.c`].** In the prime-shaped form (divisibility of p + m, not p(p + m)): 0 of 685
  squares are hit for m ≤ 3,000, while all 2,370 hard p < 10⁶ (least m ≤ 227) and all 200 hardest primes < 10¹⁰ (median
  least m = 63, max 535) are hit. (With p(p + m) literally, 682 squares are hit through a factor of s — the composite
  reduction 4/s → 4/s², not a counterexample.) So the family is a genuine witness family and the argument "never uses
  primality": it cannot close without input of the CORE §7 kind.

**Salvageable idea.** None. The families are older than the paper (Type I/II, Elsholtz–Tao §2); the a + d = 4e restriction
only loses witnesses (least m 535 vs e₁ ≤ 143 for the general e-form on the same 200 primes, CORE §3).

## 2. Mballa, *A unified parametric approach … natural density one*, arXiv 2602.20036 v2 (22 Mar 2026, math.NT)

**Claim [lit].** Explicit solutions for n ≢ 1 (mod 4) (symmetric, y = z), and for n ≡ 1 (mod 4) whenever n has a divisor
b ≡ 3 (mod 4) (Prop. 4: x = (n + b)/4, t = n(n + b)/(2b²), y = z = tb); the exceptions have density 0. No full proof
claimed.
**Error.** None found [paper, checked: with n = bm, t = m(m + 1)/2 ∈ ℕ]. The density statement is Landau's (integers
with no prime factor ≡ 3 mod 4 have density 0).
**Relevance.** None: a prime ≡ 1 (mod 4) has no divisor b ≡ 3 (mod 4), so Prop. 4 covers **no** prime in Mordell's
classes; for composite n it is the reduction to a factor.

## 3. Dyachenko, *Constructive proofs of the Erdős–Straus conjecture for prime numbers of the form P ≡ 1 (mod 4)*, arXiv 2511.07465 v1 (7 Nov 2025, math.NT)

**Claim [lit].** "Theorem 10.21" (stated as Theorem 9.21 in the text): every prime P ≡ 1 (mod 4) has
4/P = 1/A + 1/(bP) + 1/(cP) with (δ, b, c) from method ED2, found in a box 1 ≤ δ, b, c ≤ (log P)^{A₀}. The conclusion
hedges (the infinite case "is certainly not proven constructively in the present work"), but the theorem is stated
unconditionally.
**Route.** ED2: (4b − 1)(4c − 1) = 4Pδ + 1, δ | bc, A = bc/δ (Thm 9.19) — this is the Type II parametrisation. Then
Thms 9.1–9.2 count lattice points of a linear-congruence class in a box, and Prop. 9.25 puts a point of the lattice
L = {(u, v) : ub′ + vc′ ≡ 0 (mod g)} in the box; Thm 9.21 (III) calls this an "unconditional guarantee".

**First wrong step.** Theorem 9.21 (II)–(III) (and already Thm 9.2.1, "admissible parameters occupy a positive
proportion"). The linear congruences are necessary conditions only; the nonlinear identity (4b − 1)(4c − 1) = 4Pδ + 1 is
never established for the point found (the paper's own Remark 9.4 says the lattice theorems "do not by themselves
guarantee" a solution; §9.10 then supplies v with u² − v² = 4A/α without showing it exists, which is the factorisation
condition again). Concrete check:
* **The box contains no solution for large P** [paper, one line]: (4b − 1)(4c − 1) ≥ 4P + 1 and b ≤ c give c > √P/2,
  while c ≤ (log P)^{A₀}. For A₀ = 2 this fails once P > 6·10⁴; it fails for 199 of the 200 hardest primes of `top200.txt`
  (21,841 to 9.96·10⁹; all but 21,841), e.g. √P/2 ≈ 5·10⁴ against (log P)² ≈ 530 at P ≈ 10¹⁰.
* **Square test [computed-bounded, `ed2.c`].** ED2 triples with δ ≤ 1,000: 0 of 68 squares ≤ 9·10⁴; ≥ 1 for each of the
  243 hard primes ≤ 9·10⁴ (least c always > √P/2). Squares have no Type II solutions (Elsholtz–Tao 1.6; Lean
  `typeII_square`), so an argument that never uses primality (Prop. 9.25 does not) proves something false.

**Salvageable idea.** None: ED2 is Type II (CORE §1), ED1 is its divisor-of-c² form, and the lattice counting is local.

## 4. Mballa, *Partial resolution of the Erdős–Straus, Sierpiński and generalized Erdős–Straus conjectures using new analytical formulas*, arXiv 2502.20935 v2 (16 Feb 2026, math.NT)

**Claim [lit].** "Partial resolution": Thm 1 — if 4x₀ − n ∓ 1 both divide 2nx₀ then y = 2nx₀/(4x₀ − n − 1),
z = 2nx₀/(4x₀ − n + 1) solve it; Thm 2 — if t²(4x − n)² − 2ntx = q² then y, z = t(4x − n) ∓ q solve it. Conjecture 1
(integer t) is stated, correctly, to be equivalent to ES.
**Error.** None in the theorems [paper, checked]. The "partial resolution" is a reformulation: Thm 2 is the discriminant
of the quadratic for (y, z) given x, i.e. ES itself. (Conjecture 2, rational t, is trivially true: the conic has the point
t = q = 0, so it carries no information.)
**Concrete [computed-bounded, `small_checks.py`, x₀ ≤ 50n].** Thm 1 covers 31 of the first 300 hard primes (not 1009,
1129, 1201, …) and 80 of the first 150 squares (x₀ = ((s + 1)/2)², i.e. lifted from 4/s): it is not a witness family and
says nothing about the core.

## 5. López, *A complete congruence system for the Erdős–Straus conjecture*, arXiv 2404.01508 v3 (15 Apr 2024, math.NT)

**Claim [lit].** No proof claimed. Defines Type A and B solutions (subsets of Type II, after the author's earlier criterion:
a solution 1/(du) + 1/(dv) + 1/(duv) for p = 4k + 1 iff some divisor w of k + 1 + t is ≡ −1 mod 3 + 4t — the e-form with
e = 3 + 4t, CORE §1) and **conjectures** every prime has one, "in which case the congruence system covers all primes".
**Error.** None found in the parts read. Thm 5 (a perfect square never has a Type B solution) is the square test in this
language, consistent with `square_wall`. The conjecture is (H_e) in another form.

## 6. Arab, *The simplest proof of Erdős–Straus conjecture*, arXiv 2108.02024 v1 (4 Aug 2021); v2 (18 Jun 2022) retitled *Well-defined Erdős–Straus equations and l.c.m.*

**Claim [lit].** v1 abstract: "we explicitly prove the equation". v2 abstract instead argues the conjecture "cannot be
completely proven by the methods expressed in various articles": **the claim is withdrawn**.
**Route (v1).** "Well-defined equations": polynomial identities in two or three parameters (Thm 4.1, Cor. 5.13), whose
covered values are arranged in "numerical triangles".
**First unjustified step.** v1 never derives "every n" from its families; its own last section says a finite set of
equations cannot cover {120t − 71} because of 49 (a square) and that "for k = 4 it is not possible to prove the equation
with a definite number of equations". Consistent with `no_poly_of_square`.
**Salvageable idea.** None. Example [paper, checked]: Cor. 5.13 with k = 4 is n = 4(4r − 1)t − (4r + 3),
4/n = 1/x + 1/(nt) + 1/(nxt) with x = (n + e)/4, e = 4r − 1, t = (x + 1)/e — Type II at e with the trivial divisor
d = N_II(e), i.e. the condition N_II(e) ≡ −1 (mod e). A strict special case of (H_e).

## 7. Gionfriddo, Guardo, *A short proof of the conjecture of Erdős–Straus for every n ≡ 13 mod 24*, arXiv 2005.03273 v3 (24 Aug 2021, math.NT)

**Claim [lit].** ES for n ≡ 13 (mod 24): x = 2(k + 1)n, y = 2(3k + 2), z = 2(k + 1)(3k + 2)n, n = 24k + 13.
**Error.** None [paper, checked]. But n ≡ 13 (mod 24) implies n ≡ 5 (mod 8), already covered by Mordell's identity, so
the result is not new and touches no hard prime (all hard p are ≡ 1 mod 24).

## 8. Negash, *Solutions to Diophantine equation of Erdős–Straus conjecture*, arXiv 1812.05684 v2 (31 Dec 2018, math.HO)

**Claim [lit].** Explicit solutions "for all n ≥ 2 excepting some n such that n ≡ 1 (mod 8)". Not a full claim.
**First wrong step.** Lemma 1, eq. (2): {6n + 1} ∖ {8n + 1} = {4n − 1} ∪ {(4n − 1)²} ∪ {8n − 3} ∪ {(8n − 3)²} is false
[computed]: 3, 5, 9, 11, 15, … are on the right and not on the left (e.g. 3 ≠ 6n + 1; (4n − 1)² ≡ 1 mod 8). The identities
(5)–(13) are correct [paper, checked].
**Relevance.** Eq. (5), n = 4c₁c₂ − c₁ − c₂ ⟺ (4c₁ − 1)(4c₂ − 1) = 4n + 1, is Brief 124's chart 4p + 1: it fires iff 4n + 1
has a prime factor ≡ 3 (mod 4). Computed: 960 of 2,370 hard p < 10⁶; **0 of 685 squares** (4s² + 1 = (2s)² + 1 has only
prime factors ≡ 1 mod 4 — the square test in one line [paper]).

---

## 9. Usable ideas against the two filters

None of the eight papers contains a parametrisation, identity or reduction outside CORE §1 and §5–10:
* Every family that reaches hard primes (Bradford L1/L2, Dyachenko ED2, López A/B, Arab's triangles, Negash (5)) is a
  special case of the Type I/II witness, so it is zero on squares (computed above; Lean `square_wall`) and needs a prime
  factor q of the shifted number with (q/p) = −1 (Proposition 1). None says where such a q comes from.
* The two "proofs" fail at the same place: Bradford asserts the covering, Dyachenko replaces the nonlinear condition by a
  lattice-point count. Both are "local main term, no primality" arguments of the kind the square test excludes.
* The two reformulations (Mballa's discriminant, López's congruence system) are equivalent to ES or to (H_e).
