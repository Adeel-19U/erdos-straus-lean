# Three quick kills (Brief 115)

Branch `delegate/es-kills` (from `research-notes`). Exploratory; nothing here proves the conjecture or any new case.
Labels: **[paper]** argument written here, not in Lean; **[computed]** exhaustive on the stated sample;
**[heuristic]** not a proof. Notation as CORE §1, §7: hard p ≡ 1 (mod 24), e ≡ 3 (mod 4), N = (p + e)/4 (Type II),
condition C(e): divisors a·d | N with a + d ≡ 0 (mod e).

## Verdict

| route | verdict | strength of the kill |
|---|---|---|
| (1) model-theoretic transfer (Ax–Kochen, ultraproducts, 𝔽_q[t]) | dead | **proof** that the standard transfers say nothing about ES; a meta-reason (not a proof) that no transfer from local theories can |
| (2) Lovász local lemma / Shearer / Janson | dead | **proof** that there is no randomness to exploit for fixed p (all events are 0/1); random models reproduce only the heuristic of Brief 66 |
| (3) per-prime group facts (primitive roots, Fermat, Lucas, Burgess, Bourgain–Konyagin) | dead beyond CORE §5/§7 | **reason**, with one exact statement: they reach N only through the quadratic character, which kills obstruction R at some e ≤ 4·n₂(p) and nothing more; the residual is the subset effect, not the least non-residue |

## 1. Model-theoretic transfer

**Ax–Kochen / ℚ_p [paper, proof].** The Ax–Kochen–Ershov theorem transfers a first-order sentence φ in the language
of valued fields between ℚ_p and 𝔽_p((t)) for all but finitely many p. Here p is the residue characteristic of the
field, not a parameter inside a global equation. The ℚ_p-shadow of ES is "4/π = 1/x + 1/y + 1/z with x, y, z in the
valuation ring (or ≠ 0)". It is true in every ℚ_p, p odd: x = y = z = 3π/4. Positivity has no meaning in ℚ_p. So the
transferred sentence is trivially true and implies nothing about ℤ. More generally, every local statement (each ℤ_ℓ and
ℝ, positivity at ∞ included) already holds for every n: Bright–Loughran (Bull. LMS 52 (2020) 746–761, Thm 1.1) show
there is **no Brauer–Manin obstruction** to natural-number solutions for any n ≥ 2, so the adelic and Brauer–Manin
sets are nonempty. The whole content of ES is the gap between those sets and ℤ-points. Local information is complete
and says yes; no transfer of local information can do more.

**Ultraproducts of 𝔽_q[t] (Brief 111) [paper, proof].** No ultraproduct ∏_U 𝔽_q[t] is elementarily equivalent to ℤ: the
sentence "there are exactly two units" holds in ℤ and fails in 𝔽_q[t] for every q ≠ 3, hence (Łoś) in every
nonprincipal ultraproduct. Even ignoring this, the source statement is not available: Brief 111 found the faithful analogue open
over 𝔽_q[t], with exceptions per q that **grow** with q and a failure fraction at fixed degree that rises with q.
A Łoś-type "for almost all q" statement in a fixed degree is therefore false in the data, not merely unproved.

**Nonstandard ℤ [paper].** By Łoś, "ES(p) for all standard p" ⟺ "ES(p) for every prime p of every ultrapower *ℤ" (ES(p)
is Σ₁). That is a reformulation, not a transfer: no theory of *ℤ is decidable or better understood than ℤ.

**Why no transfer can work [paper, meta-reason, not a proof].** Ax–Kochen works because the theories of henselian
valued fields with nice residue fields are decidable and model-complete. Existential sentences over ℤ are undecidable
(Matiyasevich). ES for fixed p is an existential sentence over ℤ. A transfer principle that settled it would have to
capture global integrality; only global methods (the actual arithmetic of ℤ) do that. This does not exclude a clever
ad hoc encoding, but none is known for any Σ₁ problem of this type.

## 2. Lovász local lemma / Shearer

**Why it worked for E7 [paper].** For odd covering systems one *constructs* an object: residues r_m for each modulus
m are free. Choosing them at random gives a product space, bad events "x is uncovered" depend on few coordinates, and
LLL/Shearer certifies that a good choice exists (Brief 101: McNew–Setty's region, Brief 102 in Lean).

**Why it cannot for ES, fixed p [paper, proof].** For a fixed p there is nothing to choose. Every candidate witness
(T, e, a, d) is a deterministic predicate of p; any event defined from p alone has probability 0 or 1. Then:
* LLL proves "with positive probability no bad event occurs". With 0/1 events this is exactly the deterministic
  statement, so the lemma has no input.
* Adding auxiliary randomness (a random e, a random (a, d), a random order of trials) does not help. LLL's conclusion
  is the wrong shape: it proves that *all* bad events are avoided simultaneously. ES needs *one* success. The union
  "some e works" has positive probability under any auxiliary distribution iff a witness exists. Circular.
* The shape also differs from E7: there, the danger is many events all happening, and dependency limits it. Here the
  danger is that every trial fails; LLL bounds intersections of complements of bad events, not intersections of
  failures for a fixed sample point.

**Random models for p or for N [heuristic].** Replace the factorisation of N_T(e) by a random-integer model. Then
Janson's inequality bounds P(no witness up to E) by exp(−μ + Δ): exponentially small failure. That is the model of
Brief 66 (max e₁ ≈ (log p)^{1.39}). Moving from the model to the actual p needs p's shifted numbers to be typical:
that is an "almost all p" statement (Briefs 73, 77). A per-prime statement does not follow. Hard primes are exactly the
atypical ones: small residues (CORE §2), all factors split in ℚ(√−e) (CORE §7). Shearer's bound over p (dependency
between different p) is meaningless; the events for different p are not linked by the factorisation.

**What would change this [paper].** A free parameter that ranges over a set whose size grows with p, with
independent-enough outcomes. The only free parameters are e and the divisors, and they are pinned to the integers
p + e and ep + 1 (cf. Brief 114). So the route is closed unless the problem is reformulated with genuine freedom.

## 3. Per-prime group facts

**The shift is invisible mod p [paper, exact].** N = (p + e)/4 ≡ e·4⁻¹ (mod p): mod p, N is a small constant. Facts
about (ℤ/p)ˣ apply to reductions mod p. These are primitive roots, orders, Fermat (a^{p−1} ≡ 1), Lucas sequences
(p | U_{p−(D/p)}), Burgess character sums, and Bourgain–Konyagin sums over subgroups. They see the divisors of N only
through characters of (ℤ/p)ˣ evaluated at the prime factors q of N. Whether q | N is a condition on p mod q, in
(ℤ/q)ˣ, not on anything in (ℤ/p)ˣ. Lucas/Fermat-type facts give multiples of p (p | a^{p−1} − 1, p | U_{p±1}). They
do not give divisors of p + e.

**The one bridge is quadratic [paper, CORE §7].** For q | N, (q/p) = (−e/q). Higher power residues have no such bridge:
Eisenstein reciprocity for (q/p)_k involves the primes above p in ℚ(ζ_k), not p mod q.

**What the bridge buys [paper, proof].** Let q = n₂(p), the least non-residue mod p (an odd prime, since p ≡ 1 mod 8).
Take e₀ ≡ 3 (mod 4), e₀ ≡ −p (mod q), so e₀ ≤ 4q and q | N. Then (q/p) = −1, so obstruction R fails at e₀. By Burgess
this gives e₀ ≪ p^{1/(4√ℯ)+ε} (ℯ = 2.718…); under GRH, e₀ ≪ log² p. This is the least-non-residue route of CORE §5 and the
admissible-e remark of CORE §7. It recovers nothing new.

**What it does not buy [computed].** Breaking R is not a witness. On all 10,349 extremes of 10⁹–10¹¹
(`es-kills-data/burgess_e.py`, 9 s):

| e | Type II condition C(e) holds (any a) |
|---|---|
| e₀ (n₂(p) divides N; median 87, max 359) | 6,178 / 10,349 = **59.7%** |
| least admissible e ((p/e) = −1, Jacobi) | 5,359 / 10,349 = **51.8%** |

So at about 40–50% of hard primes, R is broken but the subset effect still blocks. The least Type II e is ≤ e₀ for
10,102 of them, so e₀ is not where the witnesses come from.

**Where the residual lives [paper].** After R is gone, a witness needs a divisor ratio a/d ≡ −1 in (ℤ/e)ˣ, built from
the few (ω(N) ≈ log log p) prime factors of N. Their classes mod e are q mod e. Their presence in N is p mod q. Neither
is a (ℤ/p)ˣ fact. Burgess and Bourgain–Konyagin are tools for large moduli and long or structured sums. Here the
modulus e is ≈ (log p)^C, the group (ℤ/e)ˣ is tiny, and the shortage is in the number of factors, not in the group.
So the residual question is **not** the least non-residue (CORE §5). It is the exact-class question: a Linnik-type
statement for prime factors of one shifted prime in a prescribed class mod e (CORE §7). That is Brief 113's subset
effect, and per-prime group facts do not touch it. This is a reason, not a proof that no group-theoretic argument
exists.

## Files

`es-kills-data/burgess_e.py` (needs sympy; input `per-prime-data/extremes.tsv`) and its output `burgess_e.out`.
