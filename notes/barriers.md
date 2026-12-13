# Why each known method stops short of Erdős–Straus (Brief 93)

For Adeel's own use; not for publication. The conjecture is open and nothing here proves or disproves it.
Labels: **Lean** (on main, standard axioms; name given), **paper** (proof in a note on this branch, named by brief),
**computed** / **computed-bounded**, **heuristic**, **third-party** (someone else's result, not refereed or not
checked here), **lit** (a published theorem quoted). Lean files are under `optimality/` unless stated.

Throughout, a **hard prime** is p prime with p mod 840 in Mordell's six classes EXC (so p ≡ 1 mod 24), and for
e ≡ 3 (mod 4) put N_II(e) = (p + e)/4, N_I(e) = (ep + 1)/4. The conjecture is exactly "every hard prime has a
witness" (`ES_prime_iff_witness`, `conjecture_iff_witnesses`, Lean), and it follows from

> **(H_e)**: for every hard p there are e and a divisor d of N_II(e) or N_I(e) with d ≡ −1 (mod e)

(`conjecture_of_hypHe`, Lean; with a free, an equivalence: `conjecture_iff_hypHeAny`, Lean).

## 0. The picture in one table

| method class | proves | barrier | strongest result against it | what would get past |
|---|---|---|---|---|
| finite coverings / polynomial families | ES on residue classes; all hard p < 10¹⁰ but 29 via `G_general` + `salez_892371480` | square wall; witness modulus must grow with p | `infinite_primes_not_covered`, `no_uniform_witness_bound`, `infinite_primes_no_small_witness` (Lean); 40,238,641 in no G_ℓ (computed) | parameters depending on p: that is (H_e) |
| finite algebraic incompatibility | nothing yet | Schinzel's H makes every finite system satisfiable | `prop3` (Lean, H as a Prop); CORE §7 | e growing with p |
| sieves | almost all p; one (e, kind) obstruction i.o. | parity; dimension; averages only | Briefs 57, 73, 77, 83 (paper); Trybushnyi (Lean, third-party) | a per-prime input |
| least non-residue / characters | lower bounds on witnesses | n₂ < log² p, witnesses ≈ log³ p; R vanishes at admissible e anyway | `witness_ab_nonres`, `leastNonRes_le_witness` (Lean); Brief 88 | control of divisors, not of characters |
| conditional reformulations | ES ⟸ (H_e) | no standard hypothesis implies (H_e) | `not_hypE_and_hypQ` (Lean); Briefs 52, 85 | a new hypothesis, or a proof of (H_e) |

## 1. Finite coverings and polynomial families

**What it proves.** A finite list of residue classes, each carrying a polynomial witness family, proves ES on
those classes: Mordell's 840 reduction (`ErdosStraus.mordell`, `reduction_to_primes`, Lean), the Salez-type
moduli up to 892,371,480 (`salez_892371480`, Lean), and the G_ℓ families for every prime ℓ ≥ 5 (`G_family_II`,
`G_family_I`, `G_general`, Lean). Together, G_ℓ with ℓ ≤ 10⁴ and `salez_892371480` cover all but 29 of the
14,215,707 hard primes below 10¹⁰ (computed, Brief 71). Tree certificates (Elsholtz–Tao families) obey the
parity rules `Parity.*_parity`, `entryOK_parity` (Lean).

**The barrier: the square wall.** A class that is a unit square mod its modulus is not polynomially solvable
(`no_poly_of_unit_square`, Lean), and 1 is a square. Hence any finite list of polynomially solvable classes
misses infinitely many primes (`not_covered_of_unit_square`, `infinite_primes_not_covered`, `Limit.lean`, Lean).
This is Mordell's obstruction made exact: a polynomial witness needs a non-residue, and primes that are
squares modulo everything a finite list looks at escape it. Quantitatively, every witness for a hard prime has
ab ≥ n₂(p) (`witness_ab_nonres`, `leastNonRes_le_witness`, Lean), so no bounded modulus works
(`no_uniform_witness_bound`, Lean).

**The ξ-points (Briefs 8–81).** The τ-theory describes exactly which limit points escape. For every τ and every
odd prime ℓ ∤ τ, ξ_ℓ(τ) has no witness iff no power of ℓ lies in τ's Z-list (`noWitnessAt_iff_starFree`, Lean),
i.e. *exceptional = covered*; τ is hard at every prime ℓ with 4ℓ > (τ+1)(3τ+1) (`tau_hard_sharp`, Lean, sharp);
squares are hard at every odd ℓ ∤ τ (`square_hard_odd`, `sq_not_in_witness`, Lean); and each hard point lifts to
infinitely many primes with no witness of modulus ≤ X, for every X (`infinite_primes_no_small_witness`, Lean).
So the escaping set is understood completely at odd ℓ ∤ τ, and it is never empty.

**Strongest result against the method.** The G families with prime ℓ, the most flexible explicit family we have,
miss 40,238,641 entirely: complete search over all ℓ via the dual factorisation (computed, Brief 75; the only such
prime below 10¹¹). Its least witness uses the composite "ℓ" = 265, i.e. a divisor condition with a = 1.

**What would get past it.** A family whose parameters depend on p beyond its residue class. The composite G
families with a = 1 are exactly Brief 60's divisor conditions C(T, e, 1) (`witOK_of_condII`, `witOK_of_condI`,
Lean), which do cover every hard prime below 10¹⁰ (computed-bounded, Brief 60). That is (H_e): the covering
method, pushed to its limit, becomes the open core.

## 2. Finite algebraic incompatibility

**The idea.** Show that a hard prime cannot fail at all of finitely many e: the conditions "no witness at e₁",
…, "no witness at e_k" contradict each other.

**The barrier.** Under Schinzel's H, for every finite set E infinitely many hard primes have no witness at any
e ∈ E (`prop3`, `prop3_no_cond`, `CondFamilies.lean`, Lean with H as an explicit Prop; Brief 33). The proof
builds p = 1 + Q(E)·t with t making a fixed finite list of linear forms prime, which forces every N_T(e) to be a
product of residues. So a finite incompatibility would **disprove** Schinzel's H for those forms. This is a
conditional barrier: unconditionally we only know one (e, kind) at a time fails i.o. (§3).

**CORE §7 (class-number-one fields).** At e ∈ {11, 19, 43, 67, 163}, obstruction R at e is exactly "p + e (or
ep + 1) is primitively represented by u² + e v²" (paper, standard; 0 mismatches in 4,000 hard primes < 10⁹,
computed). The joint system for all five e lives in five different fields with no algebraic link; reducing mod e
gives nothing beyond (p/e) = 1, and under H infinitely many p satisfy it. A clean description of the hardest
primes, not a contradiction (paper, CORE §7).

**What would get past it.** Any proof must use e growing with p (under H). It cannot be a finite list of local
or norm conditions; it has to be an infinite family whose size grows with p, i.e. a statement about each p.

## 3. Sieves

**What they prove.**

* Upward, almost all: for a finite set S of e ≡ 3 (mod 4), the hard p ≤ x with no a = 1 condition at any e ∈ S are
  ≪ x/(log x)^{1+2σ(S)}, σ(S) = Σ 1/φ(e) (paper, Brief 73; Lean step with the sieve count as a Prop: `theorem1`,
  `theorem_e3` in `HeAlmostAll.lean`, Brief 76). Uniformly for e ≤ (log p)^C: ≤ x·exp(−(0.6479 − ε)C(log log x)²)
  (paper, Brief 77). Independently, #{n ≤ N : ¬ES} ≤ N·exp(−(log N)^{3/4}/8689) for huge N
  (`main_bound_8689`, `primes_not_ES_density_zero`, `external/trybushnyi/`, Lean, third-party, unrefereed).
* Downward, unconditional: for each fixed e ≡ 3 (mod 4), ≫ x/(log x)^{3/2} hard p ≤ x have every prime factor of
  N_II(e) a residue mod e, so no kind-2 witness using e (paper, Brief 57; Lean with the sieve count as a Prop:
  `theorem1`, `theorem2`, `noKind2_of_allR`, `HalfSieve.lean`). Same for kind 1 alone.

**The barriers.**

1. *Parity.* The downward statements ask for N_T(e) with **all** prime factors in a set R of density ½ (the
   residues mod e). One shift is a half-dimensional sieve, and the semi-linear sieve plus Bombieri–Vinogradov
   gives a lower bound (Brief 57). Two shifts (both kinds at one e, so e₀ ≥ 7 at e = 3) is a dimension-1 problem
   of Friedlander–Iwaniec "hyperbolic PNT" type: it needs a level of distribution θ near 1 (Elliott–Halberstam
   suffices; paper, Brief 83 Theorem A). Three or more shifts have dimension > 1, beyond any standard
   distribution hypothesis (paper, Brief 83). So the downward side stops at "e₁ ≥ 7 i.o. under EH"; e₁ ≥ 11
   i.o. is out of reach under every standard hypothesis. GRH gives level ½ only and adds nothing (Brief 83).
2. *Averages only.* Every upward statement counts exceptions; none says anything about a given p. The uniform
   bound of Brief 77 stops at e ≤ exp((log x)^{1/3}) (paper, sketch) and is numerically vacuous below 10¹⁰⁰
   (computed). An exception count, however small, never reaches zero: a sieve cannot exclude a thin set of p
   that are squares modulo everything small, which is exactly what the square wall and `prop3` produce.

**What would get past them.** A per-prime input: an arithmetic reason why *this* p has a good divisor. Sieves
can at best make the exceptional set very thin; closing it needs something that is not a counting argument.

## 4. Least non-residue and character bounds

**What it proves (the hardness side).** Every witness of a prime p ≡ 1 (mod 4) has ab a non-residue mod p, so
ab ≥ n₂(p) (`witness_ab_nonres`, `leastNonRes_le_witness`, `WitnessLower.lean`, Lean), and Mordell's classes are
exactly n₂(p) ≥ 11 among p ≡ 1 (mod 4) (`exc_iff_leastNonRes`, Lean). Linnik–Xylouris gives infinitely many hard
p with every witness ab ≥ c·log p, c < 1/5 (paper, Brief 86; Lean given `HypN2Log c` as a Prop:
`hard_witness_lower_log`). With GRH for Dirichlet L-functions this improves to ≫ log p·log log p (paper, Brief
86 Theorem B). Brief 88 reports that GRH for Dirichlet L-functions now has a Lean proof by L. Alpöge (Nov 2026;
**third-party, unrefereed**), which makes Theorem B unconditional *on that basis*; a third-party Lean proof of the
needed n₂ bound, `Paley.many_squares_unconditional`, is reported but not built here.

**The barrier: a ceiling.** The route can only prove ab ≥ n₂(p), and n₂(p) < log² p for every prime p ≥ 5
(Lamzouri–Li–Soundararajan Cor. 1.1, lit, under GRH, so unconditional given Alpöge). The observed records for the
least witness are ≈ 0.5–0.75·log³ p (computed-bounded, Briefs 15, 42, all hard p < 10¹²). The missing factor is
about log p/log log p, and no character bound can supply it.

**The deeper barrier (for proofs, not lower bounds).** On the upward side the character method controls the
wrong thing. By reciprocity, for a prime q | N_T(e), (q/e) = (q/p) (paper, Briefs 82–83, Lemma D, 0 failures in
55,464 pairs, computed). So obstruction R at e ("every prime factor of N_T(e) is a residue mod p") is a character
condition, and at an **admissible** e, (p/e) = −1, it is automatically false, since (N_II/p) = (e/p) = −1 (paper,
CORE §7). Admissible e exist with e ≪ log² p (LLS Thm 1.4, lit, GRH; Brief 85). So characters already remove R at
small e. What remains is the *subset effect*: no product of the available prime factors lands on −1 mod e. That
is a question about the residues mod e of the divisors of one integer, which character sums do not see. Brief 85
measured it: the least admissible e is good with a divisor for only 68.2% of hard p < 10¹⁰ (computed).

**What would get past it.** Control of the divisor set {d | N} in (ℤ/e)^× for a single N, not of one character.

## 5. Conditional reformulations

**What they give.** (H_e) ⇒ ES (`conjecture_of_hypHe`, Lean, Brief 56), with free a an equivalence
(`conjecture_iff_hypHeAny`, Lean), and the factorisation form: C(II, e, 1) at n iff m·n + 1 = (4km − 1)(em − 1)
for some k, m (`condII_one_iff`, Lean, Brief 65). Brief 85 split (H_e) into a GRH part (an admissible e exists,
`HypE`) and a prime-factor part:

* `HypE B ∧ HypQ B` ("every admissible e works") is false for every B (`not_hypE_and_hypQ`, Lean; p = 1201,
  e = 11, (1201 + 11)/4 = 3·101);
* the "some admissible e has a prime factor ≡ −1 (mod e)" form implies ES (`conjecture_of_hypEQ`, Lean) but is
  heuristically false for infinitely many p, for every bound (heuristic; Kubilius model fits data to 10¹² within
  0.06, Brief 85);
* the divisor form `HypED` implies ES (`conjecture_of_hypED`, Lean) and is viable, but no more standard than (H_e).

**The barrier.** No standard hypothesis (GRH, Elliott–Halberstam, Hooley, Chowla/Elliott, Schinzel's H) is known
to imply (H_e) (lit survey, Brief 52). GRH, now (third-party) a theorem for Dirichlet L, only supplies the
admissible e; it does no work on the subset effect (Brief 85). Schinzel's H points the other way: it produces
hard primes failing every finite set of e (`prop3`). So the reformulations move the problem, they do not reduce it.

**What would get past it.** A hypothesis about divisors of shifted primes in residue classes that is (a) believed,
(b) strictly weaker-looking than (H_e) itself. Brief 85 suggests none of the standard ones fits.

## 6. What remains

**The per-prime statement (CORE §7).** For each hard p there is e ≡ 3 (mod 4), plausibly e ≤ (log p)^C, such that
N_II(e) or N_I(e) has a divisor d ≡ −1 (mod e). At non-admissible e this fails whenever all prime factors split in
Q(√−e) (obstruction R) or by the subset effect; at admissible e only the subset effect can fail. All data agree:
every hard p < 10¹⁰ has such e ≤ 143 (computed-bounded, Brief 60), least e record 87 below 10¹² (computed-bounded,
Brief 42), and a random model predicts the needed e grows like (log p)^{2 ln 2} ≈ (log p)^{1.39} (heuristic,
Brief 66).

**Why it is beyond everything above.** Coverings (§1) cannot depend on p beyond a residue class; incompatibility
arguments (§2) need finitely many e, which H forbids; sieves (§3) count p and cannot reach a given p, and on the
downward side hit parity; character bounds (§4) control one character, which removes R but not the subset effect,
and their own ceiling is log² p; reformulations (§5) trade (H_e) for hypotheses no stronger than it. Even the
weakest per-prime ingredient is open: that (p + e)/4 has a prime factor in a prescribed class mod e for some
e ≤ (log p)^C, a Linnik-type problem for the prime factors of shifted primes (paper/heuristic assessment, CORE §4,
§7). A heuristic count shows why one e never suffices: N_T(e) has about log log p prime factors, so about
(log p)^{ln 2} divisors, while e must be large enough that −1 mod e is not hit by chance; collecting enough
independent tries needs e ≈ (log p)^{2 ln 2} (heuristic, Brief 66 §3).

**What kind of new idea would be needed.** Something that sees, for one individual prime p, the multiplicative
structure of many shifted numbers p + e (and ep + 1) at once, and forces one of their divisor sets to meet a
residue class −1 mod e. Known tools see one character at a time (Burgess, GRH) or one p on average (sieves); what is
missing is a per-prime "divisors of shifted primes equidistribute mod e" statement, or a structural argument that
produces a solution directly rather than searching for one (for example a parametrisation of 4/p = 1/x + 1/y + 1/z
by an algebraic object attached to p, such as a point on a variety or an ideal in a field depending on p, whose
existence is guaranteed). Nothing of that kind is known for this problem, and the Elsholtz–Tao log³ p count on
average is the closest existing statement. Absent such an idea, the honest summary is: the conjecture is checked to
10¹², proved for almost all n, and its open core is a per-prime divisor problem that no current method reaches.

## Sources (on `research-notes` unless stated)

`cond-families.md` (31/33), `half-sieve.md` (57), `a-one.md` (60), `he-model.md` (66), `g-share.md` (71),
`he-almost-all.md` (73), `no-g.md` (75), `he-uniform.md` (77), `he-records.md` (82), `e1-unbounded.md` (83),
`cond-clean.md` (85), `witness-lower-gr.md` (86, 88), `per-prime-1e12.md` (42), `conditional.md` (52),
`tau-theory.md` (Briefs 17–81), `preprints.md` (30); claude/CORE.md in the Project. Lean names checked to exist on
main at the time of writing.
