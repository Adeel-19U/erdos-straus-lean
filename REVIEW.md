# A guide for reviewers

This note is for a mathematician checking this repository. It covers what is claimed, the
mathematics behind each step, what has to be trusted, and what is new compared with the
literature. The Lean code is meant to be checkable without reading most of it: almost
everything large is generated data that a short, general checker verifies.

## 1. What is claimed

Write ES(n) for "4/n = 1/x + 1/y + 1/z has a solution in positive integers". The Erdős–Straus
conjecture says ES(n) for all n ≥ 2. It is **open, and not proved here**.

`Challenge.lean` states eight theorems. Each one says: for every n > 2 outside some residue
classes, there are natural numbers 1 ≤ x < y < z with `(4 / n : Rat) = 1 / x + 1 / y + 1 / z`.
That is exactly the form of `Erdos242.erdos_242` in Google DeepMind's formal-conjectures, with a
residue condition added.

| Lean name | Modulus | Excluded classes | Source, and what it reports |
|---|---|---|---|
| `mordell` | 840 | 1, 121, 169, 289, 361, 529 | Mordell (1969) |
| `ionascu_wilson_1320` | 1,320 | 12 listed | Ionascu–Wilson (2010), Thm 2.1 |
| `ionascu_wilson_9240` | 9,240 | 34 listed | Ionascu–Wilson (2010), Thm 2.2 |
| `mod_2762760` | 2,762,760 = 840·11·13·23 | squares of units, and 94 listed | Ionascu–Wilson: 2,299 classes left by their (non-optimal) computer search |
| `salez_120120` | 120,120 = 840·11·13 | squares of units, and 9 listed | Salez (2014): his sieve leaves 192 |
| `salez_2042040` | 2,042,040 = 840·11·13·17 | squares of units, and 49 listed | Salez's sieve leaves 1,507 |
| `salez_38798760` | 38,798,760 = 840·11·13·17·19 | squares of units, and 318 listed | Salez's sieve leaves 13,380 |
| `salez_892371480` | 892,371,480 = 840·11·13·17·19·23 | squares of units, and 2,720 listed | Salez's sieve leaves 147,348 |

The statement mod 892,371,480 lists 2,720 classes, so it is preceded by
`set_option maxRecDepth 10000 in`: Lean's default recursion limit is too small to parse a list
literal that long. The option only affects parsing and elaboration, not what is stated.

"Squares of units" is the hypothesis

    hsq : ∀ a, gcd(a, M) = 1 → a² mod M ≠ n mod M.

So a class that is a square of a unit mod M is excluded, while a square class sharing a factor
with M is not. Counting inside Mordell's six classes, the last five theorems exclude 2,074, 189,
1,489, 13,278 and 145,280 classes. The sources' counts (2,299, 192, 1,507, 13,380 and 147,348)
are what their sieves leave at the same moduli. They are not claimed to be minimal there, and
the theorems here use one further refinement (section 3), so the comparison shows how much that
refinement adds, not an improvement on a theorem.

The names `salez_*` refer to Salez's moduli; the theorems themselves are not statements that
Salez makes.

Why squares of units are excluded: no polynomial identity of the kind used here covers a class
that is the square of a unit mod its modulus (Mordell; see Elsholtz–Tao 2013). Squares that share
a factor with the modulus can be covered, for example 0 mod 121 by scaling from 11. Refining does
not help either. If r is the square of a unit a mod M, then for any multiple M·Q of M some lift
a + M·t is a unit mod M·Q (choose t by the Chinese remainder theorem), and its square is a lift
of r that is again the square of a unit. So every finite splitting of r keeps a piece that no
identity covers, and these theorems cannot do better on squares of units by this method. Both
steps are proved in Lean in `optimality/`, a separate Mathlib project in this repository (main
stays Lean core only). `no_poly_of_unit_square` states the obstruction at a modulus M in exactly
the form of `hsq`, with one corollary per modulus. `not_covered_of_unit_square`
(`Optimality/Limit.lean`) proves the splitting statement: no finite list of classes solvable by
polynomials, with any moduli, covers a class that is the square of a unit. (Its proof takes the
unit lift from Dirichlet's theorem in Mathlib: a prime p ≡ a (mod M) larger than M·Q.) "Solvable by polynomials" is erdos-tracka's definition, following Elsholtz–Tao, so
that project's definition is part of what a reader has to accept for this remark. It matches the
paper's (Section 1, before Prop. 1.9): rational polynomials with positive integer values at every
large enough n in the class and 4/n = 1/P₁(n) + 1/P₂(n) + 1/P₃(n) there (an identity of rational
functions, since the class is infinite). The paper defines it for primitive classes only;
erdos-tracka's version applies to every class, which only strengthens results that assume it. The same
project proves Bright and Loughran's local constraint for prime n.

What to read first: `Challenge.lean` (the statements); then `ErdosStraus/Basic.lean` and
`ErdosStraus/Distinct.lean`, which connect the internal definition used in the proofs to these
statements.

## 2. The internal statement

The proofs use the division-free form

    ES n  :=  ∃ x y z > 0,  4xyz = n(yz + xz + xy)          (Basic.lean)

* `eq_iff_rat` and `ES_iff_rat` prove that this is the fraction statement, for n > 0.
* `ES_iff_distinct_rat` (`Distinct.lean`) proves that for n ≥ 3, any solution gives one with
  x < y < z. A repeated term 2/y is rewritten as 1/(y/2), or as 1/p + 1/(yp) with
  p = (y + 1)/2. The cases where this would create a new repeat are shown to be impossible.
  The result is known (Graham 2013; Eppstein 1995; see section 7). The proof here is
  self-contained.

Each public theorem is a single line: apply `ES_iff_distinct_rat` to an `ES` result.

## 3. The mathematics, step by step

Every step below is a lemma proved for all values of its parameters. The generated files only
supply parameters, and the Lean kernel checks them with `decide`.

**Scaling.** ES(m) and m | n imply ES(n): multiply x, y, z by n/m (`ES.mul`, `ES_of_dvd`).

**Easy classes.** For even n, 4/(2m) = 1/m + 1/(2m) + 1/(2m). For n = 4k + 3,
4/n = 1/(k+1) + 1/(a+1) + 1/(a(a+1)) with a = n(k+1).

**Type I and Type II identities** (`Congruence.lean`). For positive a, b, c, d:

* Type I: if n(a + b) + c = 4abcd, then 4/n = 1/(abdn) + 1/(acd) + 1/(bcd).
* Type II: if nc + a + b = 4abcd, then 4/n = 1/(abd) + 1/(acdn) + 1/(bcdn).

As congruences these become two tests, each covering a whole residue class:

* (1, a, b, c): n(a + b) ≡ −c (mod 4abc);
* (2, a, b, e): e | a + b and n ≡ −e (mod 4ab).

`witOK r M w` checks a test w against the class r mod M. It requires the test's modulus to divide
M. `witOK_sound` turns a passing check into ES(n) for every n ≡ r (mod M).

**Mordell's theorem** (`Mordell.lean`). Each of the 204 classes n ≡ 1 (mod 4) mod 840 outside
the six gets one witness for a Type I/II test. All 204 are checked in one kernel computation.
The witnesses come from a computer search and need not be Mordell's own identities.

**Elsholtz–Tao families** (`Families.lean`). Some classes need a witness that depends on n.
Elsholtz and Tao (Prop. 1.9) list seven families, each with three parameters. Six of them are
kinds 5 to 10 here; the seventh, II1, is the Type II congruence test. Each is given by its
defining congruences on n (for I1 with parameters a, d, f: 4adf ∣ (4a²d + 1)n + f, and so on;
the table is in `Families.lean`). Under them the family's Type I or Type II parameters a, b, c, d
are integers, given by exact divisions, and the Type I or II identity holds; the lemmas `I1_eq`
… `II3_eq` prove this for a single n. `famLinOK` checks the congruences for every n in a class
r mod M, coefficient by coefficient in n = Mk + r (`linOK`, and `quadOK` for the quadratic
congruence of I3). So a wrong parameter can only make the check fail, never prove something
false. (The tables in `IonascuWilson.lean` and `Subclasses.lean` give a few families as
polynomials in k instead, checked by `famOK`: 4xyz = n(yz + xz + xy) as an identity of
polynomials, coefficient by coefficient.)

**Ionascu–Wilson** (`IonascuWilson.lean`). Mod 1320, each class outside the 12 is handled in
one of three ways:

* it is divisible by 3, 5 or 11 (then use scaling plus Mordell);
* it has a congruence witness;
* for 601 and 1129, it is covered by a polynomial family.

Mod 9240, the classes outside Mordell's six follow from Mordell. Inside them, each class
outside the 34 is divisible by 11 or is a proved subclass.

**The tree certificates** (`Tree.lean`) are the core of the five large results. They follow the
shape of the sieve that Salez describes (one prime at a time), with witnesses and families from
this repository's own search, not his equations.

1. Start from Mordell's six classes mod 840. Refine one prime at a time: a class r mod m splits
   into its p lifts r + mj mod mp, for 0 ≤ j < p.
2. Each lift either gets a *reason* or stays *open*. A reason is one of:
   * a divisor q ≥ 2 of mp dividing the class, with q mod 840 outside Mordell's six (scaling plus
     Mordell; q need not be prime, and the generator only uses primes);
   * a Type I/II witness;
   * an Elsholtz–Tao family;
   * at the last level only, an exclusion: the class is listed (looked up in a search tree of
     the listed classes, `NatTree`; only membership in its list is used), or it is a² for a unit a, with
     a given explicitly. To keep the data small, each parent r carries one root s, and a
     square child stores only t + 1, standing for a = s + m·t (0 marks a listed class). A root of that form exists by the
     Chinese remainder theorem, and Lean checks a² ≡ c and gcd(a, mp) = 1 directly, so the
     encoding needs no trust.
3. Open lifts are the parents at the next level. A class settled at a coarse modulus is checked
   once for all its lifts.
4. Last, each class still open is split once more, by its own factor (2, 3, 6, 17 or 19). This
   is accepted only if every piece has a reason (`splitOK`).

Two lemmas carry the whole argument, and both hold for arbitrary data:

* `levelOK_sound`: if a level passes `levelOK`, every n whose class mod m is a parent satisfies
  ES(n), or is excluded, or lies in an open lift.
* `splitOK_sound`: if the split passes, every n in a split class satisfies ES(n).

The data is cut into chunks of up to about a thousand entries, so that each kernel check stays
small. `Covers m M side P O` states what a chunk proves: every n > 0 with `side n` and n mod m in
P has a solution, or n mod M is in O. `Covers.append` combines two chunks, and the chunks of a
level are combined as a balanced binary tree. The final theorem `ES_<name>` chains the levels
from 840 up to M. The chunks form a tree too: the classes a chunk leaves open are cut into the
chunks of the next level, and its list O is *defined* as the concatenation of their parent
lists, so consecutive levels fit together by definition. `levelO` checks a chunk's entries and
that its open children are exactly O in one pass (`levelO_spec` reduces it to `levelOK`). Entries are stored as single
numbers, kind + 16·(a + A·(b + B·c)), with A and B sized to the data. A Type II witness stores
only a and b: its last parameter is recomputed as the least positive e with c + e ≡ 0 (mod 4ab) for the
class c, plus an offset that is always 0 here. Lean unpacks them with /
and %, so the packing needs no trust either.

**A check that the sieve is the published one.** The tree leaves open exactly Salez's counts at
each level: 34 classes mod 9,240, 192 mod 120,120, 1,507 mod 2,042,040, 13,380 mod
38,798,760 and 147,348 mod 892,371,480. That is a consistency check of the generator, not part of the proof.

## 4. What has to be trusted

* **The Lean kernel**, and the statement of each theorem in `Challenge.lean`.
* **Standard axioms only.** The audit in CI prints `propext`, `Classical.choice` and
  `Quot.sound` for all eight theorems, and fails on `sorryAx` or anything else.
* **Not trusted:**
  * the Python scripts that found the witnesses, families and trees;
  * `decide +kernel`. It makes the kernel evaluate the checker; it is not an oracle.
* **Independent checks.**
  * `lake comparator` checks that `Solution.lean` proves exactly the statements of
    `Challenge.lean`, and runs a second kernel (nanoda) on the proofs.
  * The proofs have also been replayed by con-ron, the independent kernel the Palomar registry
    requires: all eight theorems were accepted in under 2 minutes on two cores (peak memory 1.6 GB).
  * The `independent-kernels` GitHub workflow repeats both checks, as two parallel jobs, on every
    push that touches the compared package (main and any branch, so a branch is replayed before
    it is merged), and keeps their logs as artifacts, so the claims above can be checked from the
    Actions tab. On a two-core runner (December 2026) `lake comparator` takes about 2.5 minutes and
    con-ron about one minute, after the build.

**The CI workflows** (`.github/workflows/`):

| Workflow | When | What |
|---|---|---|
| `build.yml` (`build`) | every push except to `research-notes` (so every commit that can reach main carries the checks branch protection requires) | root `lake build` and the axiom audit of the eight theorems; `optimality/` build (Mathlib) and `scripts/audit_optimality.sh` |
| `replay.yml` (`independent-kernels`) | pushes touching the compared package | `lake comparator` (Lean kernel and nanoda) and con-ron |
| `xi5.yml` (`xi5`) | pushes touching `optimality/Xi5/` or `scripts/xi5/`; by hand | the Xi5 certificate library (about 15–25 minutes), its axioms, and that its certificates regenerate identically |
| `trybushnyi.yml` (`trybushnyi`) | pushes touching `external/trybushnyi/`; by hand | builds Trybushnyi's pinned third-party Lean package and compiles our bridge files inside it (section 5) |
| `reproducible.yml` (`reproducible`) | weekly; by hand | `scripts/check_reproducible.sh` |
| `erdos7.yml` (`erdos7`) | pushes touching `erdos7/` or `scripts/audit_erdos7.sh`; by hand | the separate Erdős Problem 7 package and `scripts/audit_erdos7.sh` (not part of the Erdős–Straus claims; see `erdos7/README.md`) |

To check it yourself: install Lean 4.36.0 (elan reads `lean-toolchain`), then run `lake build`.
That takes about 100 seconds on two cores. `scripts/check_reproducible.sh` regenerates every
generated file from the scripts in a clean checkout and fails unless the result is identical.

## 5. What is new, and what is not

**Classical, now formalized:**

* Mordell's theorem;
* Ionascu and Wilson's Theorems 2.1 and 2.2, including the parts they state for all n;
* the reduction to primes, and to x < y < z.

To our knowledge, no earlier public formalization proves Mordell's theorem for all n, Ionascu
and Wilson's theorems, or any of the sieve results. The README lists the projects we compared
against; domainus/math proves the prime form of Mordell's reduction.

**Computational results stated as theorems:**

* Salez's sieve counts at 120,120, 2,042,040, 38,798,760 and 892,371,480 were reported from a
  computer search. Here the corresponding statements become theorems: the tree leaves open
  exactly his counts, and refining once more settles 3, 18, 102 and 2,068 further classes.
* At Ionascu and Wilson's modulus 2,762,760, where their own search was not optimal, the same
  sieve that reproduces Salez's counts leaves 2,137 classes (2,299 in their report). Splitting
  63 of them by one more factor (2, 3, 6 or 17) leaves 2,074.
* None of this is new mathematics about Erdős–Straus. Splitting a class by a factor Q is the same
  as working at modulus Q·M; Refining by 17 or 19 is the next step of Salez's own sieve, applied
  early to a few classes; refining by 2, 3 or 6 he never does, so those refinements are outside
  his table rather than below it. What is new is that the counts are
  proved, and the certificate format that makes such proofs small enough to check.

**What it does not do:** prove the conjecture for any new infinite family of primes beyond the
identities above, or say anything about the excluded squares of units other than that this
method cannot reach them.

**The limit of the method, proved.** `optimality/Optimality/Limit.lean` proves that for any
finite list of residue classes, each solvable by polynomials in Elsholtz and Tao's sense, with
any moduli, infinitely many primes lie in none of them (`infinite_primes_not_covered`). The
argument is classical (primes p ≡ 1 modulo the product of the moduli, and the square
obstruction). derekblair/math-proofs (`es_crt_escape`) formalizes the same CRT-and-Dirichlet
escape under explicit local quadratic hypotheses on each progression; the link from polynomial
identities to those hypotheses is not formalized there. Here the hypothesis is
`SolvableByPolynomials`, which, to our knowledge, makes this the first formal statement of the
limit in terms of polynomial identities.

`optimality/Optimality/Bridge.lean` proves that every reason the certificates here use gives
such a class. It imports the main package's own definitions (`optimality/` requires the root
package by path), so nothing is restated. A witness passing `witOK r M w`, Type I or II, makes
r mod M solvable by polynomials (`solvable_of_witOK`): with d = (n(a + b) + c)/(4abc), or
d = (n + e)/(4ab), the identities of section 3 are identities of polynomials in n. A family
passing `famOK` does the same once M > 0 (`solvable_of_famOK`): substitute k = (n − r)/M; so does
one passing the tree's `famLinOK` (`solvable_of_famLinOK`): each of its Type I or II parameters is
a polynomial in n, of the form (αn + β)/q (or (n² + fn + K)/q for I3). A
divisor q ≥ 2 with q mod 840 outside `EXC`, q | M and q | r does too (`solvable_of_divisor`):
scale `mordell`'s solution for q by n/q. `solvable_of_entryOK` covers every entry the tree
checker accepts other than an exclusion (kind 0). The corollaries `Reason.not_covers_all_primes`,
`Reason.infinite_primes_not_covered` and `entryOK_infinite_primes_not_covered` then say that no
finite set of such certificates, at any moduli, covers all primes; all use only the standard
axioms. So no refinement of this method proves the conjecture. This is a statement about the
method, not about the conjecture: it says nothing about whether the escaping primes have
solutions, and "solvable by polynomials" is erdos-tracka's definition, which a reader has to
accept for this remark.

**Near-squares and parity, proved.** A near-square class at a prime p is a quadratic
non-residue at p and the square of a unit modulo the rest of the modulus.
`optimality/Optimality/NearSquare.lean` proves that a class solvable by polynomials that
contains a near-square class at p has p in its modulus (`dvd_of_solvable`, from
`no_poly_of_square`). `optimality/Optimality/Parity.lean` proves, by quadratic reciprocity, a
parity rule for each of the seven families of Elsholtz–Tao, Prop. 1.9, as tabled in the
optimality README: p divides the family's parameters to an odd power (II1, I4: v_p(ab); II2:
v_p(f); I1: v_p(d); I2: v_p(acf); II3: v_p(de); I3: v_p(d), with p ∤ f). They are stated for
integers and for classes (`II1_class` … `I3_class`), and for the Type II witnesses the
certificates use (`witII_parity`). These are necessary conditions on any family class that
covers a near-square; they settle no new class of the eight statements. The families are taken
as tabled; their match with Elsholtz–Tao's paper was checked by hand (Brief 16), not formalized. Their
link to the tree's family kinds 5–10 (checked by `famLinOK`) is formalized (`Optimality/FamLink.lean`:
`famLinOK_fam`, `entryOK_toFam`).

**An explicit density bound, proved.** `optimality/Density.lean` derives from `ES_salez7`
that for every X at most 145,280 · (⌊X / 892,371,480⌋ + 1) integers 1 ≤ n ≤ X have no solution
(`card_not_ES_le`; 145,280 = 142,560 squares of units + 2,720 listed classes). Density zero is
classical (Vaughan 1970) with much stronger bounds; this is only the explicit bound that the
certificate gives, now formally checked.

**Density zero, proved.** `optimality/Density/Zero.lean` proves `density_not_ES_zero`:
#{n ≤ X : ¬ES(n)}/X → 0, through one explicit family (if (n + 3)/4 has a divisor q ≡ 2 mod 3, then
(2, 1, q, 3) is a witness mod 4q) and the divergence of Σ 1/q over primes q ≡ 2 (mod 3). Classical
(Erdős, Vaughan); new only as a kernel-checked proof. It does not use the certificates.

**The conjecture as a statement about witnesses.** `optimality/Optimality/Witness.lean`:
`ES_prime_iff_witness` (for every prime p, ES(p) holds iff some witness passes `witOK` on p mod M
for some M > 0; the modulus can be taken ≤ 2p³, `ES_prime_iff_witness_le`) and
`conjecture_iff_witnesses` (the conjecture holds iff every prime in Mordell's six classes has a
witness). These are reformulations and prove nothing new about any prime.
`Optimality/WitnessLower.lean` bounds witnesses from below: for an odd prime p every witness has
−ab a non-residue mod p (`witness_neg_ab_nonres`), so the modulus is at least the least
non-residue when p ≡ 1 (mod 4) (`leastNonRes_le_witness`), and no bound C on the modulus works for
all primes in the six classes (`no_uniform_witness_bound`).

**Explicit families for all primes ℓ.** `Optimality/GFamily.lean` proves, for every prime ℓ ≥ 5,
explicit Type I/II witnesses for the n ≡ 1 (mod 24) in certain classes mod ℓ (`G_family_II`,
`G_family_I`); as corollaries ES(n) for every n ≡ 1 (mod 24) with n ≡ −c (mod ℓ), c = 1, 2, 3, 7,
whenever −c is a non-residue mod ℓ (`ES_neg_one`, `ES_neg_two`, `ES_neg_three`, `ES_neg_seven`).
These are families of the classical kind, proved uniformly in ℓ.

**Points no witness reaches.** For a prime ℓ, ξ_ℓ(τ) is the profinite point that is τ at ℓ and 1
at every other prime. The `Xi5` files (`optimality/README.md`) prove that certain such points lie in
no class of a given kind, at any modulus: type-ab classes (and so every Type I/II witness) miss
ξ₁₇(τ) and ξ₁₇(τ⁻¹) for 1 ≤ τ ≤ 7 (`xi_not_in_ab`, `no_witness_all`); every Type I/II witness misses
ξ_ℓ(2) and ξ_ℓ(2⁻¹) for every prime ℓ ≥ 7 (`two_not_in_witness`), and ξ_ℓ(τ) and ξ_ℓ(τ⁻¹) for
τ = 3, 5 (ℓ ≥ 11) and τ = 13 (ℓ ∉ {2, 5, 7, 13}) (`three_not_in_witness`, `five_not_in_witness`,
`thirteen_not_in_witness`), and for every τ = 1, …, 13 at every prime ℓ outside an explicit
exceptional list, the largest entry being 47 (`Xi5/SmallTau.lean`, `one_not_in_witness` …
`twelve_not_in_witness`; nothing is claimed at the listed ℓ); all seven families miss ξ₅ and ξ₇ at 17 when v₁₇ of the modulus is at
most 5 (`xi5_not_in_family`). `Xi5/PtsToPrimes.lean` turns such a point into primes: for every prime
ℓ ≥ 7 and every X, infinitely many primes p ≡ 2 (mod ℓ) have no witness of modulus ≤ X
(`two_infinite_primes_no_small_witness`). These primes may have larger witnesses: like everything in
this section, these results are about the covering method, not counterexamples.

**Conditional results.** `Optimality/CondFamilies.lean` proves that a divisor condition on
(n + e)/4 or (e·n + 1)/4 gives a witness (`ES_of_condII`, `ES_of_condI`), and, assuming Schinzel's
Hypothesis H for explicit linear forms (an explicit hypothesis `HypH`, not an axiom), that for every
finite set E infinitely many primes in Mordell's classes have no witness using any e ∈ E (`prop3`).

**Trybushnyi's theorem, used through a bridge (third-party).** `external/trybushnyi/` holds two
bridge files compiled by the `trybushnyi` workflow inside Trybushnyi's Lean package
(arXiv:2611.14167, unrefereed; pinned by SHA-256, not copied here). `ES_iff_MyRep` identifies our
`ES` with his `MyRep 4`; `main_bound_8689` gives #{2 ≤ n ≤ N : ¬ES(n)} ≤ N·exp(−(log N)^{3/4}/8689)
once ⌊log₂ N⌋ ≥ 2⁶⁴, and `primes_not_ES_density_zero` says that the primes without a solution have
relative density 0 among the primes. These rest on his theorem as formalized in his package (kernel-
checked in our CI, with his `lean4checker` replay), on Lean 4.22 and Mathlib v4.22, not on this
repository's proofs.

## 6. Map of the files

**Hand-written: these are the files to read.** The eight files in `ErdosStraus/` are about 900
lines together, and every definition and theorem in them has a docstring. The three statement
files are longer only because they spell out the lists of listed classes.

| File | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean` | The eight statements, and their one-line proofs. |
| `ErdosStraus.lean` | The same theorems inside the library, with `#print axioms`. |
| `ErdosStraus/Basic.lean` | `ES`, the fraction form, `EXC`, scaling, even n and n ≡ 3 (mod 4). |
| `ErdosStraus/Distinct.lean` | Any solution gives one with x < y < z. |
| `ErdosStraus/Congruence.lean` | Type I/II identities, their congruence tests, `witOK_sound`. |
| `ErdosStraus/Poly.lean` | Polynomials in k, `famOK_sound`. |
| `ErdosStraus/Covering.lean` | Divisors, tables of witnesses and of families: `ES_of_easy_divisor` and others. |
| `ErdosStraus/Families.lean` | The Elsholtz–Tao families, checked by their congruences: `famLinOK_sound`. |
| `ErdosStraus/Tree.lean` | The tree checker: `levelOK_sound`, `levelO_spec`, `splitOK_sound`, `Covers.append`. |
| `ErdosStraus/Reduction.lean` | The conjecture follows from its case for primes. |

**Generated: data plus `decide`.** Each file states what it proves in a docstring at its top.
Its theorems are kernel checks of data by the checkers above, combined by short proofs that
the generator writes from a fixed template.

| File | Contents |
|---|---|
| `Mordell.lean` | A witness for each of the 204 classes; `mordell`. |
| `Subclasses.lean` | Subclasses mod 840·q for primes 11 ≤ q ≤ 43. |
| `IonascuWilson.lean` | `ES_iw1320`, `ES_iw9240`. |
| `Big/`, `Salez4/` to `Salez7/` and their top files | Tree data and the final theorems `ES_big`, `ES_salez4` to `ES_salez7`. |

`scripts/regenerate.sh` writes every generated file, in named stages: `mordell`, `families`,
`sub`, `iw`, `tree`, `modules` and `coverage`. `scripts/check_reproducible.sh` runs it
in a clean checkout and fails unless the result is identical to the committed files.
`scripts/analysis/` holds the searches behind statistics quoted in the README. None of the
scripts has to be read to check the proofs.

**`optimality/`** (Mathlib; not among the eight statements; details and theorem names in
[`optimality/README.md`](optimality/README.md)):

| File | Contents |
|---|---|
| `Optimality/Squares.lean`, `Limit.lean` | Squares of units: no polynomial identity, at any modulus or splitting; the limit of the method. |
| `Optimality/Bridge.lean` | Every reason the certificates use is solvable by polynomials. |
| `Optimality/PrimeConstraint.lean`, `Reciprocity.lean` | Bright–Loughran's constraint for prime n. |
| `Optimality/Parity.lean`, `NearSquare.lean`, `ParityTree.lean`, `FamLink.lean`, `Lineage.lean` | Parity rules for the seven families at a near-square; their link to the tree's reasons; the 1801801 lineage. |
| `Optimality/Witness.lean`, `WitnessLower.lean`, `WitnessLowerGR.lean` | The conjecture as a statement about witnesses; lower bounds by the least non-residue; Mordell's classes are n₂(p) ≥ 11, and n₂ lower bounds (explicit Props) give witness lower bounds for infinitely many hard primes. |
| `Optimality/GFamily.lean`, `GTable.lean`, `GGeneral.lean` | Explicit witnesses for every prime ℓ ≥ 5 (Theorem 1 of `notes/hard-primes.md`); the exact G sets for ℓ ≤ 61 and in general. |
| `Optimality/CondFamilies.lean` | Divisor conditions; Proposition 3 under Hypothesis H (an explicit hypothesis). |
| `Optimality/CondHe.lean`, `CondA1.lean`, `CondClean.lean`, `HalfSieve.lean`, `HeAlmostAll.lean` | Conditional statements, every hypothesis an explicit `Prop`: (H_e) ⇒ the conjecture; a = 1 facts; the GRH-style split of (H_e) (the universal form refuted at p = 1201); the steps from the sieve bounds of Briefs 57 and 73 (the sieve bounds themselves are not proved in Lean). |
| `Density.lean`, `Density/Count.lean`, `Density/Zero.lean` | The explicit bound from the certificate; density zero. |
| `Xi5/` | Profinite points in no family or witness class: ξ₅, ξ₇ at 17 (certificate chunks `L*`, `Good*`, built by the `xi5` workflow), type ab at every level (`ABAll`, `WitnessAll`), the easy direction at 17 and U₁₁ = U₁₃ = ∅ (`LimitCert*`), τ = 1, …, 13 at every prime outside a short list (`TwoHard`, `ThreeFiveHard`, `HardResidues`, `SmallTau`), and primes with large witnesses (`PtsToPrimes`). |
| `Audit.lean` | `#print axioms` for the main theorems, checked in CI by `scripts/audit_optimality.sh`. |

**`external/trybushnyi/`**: `Bridge.lean` and `PrimesDensity.lean`, compiled inside Trybushnyi's
package by the `trybushnyi` workflow (not by `lake build`); see section 5 and its `README.md`.

## 7. References

* L. J. Mordell, *Diophantine Equations*, Academic Press, 1969, pp. 287–290.
* C. Elsholtz and T. Tao, Counting the number of solutions to the Erdős–Straus equation on unit
  fractions, *J. Aust. Math. Soc.* 94 (2013), 50–105.
* E. J. Ionascu and A. Wilson, On the Erdős–Straus conjecture, arXiv:1001.1100 (2010).
* S. E. Salez, The Erdős–Straus conjecture: new modular equations and checking up to N = 10^17,
  arXiv:1406.6307 (2014).
* M. Bright and D. Loughran, Brauer–Manin obstruction for Erdős–Straus surfaces,
  *Bull. LMS* 52 (2020).
* D. Eppstein, Ten algorithms for Egyptian fractions, *Mathematica in Education and Research* 4
  (1995), 5–15.
* R. L. Graham, Paul Erdős and Egyptian fractions, in *Erdős Centennial*, Bolyai Soc. Math. Stud.
  25 (2013), 289–309.
* R. C. Vaughan, On a problem of Erdős, Straus and Schinzel, *Mathematika* 17 (1970), 193–198.
* K. Yamamoto, On the Diophantine equation 4/n = 1/x + 1/y + 1/z, *Mem. Fac. Sci. Kyushu Univ.
  Ser. A* 19 (1965), 37–47.
