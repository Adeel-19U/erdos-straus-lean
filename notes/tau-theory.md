# The τ-theory: which points ξ_ℓ(τ) lie in a witness class (Brief 84)

Internal write-up for Adeel; not for publication. It collects Briefs 17, 32–81 (hard side) in one place.
Nothing new is proved here. Labels: **Lean** (on main = `fa8114f`, standard axioms, checked by CI);
**Lean, merging (N)** (on Brief N's branch, own CI passed, in the merge queue, not on main);
**Lean, combined** (follows from the named Lean theorems in a line or two, but no single theorem states it);
**paper**; **computed**; **computed-bounded**. Every Lean name below was checked to exist, with the
statement quoted, on main `fa8114f` (or on the named branch head: 79 `fb676d6`, 74 `0566996`, 81 `94623cc`).
Files are under `optimality/Xi5/` unless said otherwise.

Everything here is about the **covering method** (the size of Type I/II witnesses). Nothing says that any
n fails to have a solution; ES is untouched.

---

## 1. Definitions

**Witnesses** (`ErdosStraus/Congruence.lean`). A witness is w = (2, a, b, e) (Type II) or (1, a, b, c)
(Type I). `witOK r M w` holds iff the parameters are positive, the witness's modulus (4ab, resp. 4abc)
divides M, and for Type II: e ∣ a + b and r ≡ −e (mod 4ab); for Type I: 4abc ∣ r(a + b) + c. A *witness
class* is the class mod M on which some w passes. `witOK_sound`: passing gives ES(n).

**The points.** For a prime ℓ and τ ≥ 1, ξ_ℓ(τ) is the profinite point that is τ at ℓ and 1 at every other
prime; ξ_ℓ(τ⁻¹) likewise with τ⁻¹. In Lean the point is only used through agreement modulo M
(`TwoHard.lean`):

    AgreesL ℓ τ M n    :=  n ≡ τ  (mod ℓ^{v_ℓ(M)})  ∧  n ≡ 1 (mod M / ℓ^{v_ℓ(M)})
    AgreesInvL ℓ τ M n :=  τn ≡ 1 (mod ℓ^{v_ℓ(M)})  ∧  n ≡ 1 (mod M / ℓ^{v_ℓ(M)})

**Hard / covered** (`PtsToPrimes.lean`).

    NoWitnessAt ℓ τ    :=  ∀ M n, 0 < M → AgreesL ℓ τ M n → ∀ w, witOK (n % M) M w = false

("τ is hard at ℓ"; `NoWitnessAtInv` for ξ_ℓ(τ⁻¹)). Its negation, "covered", means *one* witness at
*one* modulus contains the point. Throughout, ℓ ∤ τ (for ℓ ∣ τ the point is not a unit; not studied).

**(★) and Z-lists.** For τ ≥ 1, the equation in positive integers μ, k, a, b, c:

    (★)  4μk·abc = μa + μc + ab + τbc,   a + τc = Z·μ.

`StarZ τ Z` (`ZLists.lean`) = `StarZL τ Z` (`NonSq.lean`, same body) says Z is such a value. The
**Z-list** of τ is {Z : StarZ τ Z} (finite: Z ≤ τ(4τ + 1)). `StarFree τ ℓ` (`SharpBound.lean`) says no
solution has Z a power ℓ^t with ℓ ∣ Z. The **exceptional primes** E(τ) (`zExc τ` for τ ≤ 100) are: 2, the
primes dividing τ, and the primes with some ℓ^t (t ≥ 1) in the Z-list.

**Lemma 1** (`starZL_iff`, Lean): `StarZL τ Z` ⟺ ∃ a, c, d ≥ 1 with d ∣ a + c, Z ∣ a + τc, 4ac ∣ Z + d.
So "Z in the Z-list" is a Type-II-like divisor condition, and it depends only on τ mod Z. In particular
"ℓ itself is in the Z-list" depends only on τ mod ℓ (Brief 68's sets E(ℓ) ⊂ (ℤ/ℓ)^×, closed under
x ↦ 1/x since Lemma 1 is symmetric in a, c; paper).

## 2. The method in three steps

1. **Witness ⇒ (★).** A witness class through ξ_ℓ(τ) is a type-ab family class II1 or I4
   (`no_witness_of_II1_I4`), and `abL_shape` (any τ, prime ℓ ∤ 4τ) turns such a class into a solution of
   (★) with Z = ℓ^t, ℓ ∣ Z. Packaged: `hard_of_starFree` (ℓ prime, ℓ ∤ 4, ℓ ∤ τ, `StarFree τ ℓ` ⇒
   `NoWitnessAt ℓ τ ∧ NoWitnessAtInv ℓ τ`). **Lean.**
2. **(★) ⇒ witness.** `star_covered`: a solution with Z = ℓ^t, t ≥ 1, **and ℓ ∤ 4abc** gives
   ¬`NoWitnessAt ℓ τ` and ¬`NoWitnessAtInv ℓ τ`, by the explicit witnesses
   II (a, ℓ^t·b, 4abk − 1) at modulus 4a·ℓ^t·b (`star_witOK`) and I (a, ℓ^t·b, c) at modulus 4a·ℓ^t·b·c
   (`star_witOK_inv`). **Lean.** The ℓ-part of the modulus is ℓ^t, so the same witness covers every τ′ ≡ τ
   (mod ℓ^t) (paper, immediate from `star_witOK`'s hypotheses, which see τ only through ℓ^t ∣ a + τc).
3. **Points ⇒ primes.** `infinite_primes_no_small_witness` (ℓ prime, ℓ ∤ τ, Q > 0, ℓ ∤ Q,
   `NoWitnessAt ℓ τ`, any X): infinitely many primes p ≡ τ (mod ℓ), p ≡ 1 (mod Q) have no witness at any
   modulus M ≤ X; `_inv` for τp ≡ 1 (mod ℓ). **Lean.** (Dirichlet modulo ℓ·Q·X!.) These primes may well
   have larger witnesses (`ES_prime_iff_witness`).

Step 2's side condition ℓ ∤ 4abc is the only gap between 1 and 2; Brief 79 closes it (§3.1).

## 3. Main theorems

### 3.1 Exceptional = covered (the central statement)

| Statement | Lean name, hypotheses | Label |
|---|---|---|
| Every solution of (★) at ℓ^t has ℓ ∤ 4abc | `star_coprime`: ℓ prime, ℓ ≠ 2, ℓ ∤ τ, t ≥ 1, a, b, c, k, μ > 0, (★), a + τc = ℓ^t·μ ⇒ ¬ ℓ ∣ 4abc | Lean, merging (79) |
| Exceptional ⇒ covered | `covered_of_not_starFree`: ℓ prime, ℓ ≠ 2, ℓ ∤ τ, ¬`StarFree τ ℓ` ⇒ ¬`NoWitnessAt ℓ τ` ∧ ¬`NoWitnessAtInv ℓ τ` | Lean, merging (79) |
| **Hard ⟺ star-free** | `noWitnessAt_iff_starFree`, `noWitnessAtInv_iff_starFree`: ℓ prime, ℓ ≠ 2, ℓ ∤ τ ⇒ (`NoWitnessAt ℓ τ` ↔ `StarFree τ ℓ`), same for the inverse | Lean, merging (79) |

So for **every τ ≥ 1 and every odd prime ℓ ∤ τ**: ξ_ℓ(τ) lies in a witness class ⟺ ξ_ℓ(τ⁻¹) does ⟺ some
ℓ^t is in the Z-list of τ, and then one explicit witness does it. On main alone (without 79) one has
"⇐" from `hard_of_starFree` and "⇒" for solutions with ℓ ∤ 4abc (`star_covered`).

Proof of `star_coprime` (paper, as formalised): if ℓ ∣ c then ℓ ∣ a, and (μ, kℓ, a/ℓ, b, c/ℓ) solves (★)
at ℓ^{t−1} (`star_descend`); impossible for t = 1 by size, and for t ≥ 2 `star_nonres` would make both t
and t − 1 odd. If ℓ ∣ b then τ ≡ 1 (mod ℓ), a residue, against `star_nonres`.

### 3.2 Only non-residues, and only small primes, can be exceptional

| Statement | Lean name, hypotheses | Label |
|---|---|---|
| Z = ℓ^t ⇒ t odd and (τ/ℓ) = −1 | `star_nonres`: ℓ prime, ℓ ≠ 2, t ≥ 1, a, b, c, k, μ > 0, (★), a + τc = ℓ^t·μ ⇒ `Odd t ∧ J(τ \| ℓ) = −1` | Lean |
| Z ≤ τ(4τ + 1) | `star_Z_le` (any solution) | Lean |
| Sharp: 4Z ≤ (τ + 1)(3τ + 1) | `star_Z_sharp` (any solution); attained for τ = 4s − 1 by (μ, k, a, b, c) = (1, 1, s, 2, 3s), `star_sharp_attained` (s ≥ 1) | Lean |
| τ ≢ 3 (mod 4): 4Z ≤ (τ + 2)(2τ + 1) | `star_sharp_ne3` (τ % 4 ≠ 3), attained for τ = 4s − 2: `star_sharp_ne3_attained` | Lean |
| Prime-power values: Z odd, gcd(a, Z) = 1 ⇒ 4Z ≤ τ² + 6τ + 1 | `star_exc_bound` (τ ≥ 3); attained for τ = 4s − 1 by (1, 1, s, 2s + 1, s + 1), Z = 4s² + τ odd, gcd(s, Z) = 1: `star_exc_attained` | Lean |
| Hard at every large prime | `tau_hard_large` (τ ≥ 1, ℓ prime, τ(4τ + 1) < ℓ); `tau_hard_sharp` (τ ≥ 1, (τ + 1)(3τ + 1) < 4ℓ); `tau_hard_exc` (τ ≥ 3, τ² + 6τ + 1 < 4ℓ); all give `NoWitnessAt ℓ τ ∧ NoWitnessAtInv ℓ τ`; primes: `tau_infinite_primes_no_small_witness` (+ `'`, `_modulus`, `inv_`, `_sharp`, `_exc`) | Lean |
| The exceptional bound is attained when τ ≡ 3 (mod 4) and (τ² + 6τ + 1)/4 =: ℓ is prime (τ = 3, 7, 11, 15 → ℓ = 7, 23, 47, 79): ξ_ℓ(τ) is covered | `star_exc_attained` + `star_covered` (ℓ = 4s² + 4s − 1 > 2s + 1 = b, so ℓ ∤ 4abc) | Lean, combined |

Together, for τ ≥ 3 (Lean, combined: contrapositives of `hard_of_starFree`, `tau_hard_exc`, then
`star_nonres`): **if ξ_ℓ(τ) is covered at an odd prime ℓ ∤ τ, then 4ℓ ≤ τ² + 6τ + 1 and (τ/ℓ) = −1.** With 79
the covered primes are exactly the exceptional ones, so E(τ) ∖ {2, ℓ ∣ τ} ⊆ {ℓ ≤ (τ² + 6τ + 1)/4 : (τ/ℓ) = −1}.
(For τ = 1, 2 the general bound `tau_hard_sharp` applies; τ = 2 really has Z = 5 > (4 + 12 + 1)/4.)

### 3.3 Squares and non-squares

| Statement | Lean name, hypotheses | Label |
|---|---|---|
| τ a non-zero square mod an odd prime ℓ ⇒ hard at ℓ (both points) | `sq_not_in_witness`, `sq_inv_not_in_witness` ([Fact ℓ.Prime], ℓ ≠ 2, ℓ ∤ τ, `IsSquare (τ : ZMod ℓ)`, any M > 0, n agreeing, any w ⇒ `witOK … = false`); `square_hard_odd` (ℓ prime, ℓ ≠ 2, ℓ ∤ τ, s·s ≡ τ (mod ℓ) ⇒ both `NoWitnessAt`), proved via Hensel + the square obstruction | Lean |
| An integer square τ = s² is hard at every prime ℓ ∤ τ (odd ℓ by the row above; ℓ = 2 since odd squares are ≡ 1 (mod 8), `two_iff`) | `square_not_in_witness`, `square_hard_odd`, `two_iff` | Lean, combined |
| Class A non-squares have a covered exceptional prime: τ ≡ 2, 3 (mod 4), 5 (mod 8), 8, 12 (mod 16) ⇒ ∃ ℓ, `ExcCovered τ ℓ` (ℓ odd prime, ℓ ≤ 2τ + 1, ℓ ∤ τ, `StarZL τ ℓ`, ¬`StarFree τ ℓ`, ¬`NoWitnessAt ℓ τ`, ¬`NoWitnessAtInv ℓ τ`) | `nonsq_classA` (Brief 64's Theorem 2, 3/4 of all τ) | Lean |
| Class B (`ClassB τ` := τ ≡ 1 (8), 4 (16), 0 (16)) with τ ≡ 2 (3), or τ ≡ 3, 5, 6 (7), or τ ≡ 7, 11, 13, 14 (15), or τ ≡ 20 (32) ⇒ ∃ ℓ ≤ τ + 15 with `ExcCov τ ℓ` (= `ExcCovered` without ℓ ≤ 2τ + 1) | `cor5_classB` (Brief 68's Corollary 5, 11/15 of class B) | Lean, merging (74) |
| Theorem 4, all eleven full residues r = p/q ∈ {1, 2, ½, 4, ¼, 3, ⅓, 7, 1/7, 15, 1/15}: m ∣ qτ + p in the matching non-residue classes (`Thm4Hyp τ m`) ⇒ some prime ℓ ∣ m has `ExcCov τ ℓ`; Lemma A (`lemmaA`) | `theorem4`, `lemmaA`, `full_*` | Lean, merging (74) |
| The same with Jacobi symbols: `Thm4HypJ τ m` (m odd, m ∣ qτ + p, (−pq/m) = −1); class B with (τ/3), (τ/7) or (τ/15) = −1, or τ ≡ 20 (32) | `theorem4_jacobi`, `cor5_classB_jacobi`, `nonsq_classA_jacobi`; equivalences `thm4HypJ_iff`, `cor5_hyp_iff` | Lean, merging (81) |

Picture (paper/computed): **τ is hard at every prime ℓ ∤ τ ⟺ τ is a square.** "⇐" is Lean (combined).
"⇒" is Lean for class A (3/4 of τ), Lean, merging for 11/15 of class B, about 89% of class B by Theorem 4
(computed, τ ≤ 10⁶), computed-bounded for every τ ≤ 10⁸ (Brief 64), and for almost all τ by a large sieve
(paper sketch, Brief 64: exceptions O_A(x/(log x)^A)). The elementary argument misses about 2.7% of τ
(computed density), and that residue contains every square, so no congruence condition can close it
(Brief 68).

### 3.4 ℓ = 2 and ℓ = 3, exactly (`SmallPrimes.lean`)

| Statement | Lean name, hypotheses | Label |
|---|---|---|
| ℓ = 3: for 3 ∤ τ, hard at 3 ⟺ τ ≡ 1 (mod 3) | `three_iff`, `three_inv_iff` (τ % 3 ≠ 0) | Lean |
| ℓ = 2: for odd τ, hard at 2 ⟺ τ ≡ 1 (mod 8) | `two_iff`, `two_inv_iff` (τ % 2 = 1) | Lean |
| covering witnesses (2, 1, 6, 7) mod 24, (2, 1, 1, 1) mod 4, (2, 1, 2, 3) mod 8; table for τ < 14 | `small_tau_two_three` | Lean |

At 2 and 3 "hard" is exactly "τ is an ℓ-adic square" (paper, one line). At 2, (★) is not used: ℓ = 2
divides 4 and `abL_shape` does not apply; at 3 both routes agree (3 is exceptional for τ ≡ 2 (mod 3), e.g.
3 is in the Z-lists of τ = 2, 5, 8, 11).

### 3.5 τ ≤ 100 exactly; τ ≤ 13 by name

| Statement | Lean name, hypotheses | Label |
|---|---|---|
| For 1 ≤ τ ≤ 100: Z-lists exact (`Z ∈ zZs τ ↔ StarZ τ Z`), exceptional lists exact (ℓ prime: `ℓ ∈ zExc τ ↔ ℓ ∣ 4τ ∨ ∃ t ≥ 1, StarZ τ (ℓ^t)`) | `zlists_zs_iff`, `zlists_exc_iff` | Lean |
| ℓ ∉ zExc τ ⇒ ℓ ∤ 4τ and hard (both points); primes corollaries | `zlists_hard`; `zlists_infinite_primes`, `zlists_inv_infinite_primes` | Lean |
| τ ≤ 13 rows (`zExc 1 = [2]`, …, `zExc 13 = [2, 5, 7, 13]`); agreement with Brief 39 | `zExc_small`; `zZs_brief39`, `zExc_brief39`; named `one_not_in_witness` … `thirteen_not_in_witness` | Lean |
| τ ≤ 13 exact at ℓ ≥ 5: for prime ℓ ≥ 5, ℓ ∤ τ, hard ⟺ (τ, ℓ) ∉ `excPairs` (26 pairs), and each of the 52 points is covered by an explicit witness (`decide +kernel`) | `hard_iff_not_exc`, `hard_inv_iff_not_exc`, `exc_covered` | Lean |
| ξ_ℓ(2) in no witness class for ℓ ≥ 7 | `two_not_in_witness` (TwoHard, Brief 32) | Lean |

With 79 the τ ≤ 100 table is also exact on the covered side at odd ℓ ∤ τ: ℓ ∈ zExc τ ⟹ covered.

## 4. How it fits together

For fixed τ, sort the primes ℓ ∤ τ:

- **ℓ = 2** (τ odd): hard ⟺ τ ≡ 1 (mod 8). **ℓ = 3**: hard ⟺ τ ≡ 1 (mod 3). Lean.
- **odd ℓ with (τ/ℓ) = 1**: hard. Lean.
- **odd ℓ with (τ/ℓ) = −1**: hard ⟺ no ℓ^t (t odd) in the Z-list of τ, and if not hard then covered by one
  explicit witness (Lean, merging 79). The Z-list is finite and computable, and every such ℓ is
  ≤ (τ² + 6τ + 1)/4 for τ ≥ 3 (Lean). So E(τ) is a finite, computable set, and **every τ has infinitely many
  hard non-residue primes** if τ is not a square (all large non-residues); each of them gives infinitely many primes p ≡ τ (mod ℓ) with
  no witness of modulus ≤ X, for every X (Lean).
- The inverse point ξ_ℓ(τ⁻¹) behaves exactly like ξ_ℓ(τ) at every prime (Lean at 2, 3 and for τ ≤ 100;
  in general via the iff of 79).

Squares are hard everywhere (Lean); non-squares have at least one covered exceptional prime in all cases
proved or computed (§3.3). The hard points are what limits any finite covering by witness classes: the
square obstruction (`not_covered_of_unit_square`, `infinite_primes_not_covered`) and the points ξ_ℓ(τ) at
non-residues ℓ outside E(τ) both leave infinitely many primes uncovered; only the first is known to be an
obstruction for *all* polynomial families (Elsholtz–Tao), see §6.

**Computed, τ ≤ 200** (Brief 46 data, `notes/zlists-data/zlists.txt`; rechecked for this note): 1,642
(τ, ℓ) pairs with ℓ in the Z-list (ℓ odd, ℓ ∤ τ); higher powers occur (ℓ³: 39 times, e.g. 27 for τ = 20;
ℓ⁵: 3 times, 243 for τ = 104, 179, 182), never an even power (as `star_nonres` requires), and **never
without ℓ itself in the list**: for τ ≤ 200 the exceptional odd primes are exactly the ℓ with ℓ in the
Z-list, so they depend only on τ mod ℓ. Every non-square τ ≤ 200 has an odd exceptional prime.
Largest exceptional ℓ ≈ τ²/4 (family Z = (τ² + 6τ + 1)/4). Lean results agree with every computed Track A
dataset (390 points, ℓ ≤ 61; Brief 47).

## 5. Paper or computed only

- Brief 68's density statements: Corollary 5 covers 11/15 of class B (paper, exact); Theorem 4 ≈ 89.4% of
  class B (computed, τ ≤ 10⁶); overall ≈ 2.7% of τ missed (computed). The eleven residues are the only
  "full" ones among p/q with p, q ≤ 100 and n, 1/n with n ≤ 3000 (computed-bounded). A no-go for one-form
  character arguments (paper). "ℓ exceptional for τ′ ⇒ for 4τ′" is false (τ′ = 7, ℓ = 11; computed).
- Brief 64: every non-square τ ≤ 10⁸ has an exceptional prime (computed-bounded); almost all by a large
  sieve (paper sketch).
- Quadratic reciprocity for the residue-class forms of Brief 74 is not formalised there; Brief 81 proves the
  equivalence with `jacobiSym` (via Mathlib's `jacobiSym.mod_right`), so merging 81 closes that gap.
- The ℓ-adic openness remark in §2 step 2 and the "ℓ-adic square" reading at 2, 3 (paper, immediate).
- Anything about τ > 100 beyond the general theorems is computed (τ ≤ 200, Brief 46).

## 6. Open

1. **Class B** (τ ≡ 1 (8), 4 (16), 0 (16), Brief 68): does every non-square τ in class B have an exceptional
   (= covered) odd prime? About 10.6% of class B is outside Theorem 4, including every square; no congruence
   condition can separate the non-squares there. Needs prime-factor information about qτ + p, or a new
   family of representations beyond Lemma A.
2. **Powers without the prime.** Is there τ with ℓ^t (t ≥ 3) in the Z-list but ℓ not (computed: none for
   τ ≤ 200)? If not, exceptionality at ℓ is a condition on τ mod ℓ alone (Brief 68's E(ℓ)).
3. **ξ₅-type points at deeper levels: witness classes vs all families.** The τ-theory is about witness
   classes (Type I/II = family classes II1, I4). A hard non-residue point (e.g. ξ₅ = ξ₁₇(5): 17 ∉ E(5) and
   (5/17) = −1) might still lie in a class of another Elsholtz–Tao family (types B, ad). Known: ξ₅, ξ₇ in no
   family class with v₁₇ ≤ 5 (`xi5_not_in_family`, `xi7_not_in_family`, Lean, Xi5 library);
   ξ₁₇(τ), τ ≤ 7, in no type-ab class at any level and no witness at any modulus (`xi_not_in_ab`,
   `no_witness_all`, Lean); types B and ad excluded to v₁₇ ≤ 13 resp. v₁₇(4a²d) ≤ 18 (computed-bounded,
   Briefs 9, 11, 21); no viable method (Brief 41). Squares are settled for all families (square
   obstruction); non-residue hard points are not, for any ℓ.
4. **Several special primes.** Points that are non-trivial at two primes (Brief 24's η, the 18 P residues,
   Briefs 27, 34, 49) are outside the one-prime theory; the P residues are excluded at all levels for
   one-sided classes (paper + computed), split classes only to T-parts 10¹² (computed-bounded).
5. **ℓ ∣ τ** is not covered by any of this.

## 7. Where to look

- Lean: `optimality/README.md`, section "The hard side" and the NonSq sections; files `TwoHard`,
  `PtsToPrimes`, `TauGeneral`, `SharpBound`, `ExcBound`, `NonRes`, `NonResWitness`, `SmallPrimes`,
  `ZLists`, `ZListsTable`, `SmallTau`, `ExcSmall`, `NonSq`; merging: `StarCoveredAll` (79), `NonSqB` (74),
  `NonSqJ` (81).
- Notes (research-notes): `zlists.md` (46), `nonres.md` (55), `sharp-bound.md` (59), `nonsq.md` (64),
  `nonsq-b.md` (68), `consistency.md` (47), `xi5-*.md`, `frontier-theory.md`, `p-residues.md`.
