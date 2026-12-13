# Why only non-residues are exceptional (Brief 55)

Labels: **Lean**, **paper**, **computed**, **computed-bounded**, **heuristic**.
Lean files: `optimality/Xi5/NonRes.lean` and `optimality/Xi5/NonResWitness.lean` on branch
`delegate/nonres` (from main). Standard axioms only, no `sorry`.

## The statement

Brief 46 (`notes/zlists.md`) observed in all 1,684 cases with τ ≤ 200: if an odd prime ℓ ∤ τ has a
power ℓ^t in the Z-list of

  (★) 4μk·abc = μa + μc + ab + τbc,  a, b, c, k, μ ≥ 1,  a + τc = μZ,

then τ is a quadratic non-residue mod ℓ. **This holds for every τ** [Lean, `star_nonres`]:

> **Theorem.** Let ℓ be an odd prime and t ≥ 1. If (★) has a solution with Z = ℓ^t, then t is odd
> and (τ/ℓ) = −1. In particular ℓ ∤ τ.

So the Z-list of τ contains no power of an odd prime dividing τ, no even power ℓ^{2s} of an odd
prime, and no power of an odd prime ℓ with (τ/ℓ) = +1. The data agree [computed: all 8,318 listed
solutions for τ ≤ 200; 1,684 odd prime powers ℓ^t with ℓ ∤ τ, all with t odd and τ a non-residue;
none with ℓ | τ].

## Proof [paper; Lean]

**Step 0.** Since a + τc = μZ, the right side of (★) is μa + μc + bμZ; divide by μ:

  4kabc = a + c + bZ.  (1)

Put e = 4kab − 1 and f = 4kbc − 1. Then (1) says

  c·e = a + bZ,  a·f = c + bZ,  (2)

and e ≡ −1 (mod 4ab), f ≡ −1 (mod 4bc); in particular e, f ≡ 3 (mod 4).

**Step 1 (a lemma on Jacobi symbols).** If x ≥ 1 and 4x | e + 1, then J(x | e) = 1.
Write x = 2^s y with y odd. Since e ≡ 3 (mod 4), reciprocity gives J(y | e) = J(e | y) if y ≡ 1 (mod 4) and −J(e | y) if
y ≡ 3 (mod 4); and J(e | y) = J(−1 | y) because e ≡ −1 (mod y). Either way J(y | e) = 1. If s ≥ 1 then 8 | e + 1, so e ≡ 7 (mod 8)
and J(2 | e) = 1. (`jacobi_of_dvd_succ`.)

**Step 2 (J(Z | e) = −1 for every Z in the Z-list).** By (2), bZ ≡ −a (mod e). By Step 1,
J(a | e) = J(b | e) = 1, and J(−1 | e) = −1 since e ≡ 3 (mod 4). So

  J(Z | e) = J(b | e)·J(Z | e) = J(−a | e) = −1.

This holds for every solution of (★), whatever Z is (`star_jacobi_Z`, `jacobi_Z_core`).

**Step 3 (Z = ℓ^t).** Then J(ℓ | e)^t = −1, so J(ℓ | e) = −1 and t is odd. Reciprocity with
e ≡ 3 (mod 4) gives J(e | ℓ) = −J(−1 | ℓ), i.e. J(−e | ℓ) = −1. The same with f: J(−f | ℓ) = −1.
(`jacobi_neg_of_pow`.)

**Step 4 (from e to τ).** From (2) and a + τc = μZ:

  c(e + τ) = (μ + b)Z,  a(τf + 1) = (μ + τb)Z.  (3)

* If ℓ^t ∤ c: by (3), ℓ | e + τ, so −e ≡ τ (mod ℓ) and J(τ | ℓ) = J(−e | ℓ) = −1.
* If ℓ^t ∤ a: by (3), ℓ | τf + 1, so J(τ | ℓ)·J(f | ℓ) = J(−1 | ℓ); with J(−f | ℓ) = −1 this gives
  J(τ | ℓ) = −1.
* If ℓ^t divides both a = ℓ^t a′ and c = ℓ^t c′: (1) becomes 4kbℓ^t a′c′ = a′ + c′ + b, impossible
  because ℓ^t ≥ 3 makes the left side at least 12·kb·a′c′ > a′ + c′ + b.

Nothing here uses ℓ ∤ τ: the conclusion J(τ | ℓ) = −1 forces it. ∎

The identity (4kab − 1)(4kbc − 1) = 4kb²Z + 1 noted in Brief 46 is e·f = 4kb²Z + 1; it is
consistent with the above (J(−e | ℓ)·J(−f | ℓ) = J(ef | ℓ) = 1) but carries no quadratic
information alone. The information is in Step 2: e ≡ −1 modulo every part of 4ab, which makes
every J(· | e) of a divisor of 4ab trivial; this is the same mechanism as the classical proof that
the classes −e mod 4ab (e | a + b) contain no squares.

## Consequences

**1. Squares are hard at every odd prime ℓ ∤ τ, for every square τ [Lean].**
`star_false_of_sq` is exactly the hypothesis `hstar` of `abL_shape` (TwoHard, any τ) when τ is a
square mod ℓ. Fed through `abL_mem_false_of` (ThreeFiveHard), it gives

* `sq_not_in_abL`, `sq_inv_not_in_abL`: for every τ, every odd prime ℓ ∤ τ with τ a square mod ℓ,
  ξ_ℓ(τ) and ξ_ℓ(τ⁻¹) lie in no type-ab family class (II1; I4; I2 with ℓ ∤ f), any modulus;
* `sq_not_in_witness`, `sq_inv_not_in_witness`: no witness passes `witOK` on the class of a
  number agreeing with ξ_ℓ(τ) (resp. ξ_ℓ(τ⁻¹)) mod M;
* `square_not_in_witness`: τ = s², every odd prime ℓ ∤ s.

This is the Lean form of Brief 46's "hard at every ℓ ∤ 2τ ⇐ τ square", for all squares (Brief 39
had it for τ = 1, 4, 9 only). It is not new mathematics: when τ is a residue mod ℓ, ξ_ℓ(τ) is a
square of a unit, and the classical square obstruction (`Optimality/Squares.lean`, Limit.lean)
already rules out such points for polynomially solvable classes. What is new is that the (★) route
of Briefs 32/36/39 reaches it with no bound on the solutions of (★) and no `decide`.

**2. The direction "τ non-square ⇒ some exceptional prime" is still computed only** (τ ≤ 200,
Brief 46). The theorem gives E(τ) ⊆ {2} ∪ {ℓ : (τ/ℓ) = −1}, so "hard at every ℓ ∤ 2τ ⇔ τ square"
is now: ⇐ proved for every τ [Lean]; ⇒ computed for τ ≤ 200. (For τ ≡ 3 mod 4 the family
Z = (τ² + 6τ + 1)/4 of Brief 46 gives an exceptional prime whenever that number is prime.)

**3. What it does for Brief 45** (every τ hard at all large ℓ).
* Half the primes are done with no bound: for ℓ odd with (τ/ℓ) = +1, `sq_not_in_witness` and
  `sq_inv_not_in_witness` already give NoWitnessAt / NoWitnessAtInv. Brief 45's general
  `star_bounds` is needed only for non-residue primes ℓ.
* Even powers never occur, so a Z-list check need only test odd powers of non-residue primes.
* It does not remove the need for the bound: for (τ/ℓ) = −1 one still has to show ℓ^t is not in the
  (finite) Z-list, i.e. ℓ > max Z(τ).
* Brief 37's corollary (infinitely many primes p ≡ τ mod ℓ with no witness of modulus ≤ X) is
  stated from `NoWitnessAt`; with this result it applies to every τ at every odd residue prime
  ℓ ∤ τ once someone wires `sq_not_in_witness` into that statement (not done here).

## Not done / open

* [open] The shapes for square τ seen in Brief 46 (even squares: empty Z-list; odd squares: every
  Z ≡ 2 mod 4). Step 2 gives J(Z | 4kab − 1) = −1 for every Z, and if gcd(c, Z) = 1 with Z odd,
  e ≡ −τ (mod Z) and reciprocity give J(τ | Z) = −1, impossible for τ a square prime to Z. So for a
  square τ an odd Z needs gcd(c, Z) > 1 or gcd(τ, Z) > 1; that is not yet a proof of the shapes.
* [open] The converse (every non-square τ has an exceptional prime) beyond τ ≤ 200.
* Not wired into `PtsToPrimes` (Brief 37 corollary for residue primes).
