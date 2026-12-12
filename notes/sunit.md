# One P residue and the split S-unit equation (Brief 34)

Branch `delegate/sunit`. Background: `notes/p-residues.md` (Brief 27) and `notes/hard-primes.md`
(Brief 22), both on research-notes. Labels: **[paper]**, **[computed]** (exhaustive within proved bounds),
**[computed, bounded]**, **[heuristic]**. Nothing here proves the conjecture or a new case of it.

## 0. Answer, in short

- **Point.** ℓ = 23, s = 19, x = η(65; {7, 23}): 65 at 7 and at 23, 1 at every other prime. This is the
  ℓ = 23 point of Brief 27 with the smallest τ.
- **Not decided.** The residue stays in P. I found no witness, and I could not prove that none exists.
  Neither (a) nor (b) of the brief closes the split case. §4 says exactly why and what is missing.
- **What is new.**
  1. **Strip lemma [paper].** Fix the T-part A on one side of the witness. Then every variable of the
     split equation is bounded explicitly in terms of A and τ, *with the other T-part B unbounded*. So for
     each fixed A the question is a finite computation at **all levels in B**. The proof is elementary
     (positivity, as in Brief 22's (★)).
  2. **Strips for x [computed].** x lies in no reduced witness class whose 7-part is ≤ 7⁵ = 16807
     (any 23-part), nor in one whose 23-part is ≤ 23³ = 12167 (any 7-part). Brief 27 had both T-parts
     ≤ 10⁷. What is left open is the region where **both** parts are large: 7-part ≥ 7⁶ and 23-part ≥ 23⁴,
     with max(7-part, 23-part) > 10⁷.
  3. **Identities [paper].** In the split case the two cofactors satisfy congruences that fix them modulo
     A·B·K, and they give a quadratic relation (E) in (A, B). (E) explains the obstacle: it is a quadratic
     S-unit equation only after four further integer parameters are fixed, and nothing bounds them.
- **Transfer to ξ₅ (types B, ad):** the strip lemma does not transfer: those types have one special prime,
  so there is no second part to fix, and their identity (B3) is a conic, not (★)-shaped. What transfers
  is the diagnosis (§5).

## 1. The equation

Witness classes as in hard-primes §1: Type II n ≡ −e (mod 4ab), Type I ne ≡ −1 (mod 4ab), with e | a + b.
By p-residues §2 we may take gcd(a, b) = 1. Write a = A a₁, b = B b₁ with A, B the {7, 23}-parts. In
the **split case** A, B > 1, so one is a power of 7 and the other a power of 23. Both types force
e = 4k a₁b₁ − 1 (x = 1 at 2 and at the primes of a₁b₁). With c e = a + b and K = 4kc:

  (K a₁ − B)(K b₁ − A) = AB + Kc, both factors ≥ 1,                                         (1)

and the T-condition AB | τ + e (II) or AB | τe + 1 (I), with τ = 65.

## 2. The strip lemma [paper]

Fix A (a power of q_a, or A = 1) and let B be a power of the other prime q_b. Type II: e ≡ −τ (mod B) and
c e ≡ A a₁ (mod B) give A a₁ + τc = μB with μ ≥ 1. Multiplying c e = A a₁ + B b₁ by μ and substituting
μ B b₁ = b₁(A a₁ + τc):

  (★_A)  4μk·a₁b₁c = A(λ_a b₁ + μ)·a₁ + (λ_c b₁ + μ)·c,

with (λ_a, λ_c) = (1, τ) for Type II. Type I (τe ≡ −1 mod B gives τA a₁ + c = μB) gives the same with
(λ_a, λ_c) = (τ, 1). B no longer appears: B = (A a₁ + τc)/μ (II) or (τA a₁ + c)/μ (I). For A = 1 this
is exactly Brief 22's (★) with Z = B.

**Lemma.** Put σ = Aλ_a + λ_c, ρ = A + 1, m = min(a₁, c). Every positive solution of (★_A) satisfies

  4km ≤ σ/μ + ρ/b₁,                                                                         (2)

and lies in one of three regions, each with finitely many solutions, all listed by the parametrisations
below:

- **X** (2μ > σ): then 2k·m·b₁ < ρ. For fixed (k, b₁, m), μ is given by a divisor:
  - if a₁ = m, put G = 4kmb₁ − 1 and H = Gc − Am. Then H | b₁Am(λ_a G + λ_c), H ≡ −Am (mod G), and
    μ = (b₁λ_c + b₁Am(λ_aG + λ_c)/H)/G;
  - if c = m, put G = 4kb₁m − A ≥ 1 and H = Ga₁ − m. Then H | b₁m(λ_cG + Aλ_a), H ≡ −m (mod G), and
    μ = (b₁Aλ_a + b₁m(λ_cG + Aλ_a)/H)/G.
- **Y** (2μ ≤ σ, 2b₁ > ρ): then 2μkm < σ. For fixed (k, μ, m), b₁ is given by a divisor:
  - if a₁ = m, put G = 4μkm − λ_c ≥ 1 and H = Gb₁ − μ. Then H | Amμ(G + λ_a), H ≡ −μ (mod G), and
    c = (Amλ_a + Amμ(G + λ_a)/H)/G;
  - if c = m, put G = 4μkm − Aλ_a ≥ 1 and H = Gb₁ − Aμ. Then H | mμ(G + Aλ_c), H ≡ −Aμ (mod G), and
    a₁ = (mλ_c + mμ(G + Aλ_c)/H)/G.
- **Z** (2μ ≤ σ, 2b₁ ≤ ρ): then k ≤ (σ/μ + ρ/b₁)/4, and with W = 4μkb₁, P_a = A(λ_ab₁ + μ),
  P_c = λ_cb₁ + μ we have (W a₁ − P_c)(W c − P_a) = P_aP_c with both factors ≥ 1.

*Proof.* (★_A) reads W a₁c = P_a a₁ + P_c c with W = 4μkb₁. Since a₁c = m·max(a₁, c), we get
W m ≤ P_a + P_c, which is (2) after division by μb₁. If 2μ > σ, then 4km < 2 + ρ/b₁, so
b₁(4km − 2) < ρ, and 4km − 2 ≥ 2km gives X. If 2b₁ > ρ, the same argument with the roles of the two terms
exchanged gives Y. In X and Y, solve (★_A) for the variable that is not fixed: it is a ratio whose
denominator is H, and subtracting the integer part shows that H divides the stated product; for example,
in Y with a₁ = m, c = Am(λ_a b₁ + μ)/H and cG − Amλ_a = Amμ(G + λ_a)/H. H ≥ 1 because the other side is
positive, which also forces G ≥ 1 where stated. In Z, the factorisation is (★_A) rearranged; if both
factors were negative, their product would be < P_aP_c. Each region has finitely many tuples and
each tuple finitely many divisors. ∎

**Corollary.** For each fixed A, the reduced split classes containing η(τ; {q_a, q_b}) whose q_a-part is
A form a finite, computable set, at every level in q_b. In particular B ≤ F_τ(A) for an explicit
polynomial F_τ; by symmetry A ≤ F_τ(B) as well. That is a cone, not a bounded set: the lemma alone does
not finish the problem.

**Remark (not used).** No coprimality of a₁b₁ with T is needed for the bounds. Every candidate is
re-checked as an actual witness class containing x (T-freeness of a₁, b₁, B a q_b-power, e | a + b,
the T-condition mod AB).

## 3. Computation [computed]

`scripts/analysis/sunit_strip.c` enumerates regions X, Y, Z for given τ, q_a, q_b and every
A = q_a^α, α ≤ α_max (A = 1 included, which is the one-sided case), both types.

**Checks.**
- Against `pr_split` (Brief 27, exhaustive per pair of T-parts): 59 covered points η(τ; {q, ℓ}) from
  Brief 27's sweep with τ < 150, all classes with both T-parts ≤ 600. pr_split finds 107 classes, the
  strips find the same 107: 0 misses, 0 extras.
- The worked example II(161, 1350, 1511) ∋ η(214; {5, 23}) (A = 23, B = 25) is found.
- A = 1 gives no class for x, as Brief 27's one-sided check says.

**Result for x = η(65; {7, 23}).** No class in either type:

| fixed part | range | other part | time |
|---|---|---|---|
| 7-part A | 7⁰ … 7⁵ (≤ 16807) | 23-part unbounded | 33 s to 7⁴; 7⁵ alone about 20 min (Type I) |
| 23-part A | 23⁰ … 23³ (≤ 12167) | 7-part unbounded | 2 s to 23²; 23³ alone about 17 min (Type I) |

Together with Brief 27 (both T-parts ≤ 10⁷, all k, c, a₁, b₁), a split class containing x needs
7-part ≥ 7⁶ = 117649 and 23-part ≥ 23⁴ = 279841, and max of the two > 10⁷.

## 4. Why the doubly-large case is still open

**Identities [paper].** In the split case gcd(c, AB) = gcd(k, AB) = 1 (q | c with q | A would put q in
b; q | k would give τ ≡ 1 mod q, false for τ = 65 at 7 and 23). Put D₁ = Ka₁ − B, D₂ = Kb₁ − A. Reducing
(1) and the T-condition (Type II) modulo A, B and K gives

  τD₁ ≡ −B (mod A), D₁ ≡ −Kcτ/A (mod B), D₁ ≡ −B (mod K),

and the same for D₂ with A, B exchanged (Type I: replace τ by τ⁻¹ mod AB). So **for given (A, B, k, c) and type, at most two classes exist**, and the
smaller factor is the least positive CRT residue mod ABK (it is ≤ √(AB + Kc) < ABK). With
τD₁ + B = mA and τD₂ + A = nB (m, n ≥ 1):

  (E)  m A² − (mn + 1 − τ²)·AB + n B² = −τ²·Kc.

Checked on II(161, 1350, 1511) ∋ η(214; {5, 23}): m = 29, n = 1653, both sides −183184.
If D₁ ≤ D₂ and A ≥ B, then m ≤ 5τ/3 + 1.

**(a), elementary.** Congruences: the Jacobi-symbol argument (as for G_ℓ and Parity.lean) only gives
the parity rule (both types: v₂₃(ab) odd here, since 65 is a non-residue mod 23 and a residue mod 7). It
cannot exclude an open set of classes. Size: (2) and its mirror image give only the cone of §2.
Factorisation: for fixed (m, n, k, c), (E) is a norm equation in Q(√((mn+1−τ²)² − 4mn)), but (m, n, k, c)
are not bounded (for II(161, 1350, 1511), n = 1653).

**(b), Baker.** Baker–Wüstholz/Matveev plus LLL or de Weger reduction solves equations of the form
F(A, B) = C with F a fixed binary form, C fixed, and A, B S-units. Our solution set is a union of such
equations over infinitely many (m, n, k, c), and the number of tuples compatible with a given (A, B)
grows with A, B (Kc ranges up to about (A + B)²). So (b) cannot start: no finite list of S-unit
equations is known to contain all solutions. Nothing was installed for this reason (pip, fpylll and PARI
were not needed).

**What is missing.** A bound on (m, n, k, c), or on Kc alone together with min(m, n), in terms of τ only.
With it, (E) becomes finitely many quadratic S-unit equations, and (b) applies routinely (three logs:
log 7, log 23 and the log of a unit of the quadratic field). The strip lemma bounds these parameters by
A; the missing step is to remove that dependence. The data give no sign of such a bound: in the
covered example above, n = 1653 with A, B ≈ 24.

[heuristic] For fixed (A, B, k, c) there are at most two candidates per type, and each must also
divide AB + Kc; this is Brief 27's count (about 1/(AB) per (k, c)). So the
split case is expected to have no large solutions, as Brief 27 said.

## 5. Transfer to ξ₅'s types B and ad

- The strip lemma needs two independent special parts, one of which can be frozen while the equation
  keeps the (★) shape. ξ₅ has one special prime (17): type B's (B3), 4adrs·w = (a + w)(νa + λw) + rs,
  is quadratic in (a, w) together, which is what produces its Vieta/Pell orbits. Freezing P = 17^j is
  just the level-by-level search that xi5-all-levels already does. So **the method does not transfer**.
- What transfers is the diagnosis. In all three problems (split case here, types B and ad, Brief 22's
  W × W), Baker theory needs the auxiliary integer parameters bounded first; then what remains is a
  quadratic S-unit equation that Baker plus LLL can solve. W × W has two special primes, like the split
  case, so the strip lemma should apply to it directly [heuristic, not tried].

## 6. Reproduce

```
cd scripts/analysis
gcc -O3 -march=native -o sunit_strip sunit_strip.c -lm
./sunit_strip 65 7 23 4             # 7-part <= 7^4, all types: 33 s, no HIT lines
./sunit_strip 65 7 23 5 0 5         # 7-part = 7^5 only
./sunit_strip 65 23 7 2             # 23-part <= 23^2: 2 s
./sunit_strip 65 23 7 3 0 3         # 23-part = 23^3 only
./sunit_strip 214 23 5 1            # finds II(161, 1350, 1511)
# cross-check against Brief 27: pr_split.c (prints all hits) and the 59 points with tau < 150 in
# notes/sunit-data/xc_points.txt; python3 sunit_xc.py 600 ../../notes/sunit-data/xc_points.txt  -> 107/0/0 (about 3 min; build steps in the script)
```
