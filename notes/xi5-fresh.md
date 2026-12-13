# ξ₅, types B and ad: a fresh look (Brief 41)

Branch `delegate/xi5-fresh`. Background on research-notes: `xi5-pell.md` (Brief 11), `xi5-ad.md` (21),
`sunit.md` (34). Notation as there: τ = 5 (or 7), P = 17^j, k = drs, T = 4k − τ − 1, Δ = T² − 4τ, θ± the roots
of t² − Tt + τ. Labels: **[paper]** proved here, not machine-checked; **[computed]** exhaustive within stated
bounds; **[computed, bounded]** evidence only; **[literature]** cited, not checked; **[heuristic]**.

## 0. Answer, in short

**Nothing I found looks viable for a proof that ξ₅ lies in no type-B or type-ad class.** The literature has
uniform tools for (i) the *number* of solutions per recurrence, (ii) Lucas/Lehmer sequences, and (iii)
*parametric* families whose roots are rational functions of the parameter. Our orbits fit none of them. I tested
the most promising one, (iii). It fails on the data, for a reason that looks structural:

* a unit that is polynomial in k exists only for **k ≡ 4 (mod 5)** (Richaud–Degert type). For the other k the
  regulator behaves like 0.16·√Δ (median) [computed, k ≤ 1500];
* **that residue class is almost empty of type-B data**: it has 1 of the 52 values k ≤ 120 that carry an orbit
  class, none of the 14 values k ≤ 120 with a 17-adic zero orbit, and none of the 11 solutions with 17 | P
  (k ≤ 2·10⁵, P ≤ 17¹²) [computed].

So the orbits that matter (those with a 17-adic zero) sit exactly where no algebraic parametrisation in k
exists. Types B and ad stay open beyond the computed bounds of Briefs 9, 11 and 21. Nothing here is in Lean.

## 1. Literature scouting (about 90 minutes; [literature], as read, not checked)

| method | what it gives | fit to our problem | verdict |
|---|---|---|---|
| Uniform bounds for S-unit equations and recurrences (Evertse; Schlickewei; Beukers–Schlickewei; Odjoumani–Ziegler 2021, U_n = p^x; Heintze/Ziegler-type "U_n − b^m = c has ≤ 2 solutions" over families of Lucas–Lehmer sequences) | a bound on the **number** of solutions per sequence, uniform in the sequence | we need **no** solution on infinitely many sequences; a uniform count says nothing about existence | not viable |
| Primitive divisors (Bilu–Hanrot–Voutier 2001) and the generalised Ramanujan–Nagell equation D₁x² + D₂ = λpⁿ (Bugeaud–Shorey 2001; survey arXiv 2001.09617) | complete, uniform-in-D results, **only for λ ∈ {1, 2, 4}** (Lucas/Lehmer structure) | §2 gives x² + 16dτr² = Δ·17^(2j): λ = Δ is unbounded, and P along an orbit is a general binary recurrence (fundamental element of norm −rs/e², not a unit), not a Lucas/Lehmer sequence | not viable |
| Parametric families: Thomas's cubic Thue family; Dujella's parametric simultaneous Pell systems (congruence method + Bennett + Baker); Ostafe–Shparlinski 2021 (Skolem problem for parametric families, roots rational in the parameter); Lombardo 2022 (a Thue family by Skolem's method) | all specialisations at once, outside a bounded set of parameters | needs characteristic roots that are rational functions of k. True only for k ≡ 4 (mod 5): ε = (T/5)θ − 1 [paper, §2] | **most promising; tested in §3; fails** |
| p-adic Skolem/Chabauty (Skolem; Bacik–Ouaknine–Purser–Worrell 2025, p-adic Skolem) | the p-adic zeros of **one** recurrence | per orbit only. Uniformity would need finitely many 17-adic analytic families. The 17-adic zero point is uniform (A/W = −τ, W² = −1/(4τd), depends on d only), but the automorph varies with k non-algebraically (§3.1) | not viable |
| Integral points on conic bundles, integral Brauer–Manin (Colliot-Thélène–Xu; Harpaz 2015; Châtelet-surface results) | Hasse principle / obstructions for a **fixed** variety | P = 17^j is not a fixed variety. The odd-j relaxation P = 17y² is one, but no local obstruction exists (transfer prime 7909457; 17²⁰·N′ results), and the relaxation test is uninformative at feasible sizes (§3.3) | not viable as stated |
| Sieve over orbit invariants | density statements | gives the heuristic "expected number of 17-power hits is finite and tiny" (xi5-pell §6), never emptiness | not viable for a proof |

## 2. The equations for type B [paper; identities checked on 417 solutions, computed]

From Lemma 3.1 of xi5-pell: type B with centre τ at P ⇔ A, W, d, r, s ≥ 1 with
A² − TAW + τW² = −rs, k = drs, r | A + W, s | A + τW, P = (A + τW)/s. Substituting A = sP − τW and solving
for W:

  **Z² = Δ·P² − 16dτr²**, Z = 8dτrW − (4k + τ − 1)P, equivalently **(TP)² − Z² = 4τ(P² + 4dr²)**.

So x² + 16dτr² = ΔP² with P = 17^j: a Ramanujan–Nagell-shaped equation. Δ and r vary with the orbit, and
that is where every uniform theorem above stops.

**The polynomial subfamily.** If k ≡ 4 (mod 5), then T = 4k − 6 ≡ 0 (mod 10), and
ε = (T/5)θ − 1 ∈ Z[θ] has norm 5(T/5)² − T(T/5) + 1 = 1. So ε is a unit of size ≈ T²/5, polynomial in
m = (k − 4)/5. (It is x + y√Δ with x = (T² − 10)/10, y = T/10, the standard degree-2 polynomial Pell
solution.) On this subfamily every orbit is (A₀(m), W₀(m))·Bⁿ with B polynomial in m. That is the setting of
Thomas/Dujella/Ostafe–Shparlinski: P_n(m) = 17^j would be a two-parameter exponential equation with
polynomial data. For other k no such ε exists (T² − 20 is of Richaud–Degert type iff 20 | 4T, i.e. 5 | T).

## 3. Experiments

### 3.1 Regulators [computed, k ≤ 1500, τ = 5; `xi5_fresh_reg.py 5 4 1500`]

log ε_k of the order Z[θ_k], from the continued-fraction period of θ:

| statistic | min | 10% | 25% | median | 75% | 90% | max |
|---|---|---|---|---|---|---|---|
| log ε / log Δ | 0.66 | 0.90 | 4.96 | 19.9 | 56.6 | 110 | 428 |
| log ε / √Δ | 0.003 | 0.005 | 0.047 | 0.157 | 0.381 | 0.592 | 1.38 |

323 of the 1497 k have log ε ≤ 3 log Δ. 300 of those are k ≡ 4 (mod 5): that is the whole residue class. So
outside k ≡ 4 (mod 5) the unit is "random" and exponentially large in √Δ, and no algebraic family in k carries
the orbits.

### 3.2 Where the dangerous orbits are [computed]

* Orbit classes (`xi_borbits.py 17 5 4 120 30`, research-notes): k with at least one class, by k mod 5
  (0, 1, 2, 3, 4): 10, 12, 14, 15, **1**. k with a 17-adic zero orbit: 18, 21, 28, 30, 45, 72, 80, 95, 96,
  98, 112, 116, 117, 120, none ≡ 4. Weighted by the number of zero classes: 32, 26, 32, 8, **0**.
* All solutions with P ≤ 17¹², k ≤ 2·10⁵ (`ALLSOL=1 xi_bconv 17 5 4 200000 12`, 417 solutions): k mod 5
  counts 124, 91, 99, 79, **24**. The 11 with 17 | P have k = 18, 21, 28, 30, 45, 120, 120, 420, 420, 522, 2961,
  **none ≡ 4 (mod 5)**.

So the parametric method can only reach a class that carries no 17-adic zero orbit at all in these ranges. That
class is already harmless: it is covered by the bounded-orbit argument of xi5-pell §5 wherever that was run.
The test answers "can it work?" with no.

### 3.3 Relaxing 17^j to 17·y² [computed, bounded; uninformative]

For odd j (forced by xi5-pell §1.2), P = 17·(17^((j−1)/2))². The same genus computation works for P = 17y² when
gcd(y, d) = 1, so "P = 17y², y arbitrary" is a fixed-variety relaxation, and the place where a Brauer–Manin
argument could live. `xi5_fresh_qsq.c` (xi_bconv with a QSQ mode) lists every type-B solution with k ≤ 5·10⁷
and P ≤ 1.53·10⁸ of the form q·y² (y ≥ 2, q ∤ y), for the 20 primes q < 200 with (5/q) = −1. There are none,
for q = 17 or any other q. There are only 153 solutions in that range, and the expected count of q·y² values
among them is about 0.03. So the test cannot separate 17 from the other primes at any feasible size: the
solution set is too thin (a union of sparse orbits) for relaxation experiments.

## 4. Type ad

xi5-ad §1 (Brief 21) puts type ad in the same shape: D(τt² − Btu + τu²) = −kW with k = 4d₁s², B = 17k − 2τ.
Its binary form is ramified at 17, and its orbits also vary with the unbounded invariants (d₁, s). The same
diagnosis applies. The parametric route would need units polynomial in (d₁, s), and I did not find a subfamily
that carries the 17-adic zero orbits. I did not run a separate experiment for ad in the time box.

## 5. What would be needed

A proof has to use that P is *exactly* a power of 17 on infinitely many orbits whose units are not
algebraic in the orbit invariant. I know of no theorem of that kind. Two directions remain, both research-level
and outside a 90-minute brief:

1. An archimedean statement for all orbits at once. For example, a lower bound for |P_n − 17^j| on the first
   period of each θ_k that is uniform in k. That would be a uniform version of Legendre/Baker for the
   convergents of the family θ_k = (T + √(T² − 4τ))/2.
2. A reason specific to 17. The transfer prime 7909457 shows it is not in 17 mod 280. The only remaining
   candidates are the size of 17 and higher power residues.

Neither is suggested by the experiments. The status in claude/STATUS.md stands: B and ad are excluded only
computationally (B: v₁₇ ≤ 13, and drs ≤ 10⁸ to level 22; ad: v₁₇(4a²d) ≤ 18 and the (d₁, s) box).

## 6. How to check

```
git fetch origin research-notes delegate/xi5-fresh
git show origin/research-notes:scripts/analysis/xi_bconv.c > xi_bconv.c
git show origin/research-notes:scripts/analysis/xi_borbits.py > xi_borbits.py
gcc -O2 -o xbc xi_bconv.c -lm
ALLSOL=1 ./xbc 17 5 4 200000 12 > sol5.txt                       # 0.1 s, 417 solutions
python3 scripts/analysis/xi5_fresh_checks.py sol5.txt             # §2 identities, §3.2 mod-5 counts
python3 scripts/analysis/xi5_fresh_reg.py 5 4 1500                # §3.1 (under 1 s)
python3 xi_borbits.py 17 5 4 120 30                               # §3.2 orbit classes (about 1 min; needs gmpy2, sympy)
gcc -O2 -o xqsq scripts/analysis/xi5_fresh_qsq.c -lm
QSQ=1 PMAX=153000000 ./xqsq 2 5 4 50000000 1                     # §3.3 (11 s): solutions=153, hits=0
```

