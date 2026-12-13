# ξ₅ and ξ₇ in Lean (brief 8)

Branch `delegate/xi5-lean`, from main. Everything is in `optimality/Xi5/` (Mathlib project) and
`scripts/xi5/gen.py`. Build with `cd optimality && lake build Xi5` (a separate library, not a
default target, because of its build time: 68 minutes on two cores).

Labels: **[Lean]** proved in Lean, standard axioms only; **[computed]** a computation that is
not a proof; **[paper]** an argument written here, not checked in Lean.

## 1. What is proved [Lean]

ξ(u) is the profinite point that is u in Z₁₇ and 1 in Z_ℓ for every ℓ ≠ 17. The class r mod m
contains ξ(u) exactly when r ≡ u modulo the 17-part of m and r ≡ 1 modulo the rest; this is
`Agrees u m n` (`Xi5/Families.lean`). The family classes are all seven families of
Elsholtz–Tao, Prop. 1.9, as tabled in §1 of `notes/frontier-theory.md` (`Fam`, with `Fam.Mem`
and `Fam.modulus`; II1 and I4 include the conditions (e, 4ab) = 1, I2 and I3 include
(f, 4ac) = 1 and (f, 4cd) = 1, II3 includes (4ad, e) = 1, exactly as in the table).

With `maxLevel = 5` (`Xi5/Levels.lean`):

```
theorem Xi5.xi5_not_in_family (F : Fam) (hF : F.Pos)
    (hj : F.modulus.factorization 17 ≤ maxLevel) (n : ℕ) (hn : Agrees 5 F.modulus n) :
    ¬ F.Mem n
theorem Xi5.xi7_not_in_family   -- the same for 7
theorem Xi5.not_union_2521 (L : List Fam) (hpos : ∀ F ∈ L, F.Pos)
    (hj : ∀ F ∈ L, F.modulus.factorization 17 ≤ maxLevel) :
    ¬ ∀ n, n ≡ 2521 [MOD 14280] → ∃ F ∈ L, F.Mem n
theorem Xi5.not_union_10921     -- the same for 10921 mod 14280 (n ≡ 7 mod 17), the class of ξ₇
theorem Xi5.no_witness          -- the main project's witOK witnesses (Type I and II)
```

* `xi5_not_in_family`: no family class (any of the seven families, any parameters) whose
  modulus has v₁₇ ≤ 5 contains ξ₅. Stated for integers: every n that agrees with ξ₅ modulo the
  modulus is outside the class. Same for ξ₇.
* `not_union_2521`: 2521 mod 14280 is not covered by any finite list of family classes whose
  moduli have v₁₇ ≤ 5 (brief step 4). The proof builds, by CRT, an n ≡ 5 (mod 17⁵) that is
  ≡ 1 modulo the 17-free part of 840 times the product of the moduli; that n is ≡ 2521
  (mod 14280) and agrees with ξ₅ modulo every modulus in the list. Same for 10921 and ξ₇.
* `no_witness` (`Xi5/Witness.lean`): for u = 5, 7 and any modulus M with v₁₇(M) ≤ 5, no
  Type I or Type II witness passes the main project's `witOK` on the class of a number that
  agrees with ξ(u) modulo M. A Type II witness gives the II1 class; a Type I witness (1, a, b, c)
  gives the I4 class (a, b, (a + b)/c), since such an n is prime to M and so c ∣ a + b. This
  links the statement to the checker the tree certificates actually run. The `famOK` families
  (kinds 5–10) are covered as families by `xi5_not_in_family`, but the link from their
  polynomial encoding `famOfTag` to `Fam` is **not** formalized.

`#print axioms` for all five (printed by the build, `Xi5/Main.lean` and `Xi5/Witness.lean`):
`[propext, Classical.choice, Quot.sound]`. No `sorry`, no `native_decide`.

This is a statement about the covering method only. It says nothing about whether the integers
in 2521 or 10921 mod 14280 have solutions, and the conjecture stays open.

## 2. How the proof goes

### 2.1 Reduction to three cores [Lean] (`Xi5/Reduce.lean`, `Xi5/Families.lean`)

Let m be the modulus, P = 17^j its 17-part (j ≤ 5) and Q the rest, so n ≡ u (mod P) and
n ≡ 1 (mod Q). Each family condition D ∣ F(n) splits into a condition at n = 1 for the part of D
in Q and at n = u for the part in P. This is §5.1 of the frontier notes; in Lean the families go
to three cores, with τ the target residue mod P:

| core | equations | families (target τ) |
|---|---|---|
| ab | a, t, c, e ≥ 1, 4at ≤ 3P, 4atce = 4a²t + Pe + P, P ∣ e + τ | II1 (u), I4 (u⁻¹), I2 with 17 ∤ f (u) |
| B | a, d, w, g ≥ 1, 4adw = Pg + 1, g ∣ a + w, P ∣ τ + 4a²d | II2, II3 with 17 ∣ e, I2 with 17 ∣ f (u); I3 with 17 ∣ f (u²) |
| ad | x, y, a₁, d₁ ≥ 1, a₁(4d₁xy) = x + y + a₁·17^k with j ≤ k ≤ 2j, P ∣ x + τy | I1, II3 with 17 ∤ e, I3 with 17 ∤ f (u) |

* ab: t = (e + 1)/Q, c = (a + b)/e, and a ≤ b by symmetry. Then e ≤ a + b ≤ 2b gives 4at ≤ 3P.
* B: w = (Pg + 1)/(4ad). For I2 with 17 ∣ f, the roles are (a', w) = (c, a) and
  d = (Pg + 1)/(4ac), and the target −c/a becomes −4c²d.
* ad: a = 17^α a₁ and d = 17^β d₁ with 17 ∤ a₁d₁. Since 17 ∤ Q, α + β = j and Q = 4a₁d₁.
  Then f + 1 = Qx, and the cofactor h = (4a²d + 1)/f has h + 1 = Qy. Expanding
  (Qx)(Qy) = (f + 1)(h + 1) gives the equation, with k = α + j. The target f ≡ −τ becomes
  x + τy ≡ 0 (mod P).

### 2.2 Each core is a finite check [Lean] (`Xi5/Cores.lean`)

Each core comes with a Boolean checker and a soundness lemma that holds for all inputs. These
differ from the enumerations of the frontier notes (§5.2) wherever the target u is known. The
aim was work linear in P, with no factoring.

* **ab** (`abOne`, `ab_core`). Put A = 4atc − P. Then A·e = 4a²t + P, and e ≥ P − τ gives
  A ≤ (4a²t + P)/(P − τ). Also A ≡ −4a²tτ⁻¹ (mod P), so A has 1 to 3 candidates per (a, t).
  The t-range is cut by `ab_tight`: c ≥ 1 and e ≥ P − τ give 4at(P − τ − a) ≤ P(P − τ + 1).
  This makes the range about 2.5 times smaller than 4at ≤ 3P.
* **B** (`bOne`, `b_core`). With m = min(a, w), 4md ≤ 2P + 1. The test is on the single residue
  4m²d mod P:
  * if a ≤ w, it must be −τ;
  * if w < a, it must be −τ⁻¹, because P ∣ 4τdw² + 1.

  Only when the residue test fails does `deepB` look for k = (a + w)/g with
  (4mdk − P) ∣ 4m²d + 1. `k_bound` gives k(4md − 1) ≤ 2P, from m ≤ w. Without that bound,
  some level-5 pairs needed 6·10⁵ steps.
* **ad** (`adOne`, `ad_core`). δ = 4d₁xy − 17^k divides x + y < 4xy, and δ ≡ −17^k (mod 4xy).
  So δ is *the* least positive residue of −17^k mod 4xy. One division per (x, y, k), and no
  divisor enumeration. The bound 4xy ≤ x + y + 17^k (y ≥ x) limits x and y. The target fixes
  y mod P, so y runs over one residue class: y = y₀(x) + iP.

### 2.3 The certificates (`scripts/xi5/gen.py` → `Xi5/L<j>*.lean`, `Xi5/Good<j>.lean`)

* Each core's range is a `Box` of pairs. `gen.py` cuts it into chunks of bounded kernel work
  (about 25,000 checks). Each chunk is one `decide +kernel` call on `boxCheck`, turned into a
  statement by `boxCheck_sound`.
* `Box.mergeT` and `Box.mergeA` glue the chunks back together. `ABOK.of_box`, `BOK.of_box` and
  `ADOK.of_box` turn the glued box into the core statements.
* `Good j u` collects these for one level. `Xi5/Levels.lean` proves `Good j 5` and `Good j 7`
  for all j ≤ 5.
* Nothing in the data is trusted: a wrong chunk boundary or a missing chunk makes a merge fail
  to typecheck.

Sizes at level 5 (P = 17⁵ = 1,419,857), all targets together:

* ab: 2.2·10⁷ (a, t) checks;
* B: 9.7·10⁶ pairs, of which 49 reach `deepB` (144 steps in all);
* ad: 2.4·10⁷ (x, y, k) checks;
* in all, 2,582 kernel chunks in 56 files.

The kernel needs about 10 KB of memory per loop step, and the memory is freed only between
declarations. That is why the checks are cut into chunks.

## 3. Build cost (2 cores, 8 GB)

| | wall time | peak memory |
|---|---|---|
| levels 0–3 | under 1 min | |
| levels 0–4 (earlier, slower checkers) | 5 min | 5.1 GB |
| levels 0–5 | 68 min (129 min CPU; the level-5 files take 125 min CPU) | 5.3 GB |

Peak memory is the sum of the resident sizes of the `lean` processes, sampled every second.
About 1.6 GB of each is the Mathlib import.

## 4. Cross-checks [computed]

* `scripts/xi5/proto.py` runs the same three cores in Python, with the inequalities above
  (simpler loop bounds: the full t-range for ab, the full k-range for `deepB`), for j ≤ 5. It
  finds no failure for 5 and 7.
* As a sanity check at j = 1, run with each of the other non-residues u = 3, 6, 10, 11, 12, 14
  (the level-1 centres of the frontier notes, §5.3), it does find a solution for every one of
  them.
* The Lean result agrees with the computed claim of the frontier notes, §0 and §5.3: 5 and 7 are
  not centres at any level j ≤ 5. I did not rerun `frontier_point` / `frontier_tree`.

## 5. What is not done

* Levels j ≥ 6 (brief 9): the statements are for v₁₇(m) ≤ 5 only.
* The link from the main project's `famOfTag`/`famOK` encoding (kinds 5–10) to `Fam`. The Type I
  and II witnesses are linked (`no_witness`).
* `Fam.Mem F n` depends only on n mod `F.modulus` [paper: each condition is a congruence modulo
  a divisor of the modulus]. This is not proved in Lean. The theorems quantify over every n that
  agrees with ξ(u), so they do not need it.

## 6. How to check

```
cd optimality
lake exe cache get                 # Mathlib cache
lake build Xi5                     # all levels; prints #print axioms for the main theorems
python3 ../scripts/xi5/gen.py 5    # regenerates Xi5/L*.lean, Xi5/Good*.lean, Xi5/Levels.lean
```

`gen.py 4` gives the level ≤ 4 version (5 min build) by setting `maxLevel = 4`.
