# The two November 2026 density preprints (Brief 30)

Written 2026-12-13. Both papers are unrefereed arXiv v1 preprints. The authors were not contacted.

Labels used here:
- **read**: I read the text, but did not check every step.
- **checked**: I verified it myself (algebra, arithmetic, source code or hashes).
- **not checked**: I did not look at it, or could not.

Vaughan (1970) proved E(N) ≪ N·exp(−c(log N)^{2/3}), where E(N) = #{n ≤ N : 4/n is not a sum of three
unit fractions}. Both papers raise the exponent 2/3.

| | Dahan, arXiv 2611.08717 | Trybushnyi, arXiv 2611.14167 |
|---|---|---|
| Claimed exponent | 5/7, with a factor (log log N)^{−2/7} | 3/4, with explicit constants, for all K/n with 4 ≤ K ≤ (log N)³/B |
| Method | composite witnesses s = pq, a CRT model, Bonferroni, Bombieri–Vinogradov | Type II parametric classes, truncated inclusion–exclusion, polymer gas with Kotecký–Preiss/Dobrushin |
| Verdict | **Gap.** The 5/7 rests on an equidistribution bound that is not known (see §1.4) | **Holds up** on the parts I read. A Lean proof exists and its statements are honest, but I did not build it |
| Lean | none | Zenodo 10.5281/zenodo.24017156: 114 modules, 25.5k lines, Lean 4.22.0 |

Even if Dahan's proof were correct, his exponent 5/7 is below 3/4, so Trybushnyi's result would be the stronger one.

---

## 1. Dahan, "Composite witness sieves, Kneser–Plancherel containers, and the exponent 5/7 for the Erdős–Straus conjecture" (arXiv 2611.08717v1, 2026-11-09)

### 1.1 Main theorem [read]

**Theorem 7.12.** |E(N)| ≪ N·exp(−c′(log N)^{5/7}/(log log N)^{2/7}).

The proof uses Q = exp((c₃/2)t^{1/2}) and t = η(log N·log log N)^{2/7}. The paper also proves:
- Theorem 7.11: the same bound with exponent 7/10, using Q = exp(t^{1/3}).
- Corollary 6.12: a bound with saving exp(−(1/40960 + o(1))·log N/(log log N·(log log log N)^κ)) on a
  structured subset E₂^small(N; J(N)).

The paper is long (433k characters), and §§8–9 and Appendix A are conditional on the paper's own
"Hypothesis T". That hypothesis is open.

### 1.2 Method [read]

The method has four steps.
1. **Witnesses (Lemma 7.2).** For n ≡ 1 (mod 24), take a prime p ∈ (Z^{9/10}, Z] and a rough cofactor q ≤ Q with
   pq ≡ −1 (mod 12ua), where Z^{1/10} ≤ u, a ≤ Z^{1/8}. This gives a class n ≡ −u·a⁻¹ (mod pq) on which
   4/n splits.
2. **CRT model (Prop. 7.3).** For a fixed large p these classes are disjoint, so in the CRT model the
   indicators are independent Bernoulli variables, conditional on n mod M_small.
3. **Transfer to integers (Lemma 7.4, Prop. 7.5).** A Bonferroni polynomial B_k majorises 1[W = 0] and moves the
   bound from the model to [1, N]. The cost is O((K+1)^k).
4. **Expected count (Theorem 7.10, Prop. 7.7).** The mean number of witnesses μ is at least L ≍ t^{5/2}/log t,
   outside a small exceptional event. This lower bound needs primes p ≡ −q⁻¹ (mod 12ua) to be equidistributed,
   which the paper takes from a Bombieri–Vinogradov-type bound.

### 1.3 Key new step [read]

Vaughan uses witnesses that are single primes. Dahan uses composite witnesses s = pq. The large prime p carries
the modulus 12ua, and the cofactor q is free, which gives many more witness classes at the same modulus size.
§§2–6 (Kneser stabilisers, "containers", imperfect-avoidance large sieves) serve Corollary 6.12 and §9. As far
as I can tell from §7, the 5/7 proof does not use them. I did not read §§4–6 in full.

### 1.4 Does it hold up? **No, as written.**

**What I checked.**
- [checked] The parameter optimisation. The truncation cost is exp(C·t^{7/2}/log t). Requiring it to be at most
  N^{1/2} gives t ≍ (log N·log log N)^{2/7}, and then L ≍ (log N)^{5/7}(log log N)^{−2/7}. The 7/10 variant
  is also consistent.
- [checked] The Bonferroni inequality 1[w = 0] ≤ B_k(w) ≤ 1[w = 0] + C(w, k+1).
- [checked] The transfer of Prop. 7.5. Each intersection of classes is a single class mod 24·s_F, so its count
  is exact up to O(1).
- [checked] The disjointness of Prop. 7.3: it needs |ua′ − u′a| < p, which holds.

**The gap: Prop. 7.7, Step 2 [read; my judgement].** The proof uses

  Σ_{m ≤ 12Z^{1/4}} max_r |Δ(x; m, r)| ≪ x·exp(−c₂√(log x))  for x ∈ [Z^{9/10}, Z].

Here the moduli m = 12ua run up to about x^{0.28}, which is a power of x.
- Bombieri–Vinogradov gives a saving of only x/(log x)^A in this range.
- A saving of exp(−c√(log x)) on average is known only for much smaller moduli: Siegel–Walfisz for moduli up to
  (log x)^A, and Gallagher's log-free bounds up to about exp(√(log x)). For moduli up to x^θ, Gallagher's
  bound x·exp(−c·log x/log Q) is only a constant factor.
- The paper cites Bombieri, Maynard and Montgomery–Vaughan for the bound, but I know of no statement of this
  strength in those works. Removing one exceptional character (Lemma 7.1) does not produce it.

The cofactor range Q = exp((c₃/2)t^{1/2}) is chosen to balance exactly this error term. With the standard
saving (log x)^{−A}, Q drops to a power of t. Then L, and with it the exponent 5/7, are no longer supported. I did
not redo the optimisation with Q = t^{O(1)}, so I cannot say whether something above 2/3 survives.

The 7/10 result (Theorem 7.11) uses the same Step 2, so it has the same gap.

**Smaller issues [checked].**
- The identity of Lemma 7.2(b) is misprinted: 1/(3avnd) appears twice. The correct form is
  4/n = 1/(3uvd) + 1/(3avnd) + 1/(3uavn), and the algebra in the proof gives that.
- The reduction to n ≡ 1 (mod 24) (Prop. 7.5, Step 1) is quoted from Mordell and Vaughan, not proved. It is
  classical, so this is harmless.
- Σ τ(m)²/φ(m) ≪ (log X)⁵ is used without proof. This affects only constants.
- Several §2 proofs are garbled in the text (Theorem 2.6(b), 2.9(b)–(c), the statement of 2.10). Theorem 2.10(b),
  a density 1/4 claim, cites equidistribution "mod 4n" for a condition on p mod n, which does not obviously
  match. None of this is used in §7.

**Verdict.** The architecture of §7 is sound: the witnesses, the model, the transfer and the parameter algebra
all check out. But the claimed exponent depends on an equidistribution estimate that is stronger than anything
known unconditionally. As it stands, 5/7 is **not established**.

---

## 2. Trybushnyi, "The exponent 3/4 for the exceptional sets of the equations K/n = 1/x + 1/y + 1/z" (arXiv 2611.14167v1, 2026-11-11)

### 2.1 Main theorem [read; the Lean statement is checked as text]

Let h = ⌊log₂ N⌋ ≥ 4096, K ≥ 4, and E_K(N) = #{2 ≤ n ≤ N : K/n ≠ 1/x + 1/y + 1/z for all x, y, z ≥ 1}.

**Theorem 1.1.**
- (a) If Kh ≥ 2⁶⁶ and 2⁸⁵K ≤ h³, then E_K(N) ≤ N·exp(−(log N)^{3/4}/(24·(2³²K)^{1/4})).
- (b) If Kh ≥ 2⁶¹ and 2⁹⁰K ≤ h³, the same holds with 2³⁷K in place of 2³²K.

Together these give E_K(N) ≤ N·exp(−c((log N)³/K)^{1/4}), uniformly for 4 ≤ K ≤ (log N)³/B.

**Corollary 1.2 (K = 4).**
- E₄(N) ≤ N·exp(−(log N)^{3/4}/8689) for h ≥ 2⁶⁴.
- The same holds with constant 20666 for h ≥ 2⁵⁹.

The thresholds are astronomically large (N ≥ 2^{2^59}). Since E ≤ N always, this still gives
E₄(N) ≪ N·exp(−c(log N)^{3/4}) for every N.

**Barrier (Prop. 11.1 in the paper, 9.1 in the Lean audit).** In the independent model, no square sieve weight
built from Type II classes can beat the exponent 3/4. So 3/4 is the limit of this method.

### 2.2 Method [read]

The witnesses are the Type II triples t = (a, c, d), with u_t = Kacd − 1 (Lemma 2.1). If u_t | nc + a, then
K/n = 1/(abd) + 1/(acdn) + 1/(bcdn) with b = (nc + a)/u_t. [checked: cn + a + b = Kabcd is equivalent to
b·u_t = cn + a.]

The total mass of these events up to scale e^L is μ ≈ Σ 1/u_t ≈ L³/K. If they were independent, the chance that
none occurs would be e^{−μ}. The proof makes this rigorous in five steps.
1. A truncated inclusion–exclusion of depth k ≈ μ. It costs (#F)^{2k} ≈ e^{O(μL)}, which is affordable while
   μL ≪ log N.
2. The second moment of the sieve weight is written as the partition function of a two-copy hard-core polymer gas
   (§2).
3. That gas is controlled by a real-variable Kotecký–Preiss criterion, proved by Dobrushin induction (§3).
4. A lattice lemma (§4) and averaging over small primes (§5) control the dependencies between events.
5. Brun's pure sieve and a divisor sum (§6) give the mass.

Balancing gives L⁴ ≈ K·log N, so the saving is exp(−L³/K) = exp(−c((log N)³/K)^{1/4}).

### 2.3 Key new step [read]

The new step is controlling the dependencies between the events u_t | nc + a by a cluster expansion. Vaughan
loses at this point and gets 2/3; with the cluster expansion the truncation can go as deep as the mass, μ ≈ L³/K,
where Vaughan's argument reached only a lower power of L. The barrier proposition shows that 3/4 is the best this
family of weights can give.

The whole argument is elementary and combinatorial. It needs no Bombieri–Vinogradov and no L-functions, which
is why it could be formalised.

### 2.4 Does it hold up? **Yes, on the parts I read; the Lean proof covers the rest.**

**What I checked.**
- [checked] Lemma 2.1 (the identity above).
- [checked] The exponent bookkeeping L⁴ ≈ K·log N.
- [checked] The arithmetic of Prop. 10.12 (1.1444 ≥ 1.144) and Prop. 10.14 (2.476·10⁻¹⁰ ≥ 2⁻³²).
- [checked] The cases d ≤ 3 of Lemma B.2 and its general d ≥ 3 inequality.
- [checked] The final constant of Prop. 11.1. With σ = (48/(K log ξ))^{1/4} the two terms total about
  3.33·K^{−1/4}(log ξ)^{3/4}, which is below the stated (4/3)·48^{1/4} ≈ 3.49.

**Weak spots in the text [read]. None is a gap in the mathematics, given the Lean proof.**
- Lemma 10.13 needs the 11ℓ version of Lemmas B.1–B.2. The text proves the 5ℓ version and only asserts that
  "the formal proof uses 11ℓ".
- The cases d = 4…11 of Lemma 10.13(c) are said to be "checked for each d" but are not shown.
- Lemma 6.3 replaces Shiu's theorem with a sketch.
- The displayed step "16/(Kσ³) = 1" in the proof of Prop. 11.1 is incomplete (the constant itself is fine, as
  checked above).

**Verdict.** The proof is coherent and the method is believable. Every place where the text is thin is a numeric
or bookkeeping step, and those are exactly what the Lean proof covers. If the Lean package builds as its record
says, Theorem 1.1 is established, up to the trust in Lean and Mathlib v4.22.0.

### 2.5 The Lean package

**Where it is [checked].**
- It is not on GitHub. The paper gives only Zenodo DOIs.
- The record is 10.5281/zenodo.24017156: version 2, published 2026-11-06, Apache-2.0, linked to arXiv
  2611.14167 as a supplement.
- The archive is erdos-straus-34-supplement-lean-v2.zip, 428,567 bytes. Its SHA-256 is
  5c49ec66c021f0923c4a20611405b2d5ef6e9e6e6f2d1ecf018abcf603f1b7bf, which matches the paper.
- There are 116 .lean files (114 modules plus the audit), 25,638 lines.
- It uses Lean 4.22.0 and Mathlib v4.22.0 (79e94a09).

**What it proves [checked, as source text].** `ImprovedStatementAudit.lean` restates the headline results using
Mathlib definitions only.
- `MyEK K N = #{n ∈ [2, N] : ¬∃ x y z > 0, (K:ℚ)/n = 1/x + 1/y + 1/z}`. It is tied to the project's own
  definition by `rfl`.
- `main_bound_full` is Theorem 1.1(a) and `main_bound` is Theorem 1.1(b). Both have exactly the hypotheses and
  constants of the paper.
- `main_bound_full_ES` and `main_bound_ES` are the K = 4 cases.
- `barrier_bound` is the barrier.

I read these statements and checked how they parse: `Real.log N ^ (3/4)` is (log N)^{3/4}. They say what the
paper says. For K = 4, `MyRep 4 n` is our `ES n` through `ES_iff_rat` in `ErdosStraus/Basic.lean`.

**Axioms and sorry.**
- [checked] I scanned the source for sorry, admit, native_decide, `axiom`, implemented_by, unsafe, extern,
  custom macro/elab/syntax, run_cmd, #eval, debug options and ofReduceBool. None occurs. There are 10
  `maxHeartbeats` settings, all finite.
- [read, not reproduced] VERIFICATION.md records a run on 2026-10-12 (Linux, 2 cores, 42 min). Every one of
  the 3,171 declarations depends only on propext, Classical.choice and Quot.sound, and lean4checker replayed
  all 114 modules. A version 1 run used `--fresh`, replaying Mathlib as well.

**Does it build? [not checked.]**
- I tried to install elan and build the package, but auto mode in this session blocked installing the toolchain
  and running the third-party build.
- By the package's own record, the full build takes about 23 minutes on 2 cores, which is over the 20-minute
  limit in RULES.md anyway. The version 1 part (Theorem 1.1(b) and the barrier, 78 modules) took about 7 minutes.
- To check it on a machine with elan:

  ```
  sha256sum erdos-straus-34-supplement-lean-v2.zip   # 5c49ec66…b7bf
  unzip …; cd erdos-straus-34-supplement-lean-v2
  ./compile.sh                 # about 30–40 min on 2 cores; prints the #print axioms output
  ./compile.sh --lean4checker  # adds the kernel replay
  ```

  Faster, for (b) only: run `lake exe cache get`, then `lake build ErdosStraus.Uniform.Stage2 ErdosStraus.Barrier`,
  then `#print axioms ErdosStraus.Uniform.erdos_straus_EK_uniform`.

---

## 3. Could we formalise either on top of `optimality/Density/Zero.lean`?

`Zero.lean` proves #{n ≤ X : ¬ES n} = o(X). It uses one family, (2, 1, q, 3) for q ≡ 2 (mod 3) dividing (n+3)/4,
a sieve over finitely many such q, and Σ1/q = ∞. It gives no rate of decay. Any bound of the form
exp(−c(log N)^θ) needs the whole Type II family together with a second-moment or inclusion–exclusion argument.
None of that is in `Zero.lean`, so neither paper "builds on" it in any real sense.

**Dahan: no.** It needs Bombieri–Vinogradov, which is not in Mathlib and would be a major project. It also needs
an equidistribution bound that is not known (§1.4). Even after a repair, it would give a weaker result than
Trybushnyi's.

**Trybushnyi: yes, but by reuse, not by building on `Zero.lean`.** The proof already exists in Lean. There are
three options [heuristic estimates].

1. **Vendor it as a pinned sub-project.** Put the archive in `vendor/trybushnyi-3-4/`, pinned to Lean 4.22.0, with
   its own CI job.
   - Add a 20-line audit file that copies our `ES` definition into their toolchain and proves
     `MyEK 4 N = #{2 ≤ n ≤ N : ¬ES n}`. This needs only `ES_iff_rat`-style algebra, redone there.
   - Cost: about one session of work plus 25–40 minutes of CI per run.
   - Our package cannot import it, because the toolchains differ, so this gives a checked result next to ours,
     not inside it.
   - The Apache-2.0 licence allows this with attribution.
2. **Port it to Lean 4.36 and our Mathlib.** This means 25.6k lines across about 14 Mathlib releases of lemma
   renames and API drift.
   - Cost: plausibly 10–30 delegate sessions. Most of it is mechanical, but the numeric kernel proofs
     (rational bounds on log 2 and e) and `Nat.pair`-keyed bookkeeping may break in non-mechanical ways.
   - What we would get: `optimality/Density/Exponent34.lean`, importable next to `density_not_ES_zero`.
3. **Re-prove it ourselves** from `Zero.lean` upwards. This would duplicate 25k lines. It is not worth it.

**One concrete payoff.** E₄(N) ≤ N·exp(−c(log N)^{3/4}) = o(N/log N), so with a Chebyshev lower bound for π(N)
the exceptional primes have relative density 0 among primes. STATUS lists exactly that as not done after
Brief 20. Under option 1 this is a few lines inside the vendored project, plus a Chebyshev bound: Mathlib v4.22
may need one proved, perhaps 100–200 lines [not checked]. Under option 2 it sits on top of `Zero.lean`'s file
layout.

**Recommendation.**
1. Have someone with a working elan build the archive (`./compile.sh --lean4checker`) and record the
   `#print axioms` output. That turns "not checked" into "checked".
2. If it builds, do option 1 with the relative-density corollary.
3. Leave option 2 for later, and only if the result is wanted inside the main `optimality/` package.
4. Cite Dahan only as "claimed; the key step (Prop. 7.7) is not established".

Neither paper bears on the conjecture itself. A bound on the exceptional set says nothing about whether it is
empty.

## Sources

- B. Dahan, arXiv:2611.08717v1 (2026-11-09). §§1–3, part of §4, and §7 read; §§5–6 in summary only; §§8–9 and Appendix A not
  read.
- D. Trybushnyi, arXiv:2611.14167v1 (2026-11-11). Read in full, including Appendices B–C.
- Zenodo 10.5281/zenodo.24017156: archive downloaded, hash checked, sources scanned, audit file read, not built.
- R. C. Vaughan, Mathematika 17 (1970), 193–198 (as cited; not re-read).
