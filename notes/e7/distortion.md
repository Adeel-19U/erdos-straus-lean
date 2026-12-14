# Where the distortion method breaks for odd moduli (Brief 153, E7, long shot)

Branch `delegate/e7-distortion` (from `research-notes` c5e2884), 14 Dec 2026. **Erdős #7 is open; nothing here proves
anything new about it.** Labels: **lit** (read today in the PDF, arXiv versions named), **paper** (proof here),
**computed** (float unless said "exact"; scripts in `distortion-data/`, guides, not proofs), **heuristic**.

## 0. Answer in five lines

1. The literature already reduces the distortion method's failure for odd moduli to **one prime: 3 with exponent ≥ 2.**
   BBMST (ANT 2021) need square-freeness only at primes ≤ 73; Dai–Li–Li–Yi (preprint) need it only at 3: their
   "9 | Q" theorem *is* "no odd covering in which 3 appears square-free, all other exponents arbitrary" (margin 5.6·10⁻⁴).
2. Made precise (§2): after the classes with prime-power moduli are removed, prime p with exponent γ carries first-moment
   weight s₁(p,γ) = (p^γ−1)/((p−2)p^γ+1) (BFF's x_p) instead of 1/(p−1). At p = 3 this is 1/2, 4/5, 13/14, 40/41 → **1**:
   the 3-coordinate saturates (the "hub"). For 3³ or more, **no measure on the first block can close the BBMST argument**
   (best possible f₂₁ = 156.6 for 3³, 186.9 for 3^∞, against the threshold 138.877; computed). Exponents at 5, 7, 11, 13–73
   cost something, but are not where it breaks.
3. None of our results enters the failing inequality: they are all "this divides lcm" facts, and the sieve's bounds are
   already worst-case over the presence of primes. **Theorem D's mechanism is DLLY's §4.1** (condition on x mod 3, each
   class 3m lives in one branch, average), which is exactly how the method gets past 3 ∥ Q; with 3² | Q the hub
   coordinate survives inside each branch, which is the barrier.
4. Partial results of the requested shape are either literature (every prime ≤ 73 square-free: BBMST; 3 square-free:
   DLLY, preprint) or sit exactly on the barrier (only 3 non-square-free). I prove none.
5. **Verdict: kill criterion met.** The failing step is the stage at the prime 3 — the same place the general method fails
   (BBMST Invent. §6: g₁ < 1) — and none of our results moves it. Not reachable by this route without a new idea at the
   hub.

## 1. The method, for the odd square-free theorem (lit: BBMST, arXiv:1901.11465v1 = ANT 15 (2021) 609–626)

**Setting.** Q = ∏ p_k, coordinates S_k = ℤ/p_k (k = 2, … for p = 3, 5, …). A class mod square-free d is a *hyperplane*:
coordinates in F = supp d fixed, the rest free. Distinct moduli ⇔ distinct F. Write N_k = {F ∋ k, F ⊆ [k]} (new at
step k), B_k = their union, Q_k = S₂ × … × S_k.

**Measures (eq. (3)).** Start from a measure P_a on Q_a. For k > a, δ_k ∈ [0, ½], view Q_k = Q_{k−1} × S_k, extend
P_{k−1} uniformly on each fibre F_x = {x} × S_k, put α_k(x) = |{y : (x,y) ∈ B_k}|/|S_k| and
P_k(x,y) = P_{k−1}(x,y) · max{0, α−δ}/(α(1−δ)) on B_k, · min{1/(1−α), 1/(1−δ)} off B_k.
Then P_k = P_{k−1} on Q_{k−1}-measurable sets, P_k ≤ P_{k−1}/(1−δ_k), P_k ≤ P_{k−1} on B_k (Lemma 2.1).

**Key inequality (Thm 3.1).** P_n(B_k) = P_k(B_k) = (1−δ)⁻¹ E_{k−1}(α_k − δ_k)₊ ≤ min{M_k⁽¹⁾, M_k⁽²⁾/(4δ_k(1−δ_k))}
(using (a−d)₊ ≤ a²/4d), M⁽ʲ⁾ = E_{k−1}α_kʲ. If Σ_k of the right side < 1, something is uncovered.

**Moments (Thm 3.2).** c(I) = max P_a(hyperplane with fixed set I ⊆ [a]), ν(J) = ∏_{j∈J} 1/((1−δ_j)|S_j|),
c_k(x) = Σ_{I⊆[a]} c(I)x^{|I|} ∏_{a<j≤k}(1 + x/((1−δ_j)|S_j|)). Then M⁽¹⁾ ≤ c_{k−1}(1)/|S_k|,
M⁽²⁾ ≤ c_{k−1}(3)/|S_k|², and **(13): M⁽²⁾ ≤ (c_{k−1}(3) − 2c_{k−1}(1) + 1)/|S_k|² if N_k has no codimension-1
hyperplane.** Proof: α_k(x) ≤ |S_k|⁻¹ Σ_{F∈N_k} 1[x ∈ A_F^{[k−1]}] (**given x and F, at most one y**), square, bound each
intersection by c·ν (Lemma 3.3), count pairs (X₁, X₂) with X₁ ∪ X₂ = I ∪ J: 3^{|I|+|J|}, minus the empty ones.

**The proof (§5).** (i) Delete every class mod a single prime p ≤ 73 (codimension 1): S_k becomes [p−1], and (13)
applies for all k ≤ 21 (p₂₁ = 73). (ii) p > 73: Invent. §6 (Cor. 5.2: f₂₁ = c₂₁(3)/µ₂₁ ≤ 138.877 suffices; no
square-freeness used there). (iii) 13 ≤ p ≤ 73: Lemma 5.3, recursion µ̂_k = µ̂_{k−1} − (c(3) − 2c(1) + 1)/(4δ(1−δ)(p−1)²),
c(x) ← c(x)(1 + x/((1−δ)(p−1))), δ optimised: **Φ := c₅(3) − ¾c₅(1) ≤ 9.019 ⇒ f₂₁ < 138.874.** (iv) {3,5,7,11}:
for each of the reduced configurations of hyperplanes (7,637, then branching) an LP picks P₅ on the uncovered set;
worst Φ = 9.018071 (Lemma 5.4, Gurobi, 45 s).

**Where square-freeness is used** (three places, all at p ≤ 73; the authors' own remark: "the square-free condition is
only needed on the 73-smooth part"):
* (S1) step (i): a class mod p removes one *point* of S_k, so what remains is again a product box, uniform fibres of size
  p − 1;
* (S2) the "at most one y" in (13)/Lemma 3.4: each new class meets a fibre in one point, weight exactly 1/|S_k|;
* (S3) step (iv): the LP enumerates hyperplane configurations in [2]×[4]×[6]×[10].

My reproduction (computed, `refined.py`): at Φ = 9.019 the worst f₂₁ over c₅(1) ∈ [1,5] is 138.8715 (paper 138.8737);
Invent Table 1 reproduced to 4–5 digits (`gk.py`: g₁ = 0.318, g₂ = 1.26095, g₃ = 3.00777, g₂₁ = 138.86).

## 2. The obstruction, made precise

### 2.1 The generalisation (paper)

Q = ∏ p_k^{γ_k} (odd). Coordinate k is ℤ/p^γ; a class mod m·p^t restricts it to a **ball of level t** (p^{γ−t} points).
Step 0: remove all classes whose modulus is a prime power. At most one class per modulus p^t, so the removed set in
coordinate k is ≤ Σ_{t≤γ} p^{γ−t} = (p^γ−1)/(p−1) points: the uncovered set is a box ∏ Y_k, |Y_k| ≥ p^γ − (p^γ−1)/(p−1).
Run §1 on ∏ Y_k with P extended uniformly on Y_k. Put w_k(t) = max_ball |ball_t ∩ Y_k|/|Y_k|. Then, by the proofs of
Lemmas 3.3–3.4 verbatim (a class meets a fibre in ball ∩ Y_k; two balls in one coordinate are nested or disjoint, and the
number of level pairs (t₁, t₂) with max = t is 2t + 1):
* P_k(ball-product on I with levels t̄) ≤ c(I∩[a], t̄) ∏_{i∈I, i>a} w_i(t_i)/(1−δ_i);
* M⁽¹⁾ ≤ s₁(k)·C_{k−1}(1), M⁽²⁾ ≤ s₁(k)²·(C_{k−1}(3) − 2C_{k−1}(1) + 1) (no prime-power classes left), with
  s₁ = Σ_t w(t), s₃ = Σ_t (2t+1)w(t), C(1), C(3) updated by the factors 1 + s₁/(1−δ), 1 + s₃/(1−δ), and on the head
  C_a(1) = Σ c(I,t̄), C_a(3) = Σ ∏(2t_i+1) c(I,t̄).

**Worst case over the removed classes (paper).** Remove one level-1 ball, and the level-j balls (j ≥ 2) disjoint from it
and from a chosen nested chain of balls: then |Y| is minimal and every ball of the chain is intact, so simultaneously
w(t) = p^{γ−t}(p−1)/((p−2)p^γ + 1) and **s₁(p,γ) = (p^γ−1)/((p−2)p^γ+1)** — exactly Berger–Felzenbaum–Fraenkel's x_p;
γ = 1 gives 1/(p−1), γ → ∞ gives 1/(p−2). Exact table: `distortion-data/weights.out`.

| p | s₁: γ=1 | 2 | 3 | 4 | ∞ | s₃: γ=1 | 2 | ∞ |
|---|---|---|---|---|---|---|---|---|
| 3 | 1/2 | 4/5 | 13/14 | 40/41 | **1** | 3/2 | 14/5 | **4** |
| 5 | 1/4 | 6/19 | 31/94 | 156/469 | 1/3 | 3/4 | 20/19 | 7/6 |
| 7 | 1/6 | 8/41 | 57/286 | 400/2001 | 1/5 | 1/2 | 26/41 | 2/3 |
| 13 | 1/12 | 14/155 | 183/2014 | | 1/11 | 1/4 | 44/155 | 19/66 |

**The hub, in one line (paper).** For fixed m, the classes m·3^t (t = 1, …, γ) can cover a fraction (3^γ−1)/(3^γ+1) of
the fibre Y₃ — all of it but one point. At γ = 4 this is Fable's "41 of 81 values remain and the hub classes carry 40
blocks". The first-moment weight of p = 3 tends to 1, the value p = 2 has *before* removal in the general problem.

### 2.2 The numbers (computed, `refined_run.out`, `invent_odd.out`)

**Plain Invent sieve** (no removal, no LP; best δ-grid, best cut; f_k/g_k > 1 = cannot certify): 3 absent: 0.70 (HN);
3 ∥ Q, 5 ∤ Q: 0.87 (BBMST Thm 1.4); 3 ∥ Q: 2.16; 3² cap: 3.31; 3^∞, 5 ∤ Q: 1.82; everything square-free to 13: 1.82;
everything unbounded: 4.34. The plain sieve fails for odd moduli even square-free; the refinements (S1)–(S3) are needed.

**Refined method, primes 13–73** (the threshold Φ* such that Φ ≤ Φ* ⇒ f₂₁ ≤ 138.877; head square-free needs ≈ 9.018):

| exponents at 13–73 | Φ* |
|---|---|
| all square-free | 9.019 (reproduces Lemma 5.3) |
| 13 unbounded, rest square-free | 8.567 |
| all cap 2 | 7.801 |
| all unbounded | 7.718 |

So exponents at 13–73 alone already break BBMST's proof *as written* (9.018 > 7.72). This is a weakness of their
estimates, not of the method: DLLY's comparison handles all exponents at p ≥ 5 once 3 ∥ Q.

**Refined method, head {3,5,7,11}: can any measure P₅ work?** For any P₅ supported in ∏ Y, c(I,t̄) ≥ ∏ 1/N(p,t) with
N(p,t) = p^t − (p^t−1)/(p−1) (level-t balls meeting Y in the worst configuration), hence C₅(3) ≥ L₃, and
C₅(3) − 1 ≥ 3(C₅(1) − 1). f₂₁ increases in C(3) and decreases in C(1), so the best case is C(3) = L₃,
C(1) = 1 + (L₃−1)/3. Best-case f₂₁ (threshold 138.877):

| head exponents | L₃ | 13–73 square-free | 13–73 unbounded |
|---|---|---|---|
| all square-free | 8.531 | 70.1 | 87.6 |
| 3² | 11.944 | 122.1 | **162.4 FAIL** |
| 3³ | 13.650 | **156.6 FAIL** | **216.9 FAIL** |
| 3^∞ | 14.903 | **186.9 FAIL** | **268.2 FAIL** |
| 5^∞ (3 square-free) | 10.301 | 94.6 | 121.8 |
| 7^∞ | 9.395 | 81.5 | 103.3 |
| 11^∞ | 8.876 | 74.5 | 93.6 |
| 3², 5² | 13.740 | **158.6 FAIL** | **220.2 FAIL** |
| all unbounded | 20.616 | **419.0 FAIL** | **806.8 FAIL** |

"FAIL" = no choice of P₅ and δ's makes this argument close: the obstruction is a number, not a sentence. "Passes" in the
best case is only necessary: the square-free head has L₃ = 8.53 but the true LP value is ≈ 9.02 + ¾C(1).
**First failing inequality:** Cor. 5.2's f₂₁ ≤ 138.877, i.e. Σ_k P_k(B_k) < 1 summed through 73, and the excess comes from
the factor 1 + s₃(3,γ)/(1−δ) and the head mass at 3: 1 + s₃(3,γ) = 2.5, 3.8, 4.5, 5 for γ = 1, 2, 3, ∞.

## 3. Does our structure help?

* **ω(lcm) ≥ 7, the 1,285-set list.** Only *absent* primes enter the sieve (a stage with no new classes costs nothing);
  presence never helps. For an explicit ω = 7 set the stages after 11 vanish beyond the set, and at the optimistic head
  point the remaining primes cost ≤ 0.2 of the mass (`finite_sets.out`, heuristic). So the list removes the part of the
  argument that was *not* failing and leaves the whole difficulty in the head {3,5,7,11}^∞ — the problem our Theorem B/D
  trees already attack directly. Does not move the failing inequality.
* **3·5·7 | lcm, 11 or 13 | lcm, 45 | lcm.** Presence facts; they do not enter. 45 | lcm removes the cases the method
  can already do (9 ∤ Q is DLLY's own proof; 5 ∤ Q is DLLY §4.3) and keeps exactly the failing one.
* **lcm ≥ 7.5·10¹⁰.** The sieve's inequalities do not see the size of Q. Does not enter.
* **Theorem D's mechanism.** Not a distortion step: it is the conditioning that DLLY use in §4.1 (lit: translate the class
  mod 3 to 0, restrict to x ≡ 1, 2; a class 3m lives in one branch as a class mod m; D₁ ∩ D₂ = ∅; average the two
  distortion sums, Lemma 2.7 / convexity). That is Theorem D with Shearer replaced by distortion and the branching
  replaced by averaging. **With 9 | Q it does not remove the hub:** in each branch a class 3^t m (t ≥ 2) becomes
  3^{t−1}m, so hub′ = x′ mod 3^{s−1} is still a coordinate, of exponent s − 1, and §2.2 applies again one level down.
  This is the same reason Theorem D needs trees at 3⁴ and why (3; 5,…,19)^∞ is out of its reach.

## 4. Partial results

* Every prime ≤ 73 square-free ⇒ no odd covering: **lit** (BBMST ANT, final remark).
* 3 square-free (9 ∤ Q), all else arbitrary ⇒ no odd covering: **lit, preprint** (DLLY Thm 1.1, computer-assisted,
  code not public).
* 5 ∤ Q, 3 arbitrary ⇒ no odd covering: **lit, preprint** (DLLY §4.3, margin 0.836).
* Only 3 non-square-free (all p ≥ 5 square-free): **not proved.** In §2.2 the best case passes for 3² (122 < 139) and
  fails for 3³ and above, so the generalised BBMST argument could at most reach 3² ∥ Q, and only with an LP over
  configurations on ℤ/9 × [4] × [6] × [10] with ball levels (missing; too large for this box). A bound on the number of
  primes with exponent ≥ 2 does not come out of the method: the cost is concentrated at 3.

## 5. Verdict

The route stops at the hub. Every version of the method (Hough–Nielsen, BBMST, DLLY) handles 3 ∥ Q or 3 ∤ Q, and every
version fails at 9 | Q with 5 | Q, because the 3-coordinate saturates (s₁ → 1) and the classes m·3^t can then remove a
whole fibre for every m. This is the odd problem's version of the reason the method cannot do the general problem
(BBMST Invent. §6: g₁ < 1). None of our results enters that inequality. For the route to work one would need a bound on
the stage at 3 that uses integrality across the levels of 3 (the fibres are covered by *one* class per modulus), i.e. a
Theorem-D-type tree inside the distortion framework at every level of 3 — that is our current method, not a new one.

## Files (`distortion-data/`)

`gk.py` → `gk.out`, `gk.json` (Invent Table 1, float); `invent_odd.py` → `invent_odd.out`; `weights.py` →
`weights.out` (exact); `refined.py`, `refined_run.py` → `refined_run.out`, `phistar.json`, `head.json`;
`finite_sets.py` → `finite_sets.out`. Python 3, no packages; all runs < 4 min.
