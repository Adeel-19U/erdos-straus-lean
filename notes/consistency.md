# Do the Track A data agree with the Lean results? (Brief 47)

Branch `delegate/consistency` (from `research-notes`). This note compares Brief 39's Lean table
(`optimality/Xi5/HardResidues.lean`, τ ≤ 13) with the computed data of Brief 13 (`limit-set.md`) and
Brief 22 (`hard-primes.md`). Nothing here is about the conjecture itself.

Labels: **[Lean]** proved in Lean (Brief 39, branch `delegate/hard-residues`); **[computed]** an
exhaustive computation within the stated bound; **[computed, verified]** an explicit witness, each
checked by direct arithmetic; **[paper]** an argument written out here.

## 0. Answer, in short

**There is no disagreement.** For every prime 5 ≤ ℓ ≤ 61, every τ = 1, …, 13 with ℓ ∤ τ, and both
points ξ_ℓ(τ), ξ_ℓ(τ⁻¹): 390 points in all.

1. **Lean says hard (ℓ outside Brief 39's exceptional list), 338 points.** None of the data says
   covered:
   * no witness class with ab ≤ 2·10⁵ contains the point (an independent direct search, §2)
     [computed];
   * `hard-primes.md` puts the residue in W_ℓ or among the squares, never in G_ℓ or P_ℓ (ℓ ≥ 11)
     [computed];
   * `limit-set.md`'s program finds no type-ab family class (II1, I4, I2 with ℓ ∤ f) containing
     it, at any level up to 3 (up to 4 for ℓ = 19, 23, 29) (ℓ ≤ 43) [computed]. This is what
     Lean's `tau_not_in_abL` says.
2. **Lean claims nothing (ℓ exceptional), 52 points (26 pairs (τ, ℓ), each with τ and τ⁻¹).** Every one
   of them **is covered by a witness class** [computed, verified]: the table in §3. So at every ℓ ≥ 5
   with ℓ ∤ τ, Brief 39's exceptional lists are exact: the converse of the reduction holds there,
   and there is no "boundary case" where Z is a power of ℓ but the point is uncovered. In the
   data: these residues are exactly the G and P residues ≤ 13 (and their inverses) of
   `hard-primes.md`, and `limit-set.md` covers each by a type-ab class at level 1.
3. **The Z-lists agree.** `notes/hard-primes-data/tau-moduli.txt` (Brief 22, Python) gives the same
   Z(τ) as Lean's `starZCheck` lists for every non-square τ ≤ 13. Its "primes ℓ > 7 with ξ_ℓ(τ)
   covered" are Lean's exceptional primes above 7, exactly.
4. **Not disagreements, but worth knowing (boundary between the two notions):**
   * "Hard" in Lean means *no witness class and no type-ab family class*. It does not mean *no
     family class*. 36 of the Lean-hard non-residue points with ℓ ≤ 43 are covered by family
     classes of other types (ad or B) at level 1 or 2. Among them are every non-residue
     point at ℓ = 11 and 13 (`limit-set.md`: U₁₁ = U₁₃ = ∅), and ξ₁₇(3), ξ₁₇(6). The other 52
     Lean-hard non-residue points with ℓ ≤ 43 survive every family type to the deepest level
     computed (§4).
   * At ℓ = 2, Lean is silent for every τ (TauOK needs ℓ ∤ 4). Then ξ₂(1) and ξ₂(9) are squares
     in Z₂, so they are trivially uncovered. Every other odd τ ≤ 13 is covered at 2 by II(1,1,1)
     or II(1,2,3). At ℓ = 3, Lean is silent at τ = 2, 5, 8, 11, and all of these are covered by
     II(1,6,7). Lean says hard at τ ≡ 1 (mod 3), which are squares in Z₃ [computed, verified].
   * Lean's ξ_ℓ(τ⁻¹) is the ℓ-adic inverse. `hard-primes.md` uses the integer s = τ⁻¹ mod ℓ.
     They agree here, since every Z in the lists has ℓ-part ℓ (all Z < 128 < ℓ² for ℓ ≥ 13, and
     121 is in no list for ℓ = 11) [paper]. The limit-set comparison used the ℓ-adic inverse mod ℓ^J.

Internal checks of the data [computed]:
* no square point is ever covered, either by a witness or by any family class in the limit-set dumps;
* the witness search agrees with `hard-primes.md` residue by residue: a witness was found exactly
  for G ∪ P, none for W. For G it found the same least witness as the note's table;
* every point covered by a witness is covered at level 1 by a type-ab class in the limit-set dumps.
  The converse holds as well;
* the rerun of `limit_set.c` reproduces Brief 13's survivor counts for p = 11, …, 43 at level 3
  and for p = 19, 23, 29 at level 4.

## 1. What is compared

For a prime ℓ, an integer τ with ℓ ∤ τ, ξ_ℓ(τ) is τ at ℓ and 1 at every other prime (`AgreesL`), and
ξ_ℓ(τ⁻¹) is the same with τ⁻¹ (`AgreesInvL`).

| source | statement | label |
|---|---|---|
| Brief 39 | for ℓ prime, ℓ ∉ Exc(τ): `NoWitnessAt ℓ τ`, `NoWitnessAtInv ℓ τ`, and no type-ab family class contains either point (`tau_not_in_abL`, `tau_inv_not_in_abL`) | Lean |
| Brief 22 | for ℓ ≥ 11 and a non-residue s: G (one explicit witness), W (no witness class contains ξ_ℓ(s)), P (ξ_ℓ(s) covered, U(ℓ, s) not) | paper + computed |
| Brief 13 | for p ≤ 43: survivor sets U_j(p) under all seven Elsholtz–Tao families | computed |

So Lean "hard" contradicts Brief 22's G or P, any witness found, or a type-ab class in Brief 13. Lean
"exceptional" claims nothing, but Brief 22's Theorem 2 predicts that the point is then covered. A W
residue there would mean a gap in the converse.

## 2. Method

* `scripts/analysis/consistency_wsearch.py N`: every witness (a, b, e), a ≤ b, ab ≤ N, e | a + b,
  of either type. Its class contains a point ξ_ℓ(t) iff e ≡ −1 modulo the ℓ-free part of 4ab, and
  t ≡ −e (II) or −1/e (I) modulo the ℓ-part. It records the least ab per (ℓ, ℓ-part, residue,
  type). It was run with N = 2·10⁵ (15 s) and reproduces every G witness of `hard-primes.md`.
* `scripts/analysis/limit_set.c`: with the new environment switch `ONLYAB=1` only the type-ab centres
  are marked (no other change). It was run for q = 0, p = 11, …, 43, level 3 (19, 23, 29 also
  level 4), both with all types and with ab only, with the dump file.
* `scripts/analysis/consistency_compare.py`: reads Brief 39's table (copied from
  `claude/reports/brief-39.md`), first checks that each exceptional list is exactly {2} ∪ primes
  dividing τ ∪ primes with a power in Z(τ), then joins the four sources. Output:
  `notes/consistency-data/rows.tsv`, one row per point.
* Every witness reported in §3 was re-checked independently. For the point, it builds an integer n
  that agrees with it modulo 4ab, then checks that 4ab | n + e (II) or 4ab | ne + 1 (I), and that
  e | a + b.

## 3. The exceptional pairs are all covered [computed, verified]

Type II (a, b, e): n ≡ −e (mod 4ab); Type I: ne ≡ −1 (mod 4ab); e | a + b. Least ab found.

| τ | ℓ | ξ_ℓ(τ) | ξ_ℓ(τ⁻¹) |
|---|---|---|---|
| 2 | 5 | II(1,5,3) | I(1,5,3) |
| 3 | 5 | I(1,5,3) | II(1,5,3) |
| 3 | 7 | II(1,21,11) | I(1,21,11) |
| 5 | 7 | I(1,21,11) | II(1,21,11) |
| 6 | 7 | II(1,14,15) | II(1,14,15) |
| 6 | 13 | II(1,13,7) | I(1,13,7) |
| 7 | 5 | II(1,5,3) | I(1,5,3) |
| 7 | 11 | I(1,11,3) | II(1,11,3) |
| 7 | 23 | II(2,115,39) | I(2,115,39) |
| 8 | 5 | I(1,5,3) | II(1,5,3) |
| 8 | 11 | II(1,11,3) | I(1,11,3) |
| 8 | 19 | I(2,19,7) | II(2,19,7) |
| 10 | 7 | II(1,21,11) | I(1,21,11) |
| 10 | 11 | II(1,22,23) | II(1,22,23) |
| 10 | 17 | II(1,34,7) | I(1,34,7) |
| 10 | 23 | I(2,115,39) | II(2,115,39) |
| 11 | 13 | I(1,13,7) | II(1,13,7) |
| 11 | 17 | I(1,17,3) | II(1,17,3) |
| 11 | 23 | II(1,69,35) | I(1,69,35) |
| 11 | 47 | II(3,329,83) | I(3,329,83) |
| 12 | 5 | II(1,5,3) | I(1,5,3) |
| 12 | 7 | I(1,21,11) | II(1,21,11) |
| 12 | 17 | I(1,34,7) | II(1,34,7) |
| 12 | 19 | II(2,19,7) | I(2,19,7) |
| 13 | 5 | I(1,5,3) | II(1,5,3) |
| 13 | 7 | II(1,14,15) | II(1,14,15) |

* The rows at ℓ ≥ 11 are G residues of `hard-primes.md`, except (7, 23), (10, 23) and (11, 47),
  which are P residues: 7, 10 ∈ P₂₃, and 11, 30 = 11⁻¹ ∈ P₄₇. There the point is covered, but
  `hard-primes.md` finds no finite witness cover of U(ℓ, s).
* Each Type II (a, b, e) is an II1 class and each Type I is an I4 class (frontier-theory §0). So
  Briefs 43/44 can use these as their family classes at the witness level. In Lean, each row is
  one `witOK … = true` by `decide` on a number agreeing with the point mod 4ab.
  This is a suggestion only; nothing here is in Lean.

## 4. Lean-hard points covered by other family types [computed]

The Lean-hard non-residue points at 11 ≤ ℓ ≤ 43, by the limit-set dumps:

* **Covered by a family class of type ad or B, but by no type-ab class (36)**, all at level 1
  except ξ₃₁(6), ξ₃₁(6⁻¹) (level 2):
  * ℓ = 11: τ = 2, 6, 13 and their inverses;
  * ℓ = 13: τ = 2, 5, 7, 8 and their inverses;
  * ℓ = 17: τ = 3, 6 and their inverses;
  * ℓ = 29: τ = 12 and its inverse;
  * ℓ = 31: τ = 6, 11, 12, 13 and their inverses;
  * ℓ = 37: τ = 5, 6 and their inverses;
  * ℓ = 43: τ = 2, 3 and their inverses.
  (In `rows.tsv`, these are the rows where `ls_any` is a level and `ls_ab` is `-`.)
* **Surviving every family type to the deepest level computed (52)**, for example ξ₁₇(5), ξ₁₇(7)
  (Brief 9), ξ₁₉(2), ξ₁₉(3), ξ₁₉(10), ξ₁₉(13) and ξ₂₃(5). These are exactly the Lean-hard points
  whose residue lies in U₁(p) of `limit-set.md`'s table, except ξ₃₁(6) and ξ₃₁(26). Those two
  are in U₁(31) but are covered at level 2.

This is the expected gap between "no witness" (Lean) and "no family class" (the set X). It is not a
disagreement.

## 5. What would have counted as a bug, and was not found

* A Lean-hard point with a witness, a G/P label, or a type-ab class in the dumps: none (338 points).
* An exceptional point (ℓ ∤ 4τ) with no witness: none (52 points), so no boundary case.
* A square point covered by anything: none.
* Different Z(τ) in Python and Lean: none.

## Files

* `notes/consistency-data/rows.tsv`: the 390 points, with all four sources.
* `scripts/analysis/consistency_wsearch.py` and `scripts/analysis/consistency_compare.py`.
* `scripts/analysis/limit_set.c`: `ONLYAB=1` switch.

Reproduce (about 1 minute):

    gcc -O3 -o /tmp/ls scripts/analysis/limit_set.c -lm
    for p in 11 13 17 19 23 29 31 37 41 43; do /tmp/ls $p 0 3 0 W/all_$p.bin; ONLYAB=1 /tmp/ls $p 0 3 0 W/ab_$p.bin; done
    for p in 19 23 29; do /tmp/ls $p 0 4 0 W/all4_$p.bin; ONLYAB=1 /tmp/ls $p 0 4 0 W/ab4_$p.bin; done
    python3 scripts/analysis/consistency_wsearch.py 200000 W/w.pkl
    python3 scripts/analysis/consistency_compare.py . W/w.pkl W W/rows.pkl
