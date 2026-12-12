# Hard cores H_p (computed)

**Status: everything below is COMPUTED by `scripts/analysis/hard_cores.py` (search guide). Nothing here is proved in Lean.** "No reason" means `frontier.has_reason` (as `gen_tree.py`) found no divisor, Type I/II congruence witness or Elsholtz–Tao family at that modulus. It does not mean that no identity exists.

## Definition

For a prime p > 7, H_p is the set of classes r mod 840·p such that r mod 840 ∈ {1, 121, 169, 289, 361, 529}, r is not the square of a unit mod 840·p, and `has_reason(840·p, r)` is false. Mordell's six are unit squares mod 840, so the non-squares are the lifts with r mod p a non-residue (r ≡ 0 mod p has the divisor reason): 6·(p−1)/2 = 3(p−1) candidates.

Refinement by an extra prime q: a reason at a modulus dividing 840·p also holds for every lift, so the core at 840·p·q is found among the q·|H_p| lifts of H_p. Only witness and family moduli divisible by q^(v_q(840p)+1) are new, and they are passed as `need`. Every lift is a non-residue mod p, so none of them is a unit square.

Reproduce: `python3 scripts/analysis/hard_cores.py 61 2,3,5,7,11,13,17 notes/hard-cores.json` (about 3 min on 2 cores, mostly the chains). The full residue lists of every H_p and of every refinement are in `notes/hard-cores.json`.

## Summary (computed)

- **H_p is never empty** for 11 ≤ p ≤ 61. A core-only run (`core(p)`, no refinements) also finds it non-empty for every prime 67 ≤ p ≤ 151.
- **|H_p| against p:** 4, 4, 4, 5, 12, 28, 13, 37, 54, 54, 30, 56, 68, 114 for p = 11, …, 61. The share of candidates left hard rises from about 0.1 (p ≤ 19) to 0.63 at p = 61 and stays around 0.5–0.75 for p up to 151 (core-only run). The count is not monotone. p = 31 and 47 dip well below their neighbours, and so do 23 and 71, which are ≡ 7 mod 8 like them (heuristic note under Patterns).
- **Refinement by one more prime q never empties a core here.** Absolute counts grow at every step. As a share of the q·|H_p| lifts: a new prime q ∈ {11, 13, 17} leaves 16–52% hard, while raising the power of q ∈ {2, 3, 5, 7} in the modulus leaves 42–100% (q = 2 often leaves 90–100%). Chaining ×2, ×3, ×5, ×7 leaves 9–77% of the lifts at 840·210·p, and the share is larger for larger p. Chaining the next two primes after p leaves 4–52% (p = 11: 33 of 4·13·17 = 884 lifts). On this evidence, extra primes thin the core as a fraction, and new primes much more than higher prime powers, but none empties it.
- **Every class mod 840 occurs**, but r ≡ 1 mod 840 is the most common in every H_p (126 of 469 classes over p = 11..61). Some classes are absent for particular p, e.g. 121, 289 and 529 for p = 17, and 361 for p = 59.

## Patterns (computed; the explanations are heuristic)

1. **Inversion mod p.** For every prime 11 ≤ p ≤ 151 (32 primes), the set S_p = {r mod p : r ∈ H_p} is closed under s ↦ s⁻¹ mod p. Example: S_11 = {2, 6}, and 2·6 ≡ 1. A finer symmetry does **not** hold in general. H_p is closed under r ↦ r⁻¹ mod 840·p only for p = 11, 13, 17, 23, 61, 67, 83, 139, 149. For most p no permutation of the six classes mod 840 combined with s ↦ s⁻¹ maps H_p to itself, and the counts of s and s⁻¹ in H_p usually differ. The symmetry appears to hold only at the level of the residue mod p. I have no explanation. It is an observation, not a theorem.
2. **Small negative residues are never hard.** If −k mod p is a non-residue for k ∈ {1, 2, 3, 4, 7, 8, 15} (powers of 2 and 2^j − 1), then no class with r ≡ −k mod p is in H_p, for any p from 11 to 151 (15–17 primes per k). Every other k ≤ 40 occurs in some core. Heuristic: Type II congruences n ≡ −e and the families with small a, d (for example II3: n + 4a²d + e ≡ 0) cover these classes at moduli 4·2^j·p. That is a guess, not checked by hand.
3. **Legendre symbols of r + k show no bias.** For k = 1..12, P[(r + k | p) = −1] over H_p (p = 11..151) is 0.49–0.53, compared with 0.49–0.50 over all candidates. So the shifted Legendre symbols do not visibly separate the core.
4. **The residue 2.** s = 2 is in S_p for every p ≡ ±3 mod 8 up to 61 (the primes where 2 is a non-residue), and so is 1/2 = (p+1)/2 (by item 1).
5. **p ≡ 7 mod 8 tends to be smaller** up to p = 71 (shares 0.18, 0.14, 0.22, 0.26 at p = 23, 31, 47, 71, against 0.33–0.45 at neighbouring primes). For such p, −1, −2, −4, −8 are all non-residues, so item 2 removes them. This is heuristic, and the effect fades by p = 79 (0.50).

## Disagreement with the values in the brief

The brief gave H_13 = {3361} and |H_23| = 11. This computation gives H_13 = {2641, 3361, 4201, 9601} and |H_23| = 12. H_11, H_17 and H_19 agree exactly. The values here do not change when the `need` shortcut is switched off (`need=1`) or when the family cap is removed (`FAMCAP` effectively unbounded). As a consistency check, H_11 refined by 13 together with H_13 refined by 11 gives 12 classes mod 120,120. These contain all 9 classes that the Lean theorem `salez_120120` lists, and the other 3 (77281, 79081, 90721) are covered by deeper splits of that theorem's tree. So the data agree with what is proved. The earlier H_13 and H_23 probably came from a different definition or setting, and that should be checked before anyone relies on either set.

## Table: |H_p| and one-prime refinements

Column q: |H at 840·p·q|. The figure in brackets is the share of the q·|H_p| lifts that stay hard.

| p | candidates | \|H_p\| | \|H_p\|/cand | q=2 | q=3 | q=5 | q=7 | q=11 | q=13 | q=17 |
|---|---|---|---|---|---|---|---|---|---|---|
| 11 | 30 | 4 | 0.13 | 6 (75%) | 6 (50%) | 16 (80%) | 20 (71%) | — | 10 (19%) | 14 (21%) |
| 13 | 36 | 4 | 0.11 | 4 (50%) | 5 (42%) | 11 (55%) | 26 (93%) | 7 (16%) | — | 32 (47%) |
| 17 | 48 | 4 | 0.08 | 8 (100%) | 7 (58%) | 15 (75%) | 24 (86%) | 10 (23%) | 12 (23%) | — |
| 19 | 54 | 5 | 0.09 | 10 (100%) | 8 (53%) | 23 (92%) | 32 (91%) | 18 (33%) | 24 (37%) | 32 (38%) |
| 23 | 66 | 12 | 0.18 | 12 (50%) | 18 (50%) | 48 (80%) | 74 (88%) | 32 (24%) | 44 (28%) | 73 (36%) |
| 29 | 84 | 28 | 0.33 | 56 (100%) | 75 (89%) | 120 (86%) | 188 (96%) | 114 (37%) | 125 (34%) | 206 (43%) |
| 31 | 90 | 13 | 0.14 | 25 (96%) | 26 (67%) | 58 (89%) | 81 (89%) | 74 (52%) | 80 (47%) | 97 (44%) |
| 37 | 108 | 37 | 0.34 | 50 (68%) | 99 (89%) | 180 (97%) | 235 (91%) | 160 (39%) | 217 (45%) | 247 (39%) |
| 41 | 120 | 54 | 0.45 | 101 (94%) | 133 (82%) | 232 (86%) | 360 (95%) | 259 (44%) | 292 (42%) | 397 (43%) |
| 43 | 126 | 54 | 0.43 | 92 (85%) | 142 (88%) | 261 (97%) | 355 (94%) | 262 (44%) | 278 (40%) | 392 (43%) |
| 47 | 138 | 30 | 0.22 | 57 (95%) | 56 (62%) | 134 (89%) | 199 (95%) | 162 (49%) | 162 (42%) | 214 (42%) |
| 53 | 156 | 56 | 0.36 | 97 (87%) | 162 (96%) | 244 (87%) | 381 (97%) | 253 (41%) | 264 (36%) | 416 (44%) |
| 59 | 174 | 68 | 0.39 | 131 (96%) | 162 (79%) | 304 (89%) | 447 (94%) | 357 (48%) | 396 (45%) | 490 (42%) |
| 61 | 180 | 114 | 0.63 | 210 (92%) | 325 (95%) | 536 (94%) | 776 (97%) | 456 (36%) | 634 (43%) | 895 (46%) |

## Chained refinements

Sizes after refining successively by 2, 3, 5, 7 (final modulus 840·p·210), and by the next two primes after p. The share is final size / (|H_p|·product of the q's).

| p | \|H_p\| | ×2, ×3, ×5, ×7 | share at 840·210·p | next primes | sizes | share |
|---|---|---|---|---|---|---|
| 11 | 4 | 6, 8, 30, 140 | 16.7% | [13, 17] | 10, 33 | 3.7% |
| 13 | 4 | 4, 5, 13, 79 | 9.4% | [17, 19] | 32, 155 | 12.0% |
| 17 | 4 | 8, 14, 53, 304 | 36.2% | [19, 23] | 28, 262 | 15.0% |
| 19 | 5 | 10, 15, 66, 418 | 39.8% | [23, 29] | 49, 755 | 22.6% |
| 23 | 12 | 12, 18, 72, 436 | 17.3% | [29, 31] | 151, 1902 | 17.6% |
| 29 | 28 | 56, 150, 642, 4187 | 71.2% | [31, 37] | 438, 8908 | 27.7% |
| 31 | 13 | 25, 44, 176, 1060 | 38.8% | [37, 41] | 290, 7716 | 39.1% |
| 37 | 37 | 50, 143, 689, 4292 | 55.2% | [41, 43] | 981, 25954 | 39.8% |
| 41 | 54 | 101, 247, 1042, 6885 | 60.7% | [43, 47] | 1492, 40074 | 36.7% |
| 43 | 54 | 92, 239, 1140, 7410 | 65.3% | [47, 53] | 1482, 46824 | 34.8% |
| 47 | 30 | 57, 107, 439, 2889 | 45.9% | [53, 59] | 967, 35803 | 38.2% |
| 53 | 56 | 97, 277, 1218, 8239 | 70.1% | [59, 61] | 2180, 98133 | 48.7% |
| 59 | 68 | 131, 310, 1338, 8658 | 60.6% | [61, 67] | 3140, 144869 | 52.1% |
| 61 | 114 | 210, 586, 2728, 18450 | 77.1% | [67, 71] | 5283, 226662 | 41.8% |

## Split by r mod 840

| p | 1 | 121 | 169 | 289 | 361 | 529 |
|---|---|---|---|---|---|---|
| 11 | 2 | 1 | 0 | 0 | 1 | 0 |
| 13 | 2 | 1 | 0 | 0 | 1 | 0 |
| 17 | 2 | 0 | 2 | 0 | 0 | 0 |
| 19 | 4 | 0 | 0 | 0 | 1 | 0 |
| 23 | 2 | 2 | 2 | 2 | 2 | 2 |
| 29 | 8 | 4 | 8 | 4 | 2 | 2 |
| 31 | 8 | 4 | 0 | 0 | 1 | 0 |
| 37 | 8 | 7 | 3 | 6 | 7 | 6 |
| 41 | 14 | 9 | 7 | 7 | 9 | 8 |
| 43 | 14 | 7 | 10 | 5 | 10 | 8 |
| 47 | 8 | 0 | 8 | 0 | 6 | 8 |
| 53 | 12 | 3 | 11 | 9 | 10 | 11 |
| 59 | 18 | 14 | 16 | 13 | 0 | 7 |
| 61 | 24 | 19 | 18 | 17 | 19 | 17 |

## Residues

- **H_11** (4): 2041, 2521, 3361, 5161
  - r mod 11: 2, 6
- **H_13** (4): 2641, 3361, 4201, 9601
  - r mod 13: 2, 7
- **H_17** (4): 2521, 5209, 10921, 11089
  - r mod 17: 5, 7
- **H_19** (5): 2521, 4201, 5881, 8401, 10441
  - r mod 19: 2, 3, 10, 13
- **H_23** (12): 1201, 1969, 2521, 4729, 6169, 6721, 8929, 10249, 13561, 14449, 16321, 17761
  - r mod 23: 5, 14
- **H_29** (28): 1801, 2641, 2881, 6049, 7729, 10249, 10921, 11089, 11929, 12601, 13609, 13729, 15121, 15961, 16489, 16801, 17089, 17809, 18481, 18601, 18649, 21289, 21361, 21961, 22129, 22369, 22681, 23521
  - r mod 29: 2, 3, 8, 10, 11, 12, 15, 17
- **H_31** (13): 1801, 2041, 2641, 3361, 9241, 10081, 11761, 14281, 14401, 20161, 21841, 21961, 24361
  - r mod 31: 3, 6, 11, 12, 13, 17, 21, 26
- **H_37** (37): 1129, 1201, 1969, 2041, 2641, 3361, 3529, 4201, 5569, 6409, 7081, 7561, 8401, 9529, 10921, 12049, 12889, 13561, 13969, 14401, 15961, 17329, 18001, 18169, 18841, 21121, 21289, 22849, 24481, 25321, 25561, 25729, 26209, 26401, 26881, 27721, 28681
  - r mod 37: 2, 6, 8, 13, 14, 17, 19, 20, 24, 31
- **H_41** (54): 1201, 2641, 2881, 3529, 4201, 4729, 6001, 6049, 7081, 7561, 7681, 8089, 9361, 9601, 10921, 11041, 11089, 12601, 14281, 14569, 15481, 15961, 16249, 16321, 16489, 17641, 17929, 18169, 18601, 18841, 19441, 19489, 21169, 21841, 22369, 23209, 23521, 23881, 24361, 25321, 25489, 25729, 26041, 26161, 26329, 30241, 30409, 30769, 31081, 31249, 32209, 32281, 33049, 33601
  - r mod 41: 3, 6, 7, 11, 12, 13, 14, 15, 17, 19, 22, 24, 28, 29
- **H_43** (54): 1969, 2521, 3361, 3529, 3889, 4201, 4369, 4561, 5401, 5569, 5881, 6049, 6409, 7681, 8089, 8521, 9361, 9529, 11209, 11761, 12289, 12601, 12961, 14281, 15961, 16921, 18649, 18841, 19009, 19441, 19681, 19849, 20161, 20329, 21361, 24529, 25201, 25321, 25489, 26041, 26209, 27049, 27241, 27721, 28081, 28729, 29761, 30241, 31201, 32929, 33601, 33889, 34129, 35641
  - r mod 43: 2, 3, 5, 7, 8, 12, 18, 19, 22, 26, 27, 29, 30, 33, 34, 37
- **H_47** (30): 1201, 2689, 4729, 6049, 8089, 8761, 9241, 11929, 12601, 13609, 13969, 17329, 18481, 20521, 21169, 21841, 22009, 23209, 23881, 24889, 27721, 29401, 32449, 32929, 33121, 33289, 36289, 36961, 37801, 39001
  - r mod 47: 5, 10, 13, 19, 26, 29, 33, 38
- **H_53** (56): 1009, 1969, 2041, 2689, 2881, 3361, 3889, 4201, 4561, 5161, 7081, 7849, 8401, 9241, 9601, 10249, 10921, 12049, 13441, 13729, 15481, 15649, 15961, 16921, 19849, 20689, 21361, 21841, 22009, 22369, 22969, 24889, 26041, 26209, 27049, 27409, 27721, 28681, 28729, 30601, 31249, 33769, 33961, 34729, 35809, 36961, 37489, 38929, 39169, 39649, 39769, 40321, 40849, 41449, 42169, 42361
  - r mod 53: 2, 3, 5, 8, 14, 18, 19, 20, 22, 27, 32, 34, 39, 41
- **H_59** (68): 1009, 1129, 1801, 2521, 2689, 3649, 5881, 6049, 6169, 7681, 7849, 8569, 9241, 9529, 10921, 12049, 12601, 13561, 15289, 15409, 15961, 16081, 17089, 17761, 17809, 18481, 19441, 20329, 21841, 21961, 22009, 23689, 23809, 24889, 25201, 25321, 26209, 27001, 27409, 27721, 29569, 30241, 30409, 30769, 31249, 31921, 33289, 33601, 33721, 34729, 36121, 36409, 36649, 37489, 37921, 37969, 38089, 39481, 40321, 41161, 41449, 44641, 45049, 45529, 46321, 47881, 48001, 48889
  - r mod 59: 2, 6, 8, 10, 11, 13, 14, 24, 30, 31, 32, 33, 34, 37, 38, 40, 43, 50
- **H_61** (114): 1009, 1129, 1801, 1969, 2041, 2641, 3361, 4321, 4729, 5161, 5209, 5401, 5569, 6001, 6169, 6721, 7729, 8089, 8401, 8569, 8929, 9361, 9601, 10441, 10921, 12049, 12121, 12289, 12601, 12889, 12961, 13441, 14281, 15409, 15649, 15961, 16249, 16921, 17761, 18001, 18649, 19441, 19609, 19849, 20161, 21001, 21169, 21361, 22369, 22681, 22849, 22969, 23041, 23209, 23689, 24529, 25201, 26041, 26209, 27169, 27241, 28081, 28681, 28921, 29689, 30361, 30409, 31081, 31249, 31921, 32881, 33289, 33601, 34441, 34561, 34801, 35281, 35401, 35449, 35641, 35809, 36241, 37321, 37489, 37921, 38329, 38641, 39169, 39841, 40609, 40681, 41329, 42001, 42169, 42961, 43129, 44641, 44689, 44809, 45049, 45529, 45649, 45721, 45889, 46201, 46489, 46561, 47041, 48001, 48169, 48721, 48889, 49561, 50089
  - r mod 61: 2, 6, 7, 8, 10, 11, 17, 18, 21, 23, 24, 28, 29, 31, 32, 33, 35, 37, 40, 43, 44, 50, 51, 55
