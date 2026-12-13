# How many hard primes does a Lean theorem already cover? (Brief 71)

Branch `delegate/g-share` (from `research-notes`), 2026-12-13. Everything below is **computed** unless
labelled otherwise. "Hard primes" = primes p < 10¹⁰ with p mod 840 ∈ {1, 121, 169, 289, 361, 529}
(Mordell's classes; all ≡ 1 mod 24): **14,215,707** of them, the same count per decade as
`per-prime-data/decades.tsv` (Brief 15).

Two Lean theorems on main are applied to each p's residues:

- **G** = `G_general` (`optimality/Optimality/GGeneral.lean`) [Lean]: for every prime ℓ ≥ 5 and every
  n ≡ 1 (mod 24) with n mod ℓ ∈ `gSet ℓ`, ES n. Write ℓ(p) for the least prime ℓ with p mod ℓ ∈ G_ℓ.
- **S7** = `salez_892371480` [Lean]: ES n for every n that is neither a unit square mod 892,371,480
  nor in one of the 2,720 classes of `salez7Listed`. "Salez-7 left" below = p in one of those classes
  (the theorem does not apply).

## The plain number

| covered by a Lean theorem applied to p's residues | share of hard primes < 10¹⁰ |
|---|---|
| S7 alone | 96.84 % |
| G with ℓ ≤ 61 (`G_table_ℓ`) | 93.96 % |
| S7 or G with ℓ ≤ 61 | 99.235 % (108,720 left) |
| S7 or G with ℓ ≤ 1000 | 99.9912 % (1,251 left) |
| S7 or G with ℓ ≤ 10⁴ | **99.99980 %** (29 left) |
| G at any ℓ | all but 1 prime (p = 40,238,641, §3) |

So, of the 14.2 million hard primes below 10¹⁰, all but 29 get ES from a Lean theorem through one
residue (mod 892,371,480 or mod a prime ℓ ≤ 10⁴), and all but one through G at some prime ℓ. The
shares are stable from 10⁷ on (tables below). This says nothing about the conjecture: Lean proves no
uncovered prime is covered later (S7's unit-square classes are not polynomially solvable,
`no_poly_of_unit_square`), and §3 is a prime that G never covers.

## 1. Share covered by G with ℓ ≤ L (exact counts; uncovered shown)

| p in | primes | left, ℓ ≤ 13 | left, ℓ ≤ 61 | left, ℓ ≤ 1000 | left, ℓ ≤ 10⁴ |
|---|---|---|---|---|---|
| [10³, 10⁴) | 27 | 11 (40.74%) | 0 (0%) | 0 (0%) | 0 (0%) |
| [10⁴, 10⁵) | 246 | 137 (55.69%) | 6 (2.439%) | 0 (0%) | 0 (0%) |
| [10⁵, 10⁶) | 2,097 | 1,228 (58.56%) | 107 (5.103%) | 4 (0.1907%) | 0 (0%) |
| [10⁶, 10⁷) | 18,143 | 10,552 (58.16%) | 952 (5.247%) | 8 (0.04409%) | 1 (0.005512%) |
| [10⁷, 10⁸) | 158,955 | 92,435 (58.15%) | 9,430 (5.932%) | 133 (0.08367%) | 5 (0.003146%) |
| [10⁸, 10⁹) | 1,408,113 | 821,197 (58.32%) | 84,585 (6.007%) | 1,096 (0.07783%) | 26 (0.001846%) |
| [10⁹, 10¹⁰) | 12,628,126 | 7,365,830 (58.33%) | 763,418 (6.045%) | 9,808 (0.07767%) | 198 (0.001568%) |
| **all p < 10¹⁰** | **14,215,707** | **8,291,390 (58.33%)** | **858,498 (6.039%)** | **11,049 (0.07772%)** | **230 (0.001618%)** |

Covered shares: 41.67 %, 93.96 %, 99.922 %, 99.9984 %. ℓ = 5, 7 never hit: G₅ = {2, 3} and
G₇ = {3, 5, 6} are non-residues, and Mordell's classes are squares mod 5 and mod 7. Quantiles of ℓ(p):
median 17, 90 % ≤ 47, 99 % ≤ 223, 99.9 % ≤ 857.

## 2. Left after also removing what S7 covers

| p in | Salez-7 left | and G misses ℓ ≤ 13 | ℓ ≤ 61 | ℓ ≤ 1000 | ℓ ≤ 10⁴ |
|---|---|---|---|---|---|
| [10³, 10⁴) | 0 (0%) | 0 (0%) | 0 (0%) | 0 (0%) | 0 (0%) |
| [10⁴, 10⁵) | 2 (0.813%) | 2 (0.813%) | 0 (0%) | 0 (0%) | 0 (0%) |
| [10⁵, 10⁶) | 31 (1.48%) | 31 (1.48%) | 3 (0.143%) | 0 (0%) | 0 (0%) |
| [10⁶, 10⁷) | 441 (2.43%) | 441 (2.43%) | 73 (0.402%) | 1 (0.00551%) | 0 (0%) |
| [10⁷, 10⁸) | 4,663 (2.93%) | 4,663 (2.93%) | 1,010 (0.635%) | 10 (0.00629%) | 1 (0.000629%) |
| [10⁸, 10⁹) | 43,807 (3.11%) | 43,807 (3.11%) | 10,369 (0.736%) | 120 (0.00852%) | 3 (0.000213%) |
| [10⁹, 10¹⁰) | 400,000 (3.17%) | 400,000 (3.17%) | 97,265 (0.77%) | 1,120 (0.00887%) | 25 (0.000198%) |
| **all p < 10¹⁰** | **448,944 (3.16%)** | **448,944 (3.16%)** | **108,720 (0.765%)** | **1,251 (0.0088%)** | **29 (0.000204%)** |

- The Salez-7-left share tends to (142,560 + 2,720)/4,561,920 = 3.185 % [paper: 1/32 of the Mordell-class
  units mod 892,371,480 are unit squares, i.e. 142,560, plus the 2,720 listed classes, out of
  6·φ(11·13·17·19·23) = 4,561,920 classes]. Observed 3.17 % in the last decade.
- No Salez-7-left prime has ℓ(p) ≤ 23 (computed; expected, since p mod ℓ for ℓ | 892,371,480 is fixed
  by p mod 892,371,480 and the Salez tree already uses those families). So G adds nothing to S7
  below ℓ = 29 and the two theorems overlap there.
- Among the Salez-7-left primes ℓ(p) runs larger: median 41, 90 % ≤ 109, 99 % ≤ 467, 99.9 % ≤ 1877.

## 3. The least ℓ: records, and the primes with none ≤ 10⁴

230 primes have no ℓ ≤ 10⁴ (29 of them Salez-7-left). For these, ℓ(p) was found by
`gshare_tail.py` (ℓ ≤ 10⁷) and `gshare_one.c` (direct test, no table); full list
`g-share-data/nohit-1e10.tsv`.

Records of ℓ(p) by decade (computed):

| p in | max ℓ(p), all hard primes | at p | max ℓ(p), Salez-7-left | at p |
|---|---|---|---|---|
| [10³, 10⁴) | 43 | 3,049 | — | — |
| [10⁴, 10⁵) | 647 | 43,969 | 31 | 48,049 |
| [10⁵, 10⁶) | 7,187 | 855,241 | 317 | 709,921 |
| [10⁶, 10⁷) | 49,697 | 3,523,969 | 1,049 | 7,183,201 |
| [10⁷, 10⁸) | **none** (next: 66,877) | 40,238,641 (37,316,161) | **none** | 40,238,641 |
| [10⁸, 10⁹) | 213,193 | 453,458,329 | 17,551 | 139,846,249 |
| [10⁹, 10¹⁰) | 541,631 | 5,762,398,321 | 319,439 | 3,853,392,481 |

Running records (p increasing): 1009 → 11, 1201 → 17, 2521 → 29, 3049 → 43, 21169 → 59, 21841 → 67,
39769 → 277, 43969 → 647, 331081 → 1259, 830041 → 1759, 855241 → 7187, 3523969 → 49697,
37316161 → 66877, 40238641 → none.

**p = 40,238,641 is in G_ℓ for no prime ℓ.** It is ≡ 121 (mod 840), Salez-7-left, and
`gshare_one.c` finds no ℓ ≤ 10⁹ with p mod ℓ ∈ G_ℓ [computed]. That is a complete search, by this
bound [paper, elementary]: if p mod ℓ ∈ G_ℓ via the row (k, a, b = (k/a)ℓ, e), put c = (a + b)/e.
- Type II (ℓ | p + e): c(p + e) = cp + a + b, so ℓ | cp + a. If ℓ > 2p then e ≥ ℓ − p > ℓ/2, so
  c < 2(a + b)/ℓ ≤ 2k/a + 2a/ℓ, c ≤ 12, and ℓ ≤ 12p + 6.
- Type I (ℓ | pe + 1): c(pe + 1) = p(a + b) + c, so ℓ | pa + c. Since e ≥ 4k − 1,
  c ≤ (a + kℓ)/(4k − 1) ≤ ℓ/3 + 2, so ℓ ≤ 6p + ℓ/3 + 2, ℓ ≤ 9p + 3.
So every hit has ℓ ≤ 13p < 6·10⁸. Hence G_general covers neither this prime nor (by the same bound)
any prime whose search to 13p is empty; S7 does not cover it either. (It has a witness, like every
hard prime < 10¹¹ [computed-bounded, Brief 15]; just not one of the shape ab = kℓ, k | 6, a | k.)
It is the only such prime < 10¹⁰ among the 230 [computed]: all others have ℓ(p) ≤ 541,631.

Reading [heuristic]: the decade records of ℓ(p) are about p^0.6–0.7 (7,187 ≈ p^0.65 at 855,241;
541,631 ≈ p^0.59 at 5.76·10⁹), consistent with `conditional.md` §2.1 (S(Y) ≈ 1.74 ln Y: the G route
needs ℓ up to a power of p). The share left at fixed L does not shrink with p (tables above), so no
fixed L covers almost all hard primes in a growing range; and 40,238,641 shows the G route has
outright exceptions, not only slow primes.

## Reproduce (about 3 minutes, 1 core)

```
python3 scripts/analysis/gshare_gsets.py 10000 gsets.txt <main>/optimality/Optimality/GTable.lean
    # G_ℓ for ℓ ≤ 10⁴ as Lean's gEnum/gSet; checks all 16 Lean gSet_eq_ℓ tables (ℓ ≤ 61); mean |G_ℓ| 14.04
# listed.txt: the 2,720 numbers of salez7Listed0..2 from <main>/ErdosStraus/Salez7/Base.lean
gcc -O3 -march=native -o gshare scripts/analysis/gshare.c -lm
./gshare 10000000000 gsets.txt listed.txt nohit.txt > gshare-1e10.txt      # 2 s
python3 scripts/analysis/gshare_tail.py nohit.txt 10000000 > tail.txt      # 2 min
gcc -O3 -o gshare_one scripts/analysis/gshare_one.c && ./gshare_one 40238641 0 1000000000   # 20 s
python3 scripts/analysis/gshare_check.py 100000000 Base.lean               # independent, p < 10⁸
```

Checks done: prime counts per decade equal Brief 15's `decades.tsv`; `gshare_check.py` (sympy primes,
G_ℓ by the note's −e / −1/e formula, unit squares by brute force) reproduces every count of
`gshare.c` for p < 10⁸ (`g-share-data/check-1e8.txt`); `gshare_one.c` reproduces ℓ(p) = 49,697 and
541,631 from the table route. The independent re-run of the S7/G counts above 10⁸ was done by Brief 91 (§4).

Files: `g-share-data/gshare-1e10.txt` (D = per-decade counts, H = histogram of ℓ(p), R = records),
`g-share-data/nohit-1e10.tsv` (the 230 primes, S7 flag, ℓ(p), 0 = none ≤ 10⁷), `g-share-data/check-1e8.txt`.

## 4. Independent re-run to 10¹⁰ (Brief 91)

Branch `delegate/g-share-check` (from `research-notes`), 2026-12-13. New code in `scripts/analysis/gcheck/`,
written from the Lean statements on main, without reading Brief 71's scripts (only its output files, for the
comparison at the end). **Computed.**

What was recomputed, and how it differs from Brief 71's route:
- **G_ℓ** (`gsets.c lit`): `gEnum`/`gSet` of `GTable.lean` transcribed loop for loop (e over `List.range (a+b+1)`,
  Type I residue by the first r in `List.range ℓ`, `getD 0`). It equals all 16 `gSet_eq_ℓ` Finsets of GTable.lean
  (`check_gtable.py`) and the divisor/inverse version (`gsets.c fast`) for every prime 5 ≤ ℓ ≤ 30,000; mean |G_ℓ| 14.04 for ℓ ≤ 10⁴.
- **S7** (`gcheck.c`): the hypothesis `hsq` of `salez_892371480` read literally: a bitmap of a·a mod 892,371,480 over
  every a < M prime to M (142,560 unit squares). The 2,720 classes are read from the theorem's own statement in
  `Solution.lean` (`extract_listed.py`; identical as a set to `salez7Listed0..2` in Base.lean). None of the
  listed classes is a unit square.
- **Hard primes**: sieved class by class (n = c + 840j, c ∈ {1, 121, 169, 289, 361, 529}), not a segmented sieve of all n.

**Result: everything matches.** Total 14,215,707 hard primes < 10¹⁰. All seven per-decade rows of `gshare-1e10.txt`
(D lines: N, S7-left, covered/left at ℓ ≤ 13, 61, 1000, 10⁴, Salez-7-left and left, max ℓ(p) and where, none) are
identical, so are the 15 record rows (R) and the histogram of ℓ(p) (H; Brief 71's file has one more row, `H 0 230 29`,
the "none ≤ 10⁴" bucket, which here is the `none` column). The 230 primes with no ℓ ≤ 10⁴ are the same, with the same
S7 flag, and the least ℓ found by `tail.c` (ℓ ≤ 10⁷, from `gsets fast`) equals `nohit-1e10.tsv` for all 230;
p = 40,238,641 again has none ≤ 10⁷. Nothing failed to match. Run time: about 5 s for the main count, 9 s for the tail.

**The Salez-7-left primes split** (unit square mod 892,371,480 vs one of the 2,720 listed classes; the two are disjoint):

| p in | hard primes | Salez-7-left | unit square | listed |
|---|---|---|---|---|
| [10³, 10⁴) | 27 | 0 | 0 | 0 |
| [10⁴, 10⁵) | 246 | 2 (0.813%) | 1 (0.407%) | 1 (0.407%) |
| [10⁵, 10⁶) | 2,097 | 31 (1.478%) | 30 (1.431%) | 1 (0.048%) |
| [10⁶, 10⁷) | 18,143 | 441 (2.431%) | 427 (2.354%) | 14 (0.077%) |
| [10⁷, 10⁸) | 158,955 | 4,663 (2.934%) | 4,567 (2.873%) | 96 (0.060%) |
| [10⁸, 10⁹) | 1,408,113 | 43,807 (3.111%) | 42,949 (3.050%) | 858 (0.061%) |
| [10⁹, 10¹⁰) | 12,628,126 | 400,000 (3.168%) | 392,433 (3.108%) | 7,567 (0.060%) |
| **all** | **14,215,707** | **448,944 (3.158%)** | **440,407 (3.098%)** | **8,537 (0.060%)** |

Limits [paper, as in §2]: unit squares 142,560/4,561,920 = 3.125 %, listed 2,720/4,561,920 = 0.0596 %. The listed
share is already at its limit from 10⁷; the unit-square share approaches 3.125 % from below (3.108 % in the last
decade), so 97.6 % of the Salez-7-left primes are unit squares, the classes no polynomial identity reaches
(`no_poly_of_unit_square`). All 29 primes left by both theorems (S7 and G with ℓ ≤ 10⁴), including 40,238,641, are unit squares; none is in a listed class.

Reproduce (from `scripts/analysis/gcheck/`, main checked out as `<main>`):

```
gcc -O2 -o gsets gsets.c && ./gsets 5 10000 lit > gsets.txt
python3 check_gtable.py <main>/optimality/Optimality/GTable.lean gsets.txt     # 16 tables, no mismatch
python3 extract_listed.py <main>/Solution.lean <main>/ErdosStraus/Salez7/Base.lean > listed.txt
gcc -O3 -march=native -o gcheck gcheck.c -lm && ./gcheck 10000000000 gsets.txt listed.txt nohit.tsv > check.txt   # 5 s, 1.1 GB
gcc -O2 -o tail tail.c && ./gsets 5 10000000 fast | ./tail nohit.tsv > tail.tsv                                  # 9 s
```

Files: `g-share-data/check-1e10-b91.txt` (D, R, H as in `gshare-1e10.txt`; SPLIT = the table above),
`g-share-data/tail-1e7-b91.tsv` (the 230 primes, S7 flag, least ℓ ≤ 10⁷, 0 = none).
