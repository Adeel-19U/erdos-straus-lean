# Data for `notes/fable-es.md` (prompt `fable-es`, 2026-12-14)

Build (2 cores, everything under 3 minutes per run):

    gcc -O3 -march=native -o pent pent.c -lm
    gcc -O3 -march=native -o pent_exist pent_exist.c -lm
    gcc -O3 -march=native -o hex_sq hex_sq.c -lm
    gcc -O3 -march=native -o d1 d1.c -lm
    gcc -O3 -march=native -o classno classno.c -lm
    pip install sympy numpy          # for the Python checks

All arithmetic is exact (64-bit integers with `__int128` checks, or Python integers / `Fraction`). Search programs
enumerate complete sets; nothing is a probabilistic sieve.

| file | what | command | output |
|---|---|---|---|
| `pent_check.py` | brute-force T_n, n ≡ 1 (mod 4): relations (P), the parity pattern, the 20 classes mod 4, the five identities of §1.2 for m = 2..9, the Jacobi form for z even, squares, the divisibility by 3 of §1.4 | `python3 pent_check.py 6000` | `pent_check.out` |
| `props_check.py` | Lemma J, all five cases of Proposition S, no integral rotation (§3.1) | `python3 props_check.py 4000` | `props_check.out` |
| `pent.c` | complete T_n for all n ≡ 1 (mod 4) below LIMIT (MODE 0) or Mordell classes only (MODE 1): relations, 2-adic criterion, every decomposition 4/n, class counts mod 4 | `./pent 0 200000 200000`, `./pent 0 3000000 100000` (61 s) | `pent-0-2e5.out`, `pent-0-3e6.out` |
| | (the files `pent-primes-0.tsv`, `pent-nogood-0.txt`, `pent-notype-0.txt` in this directory are from `./pent 0 20000 20000`, the input of `relations.py`) | | |
| `pent_exist.c` | first good point by increasing x, exact "none" when T_n is exhausted; with third argument 1 also the three kinds | `./pent_exist 5 1000000000` (62 s), `./pent_exist 5 1000000000 1` (177 s) | `pent_exist-1e9.out`, `pent_exist-types-1e9.out`, `pent_exist-notype.txt` |
| `pent_hard.py` | the same search on a list of n (sympy factorisation), for the hardest primes above 10⁹ | `python3 pent_hard.py ../es-scout-data/top200.txt`, `… hard-e1ge39.txt` | `pent_hard-top200.out`, `pent_hard-e1ge39.out` |
| `hex_check.py` | all decompositions of 1/n by brute force against all hexagon friezes of both types: integrality, 15 Ptolemy relations, vectors, Theorem 2 | `python3 hex_check.py 1300 9 25 49 81 105 121 169 225 289 361 441 529 625 841 961 1225 1369` (63 s) | `hex_check.out` |
| `slice_check.py` | the good points of T_p give exactly the decompositions of the primitive hexagon friezes with 4 \| D and (min(a, b) = 1 or c = 1); the table of §1.1 | `python3 slice_check.py 800` | `slice_check.out` |
| `hex_sq.c` | complete enumeration of the friezes with 4 \| D (all witnesses, every a) for given n: the square test for the hexagon, and a cross-check with Brief 137 | `./hex_sq 6355441 11296321 17648401 34586161`; `./hex_sq $(odd squares 9..998001)`; `./hex_sq $(hard primes < 10⁵)`; `./hex_sq 4545 105 288 336` | `hex_sq-p840.out`, `hex_sq-odd.out`, `hex_sq-census.out`, `hex_sq-known.out` |
| `classno.c` | h(−4kp) by counting reduced forms | `awk '{print $1}' pent-primes-0.tsv \| ./classno 1 2 3 5 6 7 10 > classno.tsv` | `classno.tsv` |
| `relations.py` | §3.2: exact rank mod two primes of [class counts, 1, class numbers, divisor functions]; parities; census parities | `python3 relations.py 20000` | `relations.out` |
| `d1.c` | §3.3: all d = 1 Type II solutions of every prime p ≡ 1 (mod 4) below LIMIT, with the identities of Proposition H asserted; Euler product for L(1, χ₋₄ₚ) | `./d1 10000000` (77 s) | `d1-1e7.out`, `d1-none.txt` (the 160 primes with none), `d1-primes.tsv` (not committed, 7.5 MB) |
| `propH_check.py` | brute force: d = 1 solutions = forms [A, B, C] with 4 \| B, A ≡ −1 (mod B) = CM points in the region R (Proposition H); no Type I solution with D = 4 | `python3 propH_check.py 1500` | `propH_check.out` |
| `d1_analyse.py` | N₁ against L·(log p)²/(2π²) by range and by L | `python3 d1_analyse.py` | `d1_analyse.out` |

Square test: `pent_exist-1e9.out` (all 15,810 odd squares below 10⁹: no good point), `hex_sq-p840.out` (squares of the
primes 2521, 3361, 4201, 5881 ≡ 1 mod 840: no witness of either type), `hex_sq-odd.out` (all odd squares s², 3 ≤ s ≤ 999).
Hardest primes: `pent_hard-top200.out`, `pent_hard-e1ge39.out`.
