# Data for es-census.md (Brief 137)

Build: `gcc -O3 -march=native -o census census.c -lm; gcc -O3 -march=native -o direct direct.c -lm`
(headers `common.h`, `rho.h` copied from `es-scout-data/`). Python 3, standard library only.

| file | what |
|---|---|
| `census.c` | the enumerator. `census full EB EI DUMPE EM` (complete, both types; p < 10⁹), `census big EB EI DUMPE EM` (Type II complete, Type I complete for e ≤ EI), `census mt E E 0 E` (only e ≤ E, both types, for the main term; any n ≡ 1 mod 24). Prints `P` lines (counts), `M` lines (W, M^R, M^J summed over e ≤ cut, per kind) and `S p type a b c d e` lines (solutions with e ≤ DUMPE; type 2 = II, 1 = I) |
| `direct.c` | independent check: classical search over the least denominator x and the divisors of (px)²; prints `D p f fI fII` |
| `analyse.py` | all statistics in the note; writes `summary.txt` |
| `hard-1e5.txt`, `hard-1e6.txt` | all hard primes < 10⁵ (273) and < 10⁶ (2,370) |
| `direct-1e5.txt`, `full-1e5.out` | the cross-check below 10⁵ (0 mismatches) |
| `full-1e6a.out.gz`, `full-1e6b.out.gz` | exact census of all hard primes < 10⁶ (odd/even lines of `hard-1e6.txt`), every solution listed (`full 1000000 10000 1e8 1999`) |
| `top200.txt`, `big-top200.out.gz` | the 200 hardest primes < 10¹⁰ (from `es-scout-data/`), every Type II solution and every Type I solution with e ≤ 20,000 (`big 1000000 20000 1e11 1999`) |
| `make_matched.py`, `matched.tsv`, `matched.txt` | matched control: 10 random hard primes (seed 137) within 2% of each top-200 prime (window widened for the smallest ones) |
| `big-matcheda.out.gz`, `big-matchedb.out.gz` | the same run on the 2,000 controls (solutions dumped for e ≤ 2,000 only) |
| `sq-1e9.txt`, `sq-mt.out.gz` | Brief 131's 2,995 squares; W, M^R, M^J for every e ≤ 9,999, both kinds (all 0) |
| `summary.txt` | output of `analyse.py` |

Reproduce (2 cores; times on this machine): `./direct < hard-1e5.txt` (4 s); `./census full 1000000 100000 0 103 < hard-1e5.txt`
(45 s); the 10⁶ census in two halves (≈ 20 min each with both cores busy); top 200 (≈ 2 min); controls in two halves
(≈ 15 min each); squares (≈ 3 min). `gunzip -k *.gz` before `python3 analyse.py`.
