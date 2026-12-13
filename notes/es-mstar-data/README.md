# Data for es-mstar.md (Brief 134)

Build: `gcc -O3 -march=native -o k5 k5.c -lm; gcc -O3 -march=native -o k6 k6.c -lm; gcc -O3 -o gen gen.c -lm`
(headers `common.h`, `rho.h`, copied from `es-scout-data/`). `pip install sympy` for `err.py`. `gunzip -k *.gz` first.

| file | what |
|---|---|
| `k5.c` | per input n: least prime e with S_e > 0 and M\*_fail (Σ M_e over prime e below it), same for general a (Mg) and for all e ≡ 3 mod 4 (Jacobi M^J, and the all-real-character M^full), then cumulative S, M\* at T = 11 … 103 (columns in the source header) |
| `k6.c` | all e ≡ 3 mod 4 up to EMAX in buckets: S, M^J, M^full, LB (2/φ(e) at admissible e), M^T (M^J over divisors ≥ e − 1) |
| `err.py` | Err by character order and factorisation shape on cells with M_e > 0 (prime e ≤ 103) |
| `analyse.py`, `increments.py`, `analyse_k6.py` | summaries → `summary-k5.txt`, `summary-increments.txt`, `summary-k6.txt` |
| `hard-1e10.txt`, `hard-1e11.txt.gz`, `hard-9e11.txt.gz` | random hard primes: `gen 10000000000 10050000000 10`, `gen 100000000000 100500000000 12`, `gen 900000000000 900500000000 12` |
| `ext-1e11.txt`, `ext-1e12.txt.gz`, `records.txt` | the 10,349 extremes < 10¹¹, the 94,923 extremes of 10¹¹–10¹², record primes (+ 126,356,967,361) |
| `k5-*.tsv(.gz)` | k5 outputs (EMAX 400 for random, 2000 for extremes/records, 200 for squares). Not committed (regenerate in about a minute each): random 10¹¹, 9·10¹¹ and the full 10¹¹–10¹² extremes; `k5-ext-1e12-top.tsv` keeps the 80 rows with M\*_fail ≥ 6 |
| `k6-rand.tsv`, `k6-hard.tsv` | k6, EMAX 10⁵: 303 random hard p near 10¹¹ (`k6-in-rand.txt`), the 150 with the largest M\*_fail at 10¹¹–10¹² (`k6-in-hard.txt`) |
| `err-hard.txt`, `err-rand.txt` | err.py on `err-in-hard.txt` (40 largest M\*_fail, 10¹²) and `err-in-rand.txt` (60 random near 9·10¹¹) |

Reproduce: `./k5 400 < hard-1e11.txt > k5-hard-1e11.tsv` (likewise 9e11, 1e10), `./k5 2000 < ext-1e12.txt > k5-ext-1e12.tsv`
(also ext-1e11, records), `./k5 200 < ../es-scout-data/sq-1e9.txt > k5-sq-1e9.tsv`, `./k6 100000 < k6-in-rand.txt > k6-rand.tsv`
(about 2 min), then the three analysis scripts on those files and `python3 err.py err-in-hard.txt 103`.
Every run is under 3 minutes on 2 cores.
