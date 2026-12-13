# Data for es-scout.md (Brief 131)

Build: `gcc -O3 -march=native -o k4 k4.c -lm; gcc -O3 -march=native -o k1 k1.c -lm; gcc -O3 -march=native -o gen gen.c -lm`
(headers `common.h`, `rho.h`). Everything runs in under a minute on 2 cores.

| file | what |
|---|---|
| `gen.c` | `gen lo hi k` prints every k-th hard prime (Mordell's six classes mod 840) in [lo, hi); `gen lo hi 1 sq` prints the squares s² with gcd(s, 210) = 1 |
| `k4.c` | C2 test: for each input n and each prime e ≡ 3 (mod 4) ≤ EMAX, both kinds, S = #{d \| N : d ≡ −1 (mod e)}, M\* = Σ (τ(N′) − Σ_{d\|N′}(d/e))/(e − 1) and M0 = Σ τ(N′)/(e − 1) (N′ = e-free part); cumulative at T = 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103 |
| `k1.c` | C1 test: q₀ = least prime non-residue mod p, e1 = least e with an a = 1 condition, e_seed = least e ≤ EMAX with a divisor d ≡ −1 (mod e), q₀ \| d |
| `hard-1e9.txt.gz`, `k4-hard-1e9.tsv.gz` | 50,065 hard primes in [10⁹, 1.1·10⁹) (every third) and their k4 output (EMAX = 103) |
| `sq-1e9.txt`, `k4-sq-1e9.tsv` | 2,995 squares in [10⁹, 2·10⁹); all S and M\* are 0 |
| `top200.txt`, `hard-e1ge39.txt`, `k4-top200.tsv`, `k4-e1ge39.tsv` | the hardest primes from `he-records-data/` |
| `dec-1e{6..9}.txt.gz`, `k4-dec-1e6.tsv.gz` | about 40,000 hard primes per decade [10^d, 2·10^d) (all of them at 10⁶ and 10⁷; every second one at 10⁸ and 10⁹); the k4 outputs for 10⁷–10⁹ are not committed (14 MB; `./k4 103 < dec-1eD.txt > k4-dec-1eD.tsv` regenerates each in seconds) |
| `k1-sample.txt`, `k1-hard-1e9.tsv`, `k1-top200.tsv` | C1 output, EMAX = 20,000: p, q₀, e1, e_seed (−1 = none), kind |
| `analyse_k4.py`, `analyse_more.py` | analysis; outputs `summary-calibration.txt`, `summary.txt` |

Large files are gzipped (`gunzip -k *.gz` before rerunning the analysis). Reproduce: `./k4 103 < hard-1e9.txt > k4-hard-1e9.tsv` (likewise for the other inputs), `./k1 20000 < k1-sample.txt`,
then `python3 analyse_more.py > summary.txt` and `python3 analyse_k4.py k4-hard-1e9.tsv > summary-calibration.txt`.
