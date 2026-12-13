# Data for es-claims.md (Brief 136)

All exact integer arithmetic. Build: `gcc -O3 -march=native -o bradford bradford.c; gcc -O3 -march=native -o ed2 ed2.c`.
Python needs sympy (scripts/requirements.txt). Total run time about 4 minutes on 2 cores (small_checks.py is most of it).

| file | what |
|---|---|
| `mklists.py` → `hard_lt_1e6.txt` (2,370 hard p < 10⁶), `squares.txt` (685 s², s odd, gcd(s,210)=1, 11 ≤ s ≤ 2999) | inputs |
| `top200.txt` | copy of `es-scout-data/top200.txt` (the 200 hardest primes from `he-records-data/`) |
| `bradford.c` | Bradford 2602.11774 Lemmas 1–2: least m = 4k+3 ≤ MMAX firing; `./bradford 3000 strict < in`. Output: n, least m (0 = none), lemma, ℓ |
| `bradford_squares.txt` | literal form (ℓ, 4m−ℓ dividing n(n+m)): 682/685 squares fire, all via a factor of s |
| `bradford_squares_strict.txt`, `bradford_hard1e6.txt`, `bradford_top200.txt` | prime-shaped form (dividing n+m): squares 0/685; hard < 10⁶ 2,370/2,370 (max m 227); top200 200/200 (median 63, max 535) |
| `ed2.c` | Dyachenko 2511.07465 ED2 triples with δ ≤ DMAX: n, count, least c, its δ; `./ed2 1000 < in` |
| `ed2_squares.txt`, `ed2_hard.txt` | squares ≤ 9·10⁴: 0/68 with a triple; hard p ≤ 9·10⁴: 243/243 |
| `small_checks.py` → `small_checks.txt` | Negash Lemma 1(2) counterexamples; Negash eq. (5) = chart 4p+1 (hard < 10⁶: 960/2,370; squares 0/685); Mballa 2502.20935 Thm 1 (x₀ ≤ 50n): 31/300 hard, 80/150 squares |
