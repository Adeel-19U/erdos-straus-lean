# Brief 103 (E7) scripts: literature pass 3

All exact rational arithmetic (Python 3, numpy for the sieve). Guides, not proofs.

* `bff_scan.py LIM` — for every odd n ≤ LIM with σ(n) ≥ 2n, the Berger–Felzenbaum–Fraenkel necessary conditions
  f(x̄) ≥ 2 (Acta Arith. 45 (1986), Theorem) and g(w̄, z̄) ≥ 2 (Acta Arith. 48 (1987), Theorem, needs ω ≥ 5), primes
  labelled increasingly. Prints the survivors. 10⁷: 4 s; 10⁸: 47 s; 2.2·10⁸: 2 min, ~2.5 GB.
* `bff_funcs.py` — f and g (formulas checked against the scanned pages).
* `bffsearch.py B K` — survivors ≤ B among n whose primes are the first K odd primes (heuristic locator).
* `bffperm.py n…` — g minimised over all labelings of the five special primes (increasing labeling is optimal on the
  tested n).
* `hnchain.py` — Hough–Nielsen Theorem 3 chain with weights 1/(p−1): from 3 it holds through 11 (ρ = 1/32), fails at
  13; from 5 it holds through 619, fails at 631 (reproduces HN §2's "5 to 631").
* Outputs: `outputs_small.out`, `bff_2.2e8.out`.
