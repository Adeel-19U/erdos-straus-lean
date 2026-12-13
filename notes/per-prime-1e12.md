# Least witnesses for hard primes in [10¹¹, 10¹²) (Brief 42, done by the coordinating chat)

All numbers here are **computed** (exhaustive over the range) unless labelled. Program: Brief 15's
`scripts/analysis/least_witness.c` (Pcap 200,000, Ecap 100,000), streamed through
`scripts/analysis/aggregate_witness.awk`, run locally in 36 shards of 2.5·10¹⁰ (28 shards first, the last 8 in a second run; all 36 complete).
Data: `notes/per-prime-data/1e12/hist.tsv` (histograms), `extremes.tsv.gz` (every prime with least ab ≥ 1500, least
e ≥ 39, Mmin ≥ 20,000 or n₂ ≥ 67; 94,923 lines).

Columns as in `per-prime.md` §2: P = least ab over Type I and II witnesses (with −ab a non-residue), e = least e over
both kinds (any a), n₂ = least non-residue.

## 1. Table (continues per-prime.md §2.2)

| range | primes | meanP | medP | P99 | maxP | meanE | maxE | share_e3 | mean_n2 | max_n2 |
|---|---|---|---|---|---|---|---|---|---|---|
| [10¹⁰, 10¹¹) (Brief 15) | 114,455,512 | 38.87 | 23 | 233 | 11,730 | 3.978 | 71 | 0.8039 | 13.79 | 107 |
| [10¹¹, 10¹²) | 1,046,544,177 | 38.89 | 23 | 233 | 11,035 | 3.875 | 87 | 0.8207 | 13.79 | 131 |

* **Every** hard prime in the range has both a Type II and a Type I witness within the caps (no −1 entries in any
  histogram). In particular every hard prime < 10¹² has a Type II solution: an independent check of
  Pomerance–Weingartner's Remark 8.2 (they report every prime < 10¹³) on this range.
* The bulk does not move: mean and median P, P99, mean n₂ are the same as one decade lower. Records grow slowly.

## 2. Records

* **Least e (e₀, any a):** new record 87 at p = 126,356,967,361 (eII = 103, eI = 87, P = 134, n₂ = 23); previous
  record 71 (below 10¹¹). Records within the range: 43, 47, 51, 59, 71, 87, all below 1.27·10¹¹. Least Type II e alone
  reaches 131, Type I alone 179. Distribution tail: e ≥ 59 for 25 primes, e ≥ 71 for 4. In the last fifth [8·10¹¹, 10¹²): max e 79, max ab 9,348, max n₂ 113 (no new records).
* **Least ab:** maximum 11,035 at p = 428,891,518,441 (P/log³p = 0.574); the record below 10¹¹ (11,730 at 8.2·10¹⁰,
  ratio 0.74) is not beaten. Records within the range, as P/log³p: 0.26 → 0.62 (10,415 at 1.37·10¹¹) → 0.57. So the
  record still sits at about 0.5–0.75·log³p, as in Brief 15 [computed; the log³p shape is the Elsholtz–Tao heuristic].
* **n₂:** maximum 131 (p = 196,265,095,009), still with small witnesses (P = 626, e = 3 for Type II).
* **Least witOK modulus:** maximum 128,240 (p = 300,435,798,601).

## 3. Checks

* 200 primes drawn at random from the extremes file: least eII and eI recomputed independently in Python (all divisor
  pairs of (p+e)/4 and (ep+1)/4 via sympy) and the stored Type II witness re-verified (ab = P, 4ab | p + e,
  e | a + b): **0 mismatches**; the same for 100 primes from [8·10¹¹, 10¹²). (The C program also re-verifies every witness it prints.)
* Prime count 1,046,544,177 agrees with π-density: about 3.35·10¹⁰ primes in the range, times 6/192.

## 4. Against Brief 66's model

Brief 66 models e₁ (a = 1); this run measures e₀ (any a), which is smaller (Brief 60: equal for > 99% of primes, and
for the records e₁ ≥ e₀). The new e₀ record 87 at 1.3·10¹¹ is in line with the model's growth (predicted max e₁ ≈ 90–107
at 10¹⁰ and 135–151 at 10¹⁵) [heuristic comparison; e₁ was not computed here].

## 5. Not done

* e₁ (a = 1) on this range: `scripts/analysis/a_one.c` would do it.
