# Near-square survivors under prime-power refinement (bad prime p = 13)

**Status: computed search data, heuristic conclusions. Nothing here is proved, and nothing
here is a Lean result.** A class counted as "covered" was found to have a reason by the same
bounded search gen_tree.py uses (divisor, Type I/II congruence witness, or an Elsholtz–Tao
family built as an explicit identity, with at most `FAMCAP = 64` candidates per class). It
would still need a certificate checked by Lean. A "survivor" only means that this bounded
search found nothing.

## Question

Start from the 55 listed classes of the 892,371,480 certificate (`ErdosStraus/Salez7/Base.lean`)
that are squares of units at every prime p > 7 dividing the modulus except 13 ("near-squares").
Split them one prime factor at a time, and keep the lifts that no identity covers. Until now,
`survivors.py` multiplied the modulus only by new primes q. Families whose modulus needs q²
(or a higher power of 2, 3, 5 or 7) were never tried. Do the survivors die out once prime
powers are allowed?

## What changed in the scripts

* `scripts/analysis/survivors.py` takes steps such as `2^4,3^2,29,31,29^2,31^2`. Each step
  multiplies the modulus by one prime q, which is either a new prime or one already dividing
  it (so `29^2` after `29` refines by 29 again). At each step the search tries only the moduli
  divisible by the new q-part (q^v exactly dividing the new modulus). Every other divisor of
  the new modulus divides the old one, where the parent class already failed. Per step it
  reports the lifts that are squares at q (squares of units mod q for odd q; ≡ 1 mod 8 for
  q = 2), how many of those survive, and the same for the other lifts. New options:
  `--resume run.json` (continue from a run's last survivors), `--sample N` with `--seed`
  (continue from a uniform random sample of N survivors), and `--slow` (the original search).
* `scripts/analysis/fastreason.py` is an exact, faster `has_reason`:
  * Every witness or family test is a congruence u·L + v ≡ 0 (mod n). It is solved once per
    tag, in Python integers, as L ≡ t (mod n′), and compared on int64 class values, which are
    all below 2^63 here.
  * The I2/I3 tags are pre-filtered by their base congruence, and their second condition is
    checked exactly in Python integers.
  * Tags are enumerated in `big_pipeline.family_tags`' order with the same cap, so the
    candidate lists are identical and the identity builder is the same function
    (`big_pipeline.first_family`).
  * Nothing is approximate: no arithmetic is done in int64 that could overflow. The largest
    modulus reached is 4.9·10^15, far below 2^63, and each reduction is a single `%`.

### Checks of the fast search against the original (computed)

* Family tag lists, compared as whole lists in order, are identical on random classes mod
  120,120, 2,042,040, 77,597,520 (need = 16) and 892,371,480 (need = 23).
* `has_reason` agrees on random classes at four moduli (0 disagreements).
* The full survivor sets of `survivors.py ... 13 2^4,3^2,29` are identical with `--slow`
  and without it, at every step. The 29 step gives 779 survivors either way (8 min 41 s slow,
  70 s fast). The plain 29 step reproduces the original script's 589 survivors.
* Sampling: the exact 29² step of run A keeps 96.84% of lifts (141,090 of 145,696). A fresh
  random sample of 3,000 parents (seed 7) gives 96.84% too (84,253 of 87,000).

## Results (computed)

"Squares" = lifts that are squares at the step's prime. For a q² step these are exactly the
lifts whose parent was already a square at q. Rows marked *sample* start from a uniform random
sample of the previous step's survivors, so their counts are for the sample and their rates are
estimates.

### Run A: 29, 31, 29², 31² (then 37 after 31)

| step | q-part | parents | lifts | squares at q: survive / lifts | others: survive / lifts | survivors | survival rate |
|---|---|---|---|---|---|---|---|
| 29 | 29 | 55 | 1,595 | 545 / 770 (70.8%) | 44 / 825 (5.3%) | 589 | 36.9% |
| 31 | 31 | 589 | 18,259 | 3,603 / 8,835 (40.8%) | 1,421 / 9,424 (15.1%) | 5,024 | 27.5% |
| 29² | 841 | 5,024 | 145,696 | 133,075 / 137,228 (97.0%) | 8,015 / 8,468 (94.7%) | 141,090 | 96.8% |
| 31² *sample* | 961 | 3,000 of 141,090 | 93,000 | 65,623 / 68,231 (96.2%) | 22,544 / 24,769 (91.0%) | 88,167 | 94.8% |
| 37 (after 31) *sample* | 37 | 1,000 of 5,024 | 37,000 | 10,873 / 18,000 (60.4%) | 733 / 19,000 (3.9%) | 11,606 | 31.4% |

### Run B: small prime powers first (16, 9, 25, 49), then 29, 31, 29²

| step | q-part | parents | lifts | squares at q: survive / lifts | others: survive / lifts | survivors | survival rate |
|---|---|---|---|---|---|---|---|
| 2 | 16 | 55 | 110 | 55 / 110 | — | 55 | 50.0% |
| 3 | 9 | 55 | 165 | 82 / 165 | — | 82 | 49.7% |
| 5 | 25 | 82 | 410 | 127 / 410 | — | 127 | 31.0% |
| 7 | 49 | 127 | 889 | 444 / 889 | — | 444 | 49.9% |
| 29 | 29 | 444 | 12,876 | 3,858 / 6,216 (62.1%) | 189 / 6,660 (2.8%) | 4,047 | 31.4% |
| 31 *sample* | 31 | 500 of 4,047 | 15,500 | 854 / 7,500 (11.4%) | 301 / 8,000 (3.8%) | 1,155 | 7.45% |
| 29² *sample* | 841 | 500 of 1,155 | 14,500 | 13,522 / 14,152 (95.5%) | 322 / 348 (92.5%) | 13,844 | 95.5% |

In the small-prime steps every lift is a square at that prime, because squareness of a unit
at 2 (mod 8), 3, 5 or 7 is fixed by the parent.

**Not run:** the 31² step of run B. It was stopped after its 29² step, at about 100 min per
step on this machine; the 31² step was measured in run A instead. A 37 step in run B's modulus
was also started, then stopped to free memory. Raw logs and step data (including survivor
classes) are in `notes/prime-powers-data/` (gzipped JSON, `logs.txt`).

## Conclusion (heuristic)

**The survivors do not die out in these runs.** At every step the number of survivors per
parent is above 1, so the counts grow:

| step | survivors per parent |
|---|---|
| new prime 29 | 10.7 |
| new prime 31 | 8.5 |
| new prime 37 | 11.6 |
| new prime 31, after 16·9·25·49 | 2.3 |
| 29² | about 28 (29 × 0.968) |
| 31² | about 29 (31 × 0.948) |
| 16, 9, 25, 49 | 1.0, 1.5, 1.5, 3.5 |

* **Squared primes q² barely help.** 3–5% of lifts are newly covered at 29² and 31², in both
  contexts. Nearly all the lifts that are squares at q stay uncovered (95–97%). So do most of
  the lifts that are non-squares at both q and 13 (91–95%).
* **Small prime powers help a little on their own,** but they change what a later new prime
  does. After 16·9·25·49, the 31 step keeps 7.45% of lifts instead of 27.5%, and 11.4% of the
  square-at-31 lifts instead of 40.8%. That is the one clear fall in survival rate here.
* **The survival rate at new primes does not fall steadily without small powers:**
  36.9% (29), 27.5% (31), 31.4% (37).
* **Even the best rate observed (7.45% at q = 31) leaves 2.3 survivors per parent,** and q²
  steps multiply survivors by nearly q.

So, within this search (these primes and prime powers, these identity families, cap 64), the
near-square classes for p = 13 keep growing instead of dying out. This is evidence, not a
proof, that this covering does not close them up at these depths. It says nothing about
higher powers of 2, 3, 5, 7 (only 16, 9, 25, 49 were tried), other orders of steps, or other
identity families. The square-of-unit obstruction proved in `optimality/` does not apply to
these classes: they are non-squares at 13. No obstruction to covering them is proved here.

One open lead (heuristic): the small-prime context cut the 31-step rate by almost 4×. Two
follow-ups would test whether that compounds:

* the 37 step in run B's modulus (started, not finished);
* higher small powers (32, 27, 125) before the new primes.

## How to reproduce

```
cd scripts/analysis
B=../../ErdosStraus/Salez7/Base.lean
python3 survivors.py $B 892371480 13 29,31,29^2 runA.json               # ~11 min
python3 survivors.py $B 892371480 13 31^2 runA2.json --resume runA.json --sample 3000   # ~24 min
python3 survivors.py $B 892371480 13 2^4,3^2,5^2,7^2,29 runB.json --sample 3000          # ~8 min
python3 survivors.py $B 892371480 13 31,29^2 runB2.json --resume runB.json --sample 500  # ~2.2 h
python3 survivors.py $B 892371480 13 2^4,3^2,29 --slow                   # original search, same sets
python3 fastreason.py --check 2042040 17 3000                            # fast vs original
```
The samples above used the default seed 12345. The run-A 37 step used
`--resume` on the first two steps of runA.json with `--sample 1000`.
