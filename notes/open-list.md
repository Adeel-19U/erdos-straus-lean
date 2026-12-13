# With more time: open items for a future phase (Brief 87)

One page. Each item: what is open, where it comes from, and an assessment:
**feasible** (a delegate brief or two with known methods), **hard** (needs a new idea, but within reach of known
tools), **out of reach** (no known method; would be a research result in itself). Sources: claude/CORE.md §5–6,
the "Not done" sections of Briefs 43–86, and the notes named below. The conjecture itself is open; none of these
items would prove it except (H_e).

## The core

| # | item | source | assessment |
|---|---|---|---|
| 1 | (H_e) with divisors: every hard p has e ≤ (log p)^C with a divisor ≡ −1 (mod e) of (p + e)/4 or (ep + 1)/4. Implies ES (Lean, `conjecture_of_hypHe`) | CORE §1, §6; `conditional.md`, `cond-clean.md` | out of reach: no standard hypothesis implies it (Brief 52, 85) |
| 2 | Does ES(p) give an a = 1 condition C(T, e, 1) for some e (conjecture ⇒ `HypHe1Any`)? | `a-one.md` (Brief 60), Brief 65 | hard: true to 10¹⁰ (computed), no argument |
| 3 | e₁ unbounded unconditionally (even e₁ ≥ 7 i.o.: both kinds at e = 3) | `e1-unbounded.md` (Brief 83) | out of reach: sieve dimension 1 (parity), like Friedlander–Iwaniec's conditional result |
| 4 | Theorem A of Brief 83 (e₁ ≥ 7 for ≫ x/(log x)² hard p under a level near 1): explicit θ₀, sieve constants | Brief 83 "Not done" | feasible (paper) |
| 5 | A per-prime lower bound for the number of witnesses (Elsholtz–Tao give log³ p on average) | SUMMARY §5, `per-prime.md` | out of reach for individual primes |

## Almost-all and lower-bound side

| # | item | source | assessment |
|---|---|---|---|
| 6 | Uniform (H_e) for almost all p: push past e = exp((log p)^{1/3}); per-e exponent ½ instead of 1/φ(e) ("no product of prime factors ≡ −1") | `he-uniform.md` §5 (Brief 77), Brief 73 | hard |
| 7 | Lean: the sieve inputs `SieveHe`, `SieveKind1/2` are explicit Props; proving them needs a sieve library in Mathlib | Briefs 61, 76 | out of reach for a delegate (large Mathlib project) |
| 8 | ~~Graham–Ringrose for p ≡ 1 (mod 4); better constant than 1/5~~ **moot (Brief 88):** GRH for Dirichlet L is now a certified Lean theorem (Alpöge, Nov 2026), so Theorem B (c log p log log p, c < 1/(2 log 2)) is unconditional and supersedes both; a third-party Lean proof of `HypN2Mont (1/8)` exists (amrehan/paley-nonresidue). Left: a 3-line Lean bridge `ManySquares c → HypN2Mont c` | `witness-lower-gr.md` §7 (Briefs 86, 88) | bridge: easy (Lean) |
| 9 | Witness lower bounds beyond log² p (the n₂ route stops at Bach's bound; records ≈ 0.5–0.75·log³ p) | Brief 86, CORE §5.2 | out of reach by this route; needs a non-n₂ mechanism |
| 10 | Two shifts at once (no witness of either kind with a fixed e) unconditionally; under EH sketched only | `half-sieve.md` (Brief 57) §3.2 | hard (EH version: feasible as paper, conditional) |

## Covering method (Track A, τ theory)

| # | item | source | assessment |
|---|---|---|---|
| 11 | ξ₅ types B and ad at all levels (Pell / S-unit equations) | `xi5-pell.md`, `xi5-ad.md`, `xi5-fresh.md` (Briefs 11, 21, 41) | hard; parked, no viable method found |
| 12 | The 18 undecided P residues: bound for the split equation; three-prime T beyond 10⁵; ℓ = 59 | `p-residues.md` (Briefs 27, 49), `sunit.md` | hard (Baker + LLL after a bound on auxiliary parameters) |
| 13 | Conjecture A: U(ℓ, s) finitely witness-coverable iff s ∈ G_ℓ | `hard-primes.md` (Brief 22) | hard |
| 14 | Converse of Brief 55 for class B (τ ≡ 1 (8), 0, 4 (16)): the ~2.7% of τ the explicit argument misses | `nonsq.md`, `nonsq-b.md` (Briefs 64, 68) | hard (needs prime-factor information); almost-all by a sieve is feasible as paper. **Brief 92:** almost all done, ≪ x/(log x)^{11/2} (any power with more pairs), paper, `classB-sieve.md`; every τ still open |
| 15 | Primes in no G_ℓ: infinitely many? (only 40,238,641 below 10¹¹) | `no-g.md` (Brief 75) | out of reach (heuristically finitely many) |
| 16 | Lean: §3 bound of `g-share.md` (every G_ℓ hit has ℓ ≤ 13p) | Brief 71 "Not done" | feasible |

## Computations and checks

| # | item | source | assessment |
|---|---|---|---|
| 17 | ~~Least witnesses on [8·10¹¹, 10¹²)~~ done (all of [10¹¹, 10¹²), 2026-12-13) | `per-prime-1e12.md` | done |
| 18 | Independent re-run of Brief 71's coverage above 10⁸; Salez-left split into unit squares vs listed | Brief 71 | feasible |
| 19 | `reproducible` workflow: its last CI success (89fceed) predates the generator changes of Briefs 18/38; Brief 38 ran `check_reproducible.sh` locally after them (aed7fae, identical) and no generator or certificate has changed since, but the next weekly CI run is the independent confirmation | Briefs 38, 87 | feasible (automatic, weekly) |
| 20 | Hash-level statement dump of Xi5 before/after Briefs 53, 70, 80 (needs two Xi5 builds > 20 min each) | Brief 69 "Not done" | feasible on a larger machine |
