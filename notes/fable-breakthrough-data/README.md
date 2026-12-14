# Data and code for `notes/fable-breakthrough.md`

Everything here is exact integer / rational arithmetic unless a line says "float". Search programs use floats only to
*propose* a branching class or a weight θ; every accepted leaf is checked in `__int128`, and every certificate is
re-checked by an independent Python program with unbounded integers. Machine: 2 cores, 8 GB; times are for one core.

## e7/ — first-digit fibres (Theorem D)

| file | what |
|---|---|
| `bb2.c` | Theorem D search for N = 3^s·M (hub 3), emits a certificate (`-emit`): one line per leaf with its path |
| `bb3.c` | Theorem D⁺ (enlargements inside fibres), preorder certificate |
| `bbL.c` | limit mode (all exponents infinite, caps + tails), preorder certificate |
| `checkD.py`, `checkE.py`, `checkL.py` | independent checkers for the three certificate formats |
| `thmD.py`, `harnessD.py`, `harnessD.log`, `harnessD.out` | general-hub Python implementation and the soundness harness on Brief 132's table (`../../e7/thmB-audit-data/falsify_2_400.out`) |
| `thmD2.py`, `harnessD2.py`, `harnessD2.log` | general cells x mod Q (prototype; scipy LP proposes θ, exact check) |
| `randtest.py`, `randtest.log` | brute-force tests of Shearer in block form, Lemma L, and the incremental membership test |
| `gametest.py`, `gametest.log` | the leaf rules (T), (A) + branching against exhaustive enumeration of all assignments, 12,000 random two-fibre games (`python3 gametest.py SEED 1,2,2,3`) |
| `stress120.py`, `stress120.log` | soundness on multiples of 120 with moduli ≥ 3 (Erdős's covering exists there) |
| `range/enum.c`, `range/scanD.c` | candidate enumeration (σ(n) ≥ 2n, ψ(n) ≥ 1) and the exact pass B → B(BFF φ) → D |
| `bplus.py`, `crossB.py`, `crossB_all.py`, `crossB_all2.py`, `crossB_all*.log` | Theorem B in the project's formulation (Fractions + Sturm); re-check of all 98,942 Theorem B verdicts below the bound |
| `search.c`, `try1.py`, `sens.py` | the non-uniform-measure experiment (float search; dead end) |
| `certall.py`, `certE.py`, `runopen.py`, `runlim.sh`, `probe7*.sh`, `tally.py` | drivers |
| `results_D.txt` | the 1,492 candidates in [218,243,025, 2·10¹¹] not excluded by Theorem B with φ = id or BFF's φ: verdict, nodes, whether the certificate was independently checked |
| `tally.txt` | counts by method |
| `cert_4583103525.txt` | the certificate of 4,583,103,525 (843 nodes) |
| `sha.log`, `sha_L.log` | SHA-256 of the main certificates (regenerated deterministically by the commands below) |
| `*.log` | outputs of every run quoted in the note |

### Commands

    gcc -O3 -o bb2 bb2.c -lm; gcc -O3 -o bb3 bb3.c -lm; gcc -O3 -o bbL bbL.c -lm
    gcc -O3 -o range/enum range/enum.c; gcc -O3 -o range/scanD range/scanD.c -lm

    # 4,583,103,525 = 3^4 5^2 7^2 11 13 17 19        (arguments: k, then prime exponent pairs, hub 3 first)
    ./bb2 7 3 4 5 2 7 2 11 1 13 1 17 1 19 1 -emit c.txt        # 0.1 s  -> CERTIFIED nodes 843
    python3 checkD.py c.txt                                     # VERIFIED
    # with enlargements
    (ulimit -s unlimited; ./bb3 7 3 4 5 3 7 2 11 1 13 1 17 1 19 1 -emit e.txt) && python3 checkE.py e.txt
    # limit systems: ./bbL k 3 a p1 c1 ... (a = cap on the hub' depth, c_i = caps)
    (ulimit -s unlimited; ./bbL 6 3 7 5 4 7 3 11 2 13 2 17 2 -emit L17.txt)        # 48 s, 1,270,983 nodes
    python3 checkL.py L17.txt                                                       # 43 s
    (ulimit -s unlimited; ./bbL 7 3 7 5 4 7 3 11 2 13 2 23 2 53 1 -emit L_23_53.txt) && python3 checkL.py L_23_53.txt
    # soundness
    python3 harnessD.py; python3 harnessD2.py; python3 randtest.py
    # exact pass (about 40 minutes for the whole range on 2 cores)
    range/enum 218243025 2000000000 > cand.txt; range/scanD 20000 < cand.txt > res.txt

`bb2` prints NOT-CERTIFIED when it has found an assignment with both fibres outside the Shearer region (the
hypothesis of plain Theorem D is false for that N); NODE-LIMIT when `-maxnodes` or the depth limit 1099 was hit.

**Limits of the C programs.** `__int128` holds every quantity as long as (product of the coordinate sizes) · 2¹⁶ · 2⁸
< 2¹²⁷; for limit mode with a seventh prime Q and caps (7; 4,3,2,2,2,1) this means Q below about 5·10⁵. The first
version of `bbL.c` kept block counts in 64 bits, which overflows for Q ≥ 10⁴ with these caps; `checkL.py` rejected
the certificate it produced for Q = 10007. The version here uses 128 bits throughout (the 6-prime certificates are
bit-identical with both versions). A certificate counts only if the Python checker accepts it.

## es/ — the a = 1 surface

| file | what |
|---|---|
| `tp.c`, `tp_2e6.out` | T_p for all primes p ≡ 1 (mod 4) below a limit: parity, mod-4 classes, explicit decompositions verified exactly |
| `squares.py`, `squares.out` | the same for squares of primes (|T| odd, G empty) |
| `admissible.py`, `admissible.out` | least admissible e for p < 2·10⁷ and the non-residue prime factor of (p + e)/4 |

    gcc -O3 -o tp tp.c && ./tp 2000000        # 5 s
    python3 squares.py; python3 admissible.py   # need sympy
## Files that are not here

The candidate lists and the per-candidate verdict tables (`range/cand_*.txt`, `range/res*.txt`, about 12 MB) and all
certificates except the one above are regenerated by the commands in this file; `crossB_all*.py`, `certall.py`,
`certE.py`, `runopen.py` and `tally.py` read them under the names used in the scripts. The pass was run as:
`enum` on [218243025, 2·10⁹), [2·10⁹, 2·10¹⁰], (2·10¹⁰, 2·10¹¹]; `scanD 300000` on the first two lists; on the third,
`scanD 0` (Theorem B only; prints NEEDD for the rest), then `scanD 20000` on the NEEDD numbers, then `bb3` on those
still open (`runopen.py`), then `certall.py` / `certE.py` to emit and check every tree certificate below the bound.
