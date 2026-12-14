# cells-data (Brief 148): Theorem D_Q, cells x mod Q

    gcc -O3 -march=native -o cells cells.c -lm
    ./cells N Q [-enl] [-sym] [-minmod m] [-maxnodes n] [-tlimit s] [-emit cert.txt]
    python3 checkQ.py cert.txt            # independent checker (Python integers, G recomputed from scratch)
    python3 harnessQ.py                   # soundness harness on Brief 132's minU table (needs ../thmB-audit-data)
    python3 stressQ.py                    # Erdős's least-modulus-3 covering: must never certify with -minmod 3
    ./run24.sh n1 n2 ...                  # the unsettled n of the Fable report, Q = 3, enl + sym, 40 s each

`run24.sh` and the 105B runs used the binary name `cells_b` (same source, built after the progress-output edit);
rename or symlink. Logs and certificates in `runs/` (see ../cells.md §2–3). Harness certificates (`runs/h/`) are
not kept; `harnessQ.py` regenerates them.

Certificates are not committed (size); they are regenerated deterministically (same node counts), e.g.
`./cells 138699185625 3 -enl -sym -emit c.txt && python3 checkQ.py c.txt`; `./cells 4583103525 9 -sym -emit c.txt`.
Only `runs/c4583_3e.txt` (Q = 3, enl) is kept as a sample.
