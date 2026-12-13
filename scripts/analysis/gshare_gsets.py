# Brief 71: G_l for every prime 5 <= l <= LMAX, exactly as Lean's `gEnum`/`gSet`
# (optimality/Optimality/GTable.lean) define it. [computed]
#   k in {1,2,3,6}; a | k (0 < a <= k); b = (k/a)*l; e with 0 < e <= a+b, e | a+b, e % 4k == 4k-1;
#   Type II residue (l - e % l) % l; Type I residue: least r < l with (r*e+1) % l == 0 (getD 0).
# Writes one line per l: "l |G_l| r1 r2 ..." (sorted). Checks the Lean-proved tables for l <= 61.
# Usage: python3 gshare_gsets.py LMAX out.txt GTable.lean
import sys, re
from sympy import primerange, divisors

def gset(l):
    out = set()
    for k in (1, 2, 3, 6):
        for a in range(1, k + 1):
            if k % a: continue
            b = (k // a) * l
            for e in divisors(a + b):          # = the e in range(a+b+1) with 0<e, e | a+b
                if e % (4 * k) != 4 * k - 1: continue
                out.add((l - e % l) % l)
                r = next((r for r in range(l) if (r * e + 1) % l == 0), 0) if l < 200 else \
                    ((-pow(e, -1, l)) % l if e % l else 0)
                out.add(r)
    return sorted(out)

LMAX, outp = int(sys.argv[1]), sys.argv[2]
with open(outp, "w") as f:
    for l in primerange(5, LMAX + 1):
        g = gset(l); f.write(f"{l} {len(g)} " + " ".join(map(str, g)) + "\n")
if len(sys.argv) > 3:
    src = open(sys.argv[3]).read()
    n = 0
    for m in re.finditer(r"theorem gSet_eq_(\d+) : gSet \d+ = \{([^}]*)\}", src):
        l = int(m.group(1)); lean = sorted(int(x) for x in m.group(2).split(","))
        assert lean == gset(l), (l, lean, gset(l)); n += 1
    print("Lean gSet_eq tables matched:", n)
