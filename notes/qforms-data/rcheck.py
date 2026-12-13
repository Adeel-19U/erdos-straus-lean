"""Brief 110: definite binary representations certify failure (CORE 7).  For hard p < PMAX and e in
{11,19,43,67} (class number one): if p+e = u^2+e v^2 primitively, check that (p+e)/4 has no divisor = -1 mod e.
Usage: python3 -I rcheck.py hard-1e8.tsv PMAX"""
import sys, csv
from math import gcd, isqrt
from sympy import divisors
PMAX = int(sys.argv[2])
rows = [r for r in csv.DictReader(open(sys.argv[1]), delimiter="\t") if int(r["p"]) < PMAX]
for e in (11, 19, 43, 67):
    rep = viol = 0
    for r in rows:
        p = int(r["p"]); M = p + e; prim = False
        for v in range(1, isqrt(M // e) + 1):
            t = M - e * v * v; u = isqrt(t)
            if u * u == t and gcd(u, v) == 1: prim = True; break
        if not prim: continue
        rep += 1
        if any(d % e == e - 1 for d in divisors((p + e) // 4)): viol += 1
    print(f"e={e}: {len(rows)} hard p<{PMAX}; p+e primitively = u^2+{e}v^2: {rep}; of these with a Type II a=1 divisor: {viol}")
