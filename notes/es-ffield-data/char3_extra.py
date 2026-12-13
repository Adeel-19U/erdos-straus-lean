#!/usr/bin/env python3
"""Char-3 check of the second shape: x, y, z monic of the same degree m < d - deg A.
Reads failures from a q*_t.jsonl file (q = 3^k) and searches that shape.  [computed]
usage: char3_extra.py q A file"""
import sys, json, itertools
sys.path.insert(0, '.')
from es_ffield import setup, monic_polys
q = int(sys.argv[1]); Acoef = [int(c) for c in sys.argv[2].split(',')]
F, R, elems = setup(q)
A = R([F(c) for c in Acoef])
names = {str(e): e for e in elems}
def parse(s):
    # evaluate flint string by building from coefficients: use R's own printing inverse via eval
    x = R.gen(); z = F.gen()
    return eval(s.replace('^', '**'), {'x': x, 'z': z})
out = []
for l in open(sys.argv[3]):
    r = json.loads(l)
    for s in r['fails']:
        P = parse(s); d = P.degree(); found = None
        for m in range(0, d - A.degree()):
            xs = list(monic_polys(R, elems, m))
            for i, x in enumerate(xs):
                for y in xs[i:]:
                    num = A*x*y - P*(x + y)
                    den = P*x*y
                    if num.is_zero(): continue
                    zz, rem = divmod(den, num)
                    if rem.is_zero() and zz.is_monic() and zz.degree() == m:
                        assert A*x*y*zz == P*(y*zz + x*zz + x*y)
                        found = (m, str(x), str(y), str(zz)); break
                if found: break
            if found: break
        out.append((d, s, found))
        print(d, s, found, flush=True)
import os; sys.stdout.flush(); os._exit(0)
