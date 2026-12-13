"""zlists_stats.py (Brief 46): statistics from notes/zlists-data/zlists.txt (computed by zlists.c).
Writes notes/zlists-data/summary.csv and prints the facts quoted in notes/zlists.md."""
import math, sys
from sympy import factorint, isprime
rows = []
for line in open(sys.argv[1]):
    p = line.split('|')
    t = int(p[0].split()[1]); Z = list(map(int, p[1].split()[1:])); E = list(map(int, p[2].split()[1:]))
    W = {int(w.split(':')[0]): tuple(map(int, w.split(':')[1].split(','))) for w in p[3].split()[1:]}
    rows.append((t, Z, E, W))
def ppow(z):
    f = factorint(z); return next(iter(f)) if len(f) == 1 else None
out = open(sys.argv[2], 'w')
out.write('tau,zlen,zmax,n_exc,max_exc,exc_beyond_2tau,odd_pp_in_Z,is_square\n')
for t, Z, E, W in rows:
    base = {2} | set(factorint(t))
    beyond = [l for l in E if l not in base]
    oddpp = [z for z in Z if ppow(z) and ppow(z) != 2]
    sq = int(math.isqrt(t) ** 2 == t)
    out.write(f"{t},{len(Z)},{max(Z) if Z else 0},{len(E)},{max(E)},{' '.join(map(str,beyond))},{' '.join(map(str,oddpp))},{sq}\n")
