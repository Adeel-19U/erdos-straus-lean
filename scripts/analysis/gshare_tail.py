# Brief 71: least l > 10^4 with p mod l in G_l, for the primes gshare.c found with none <= 10^4. [computed]
# G_l as Lean's gSet (same code as gshare_gsets.py). Usage: python3 gshare_tail.py nohit.txt LCAP
import sys
from sympy import primerange, divisors
def gset(l):
    out = set()
    for k in (1, 2, 3, 6):
        for a in range(1, k + 1):
            if k % a: continue
            b = (k // a) * l
            for e in divisors(a + b):
                if e % (4 * k) == 4 * k - 1:
                    out.add((l - e % l) % l); out.add((-pow(e, -1, l)) % l)
    return out
P = [tuple(map(int, ln.split())) for ln in open(sys.argv[1]) if ln.strip()]
cap = int(sys.argv[2]); todo = {p: s for p, s in P}; res = {}
for l in primerange(10**4, cap + 1):
    if not todo: break
    g = gset(l)
    for p in [p for p in todo if p % l in g]:
        res[p] = l; del todo[p]
for p, s in P: print(p, s, res.get(p, 0), sep="\t")
