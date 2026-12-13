# nr_check.py -- Brief 75: check that every r in G_l is a quadratic non-residue mod l (5 <= l <= L). [computed]
import sys
from sympy import primerange
L = int(sys.argv[1]); bad = 0; tot = 0
for l in primerange(5, L + 1):
    G = set()
    for k in (1, 2, 3, 6):
        for a in (d for d in range(1, k + 1) if k % d == 0):
            N = a + (k // a) * l
            for e in range(1, N + 1):
                if N % e == 0 and e % (4 * k) == 4 * k - 1:
                    G.add((-e) % l); G.add((-pow(e, -1, l)) % l)
    for r in G:
        tot += 1
        if pow(r, (l - 1) // 2, l) != l - 1: bad += 1; print("residue!", l, r)
print("l <=", L, ": |G| total", tot, "residues in G:", bad)
