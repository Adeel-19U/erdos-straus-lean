# Certificates (x, y, z) for n = 840*k + r, r in the six Mordell residues, k < K.
import sys, json
from sympy import factorint

EXC = [1, 121, 169, 289, 361, 529]
K = int(sys.argv[1])

def divisors_sq(N):
    ds = [1]
    for p, e in factorint(N).items():
        ds = [a * p**i for a in ds for i in range(2*e + 1)]
    return ds

def solve(n):
    x = n // 4 + 1
    while True:
        d = 4*x - n
        N = n * x
        best = None
        for u in divisors_sq(N):
            if u <= N and (N + u) % d == 0 and (N * (N + u)) % (d * u) == 0:
                y, z = (N + u) // d, N * (N + u) // (d * u)
                if best is None or z < best[2]:
                    best = (x, y, z)
        if best:
            x, y, z = best
            assert 4*x*y*z == n*(y*z + x*z + x*y) and min(x, y, z) > 0
            return best
        x += 1

small = [list(solve(r)) for r in EXC[1:]]   # n = 121, 169, 289, 361, 529 (n = 1 has no solution)
rows = []
for k in range(1, K):
    rows.append([list(solve(840*k + r)) for r in EXC])
json.dump({"small": small, "rows": rows}, open(sys.argv[2], "w"))
print("done", K, max(max(t[2] for t in row) for row in rows))
