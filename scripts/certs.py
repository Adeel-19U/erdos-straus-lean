# Compact certificates: for n, store (t, u) with x = n/4 + 1 + t, d = 4x - n, N = n x,
# y = (N + u)/d, z = N*y/u. Lean recomputes y, z and checks the identity.
# Chooses the smallest u found (scanning t upward), to keep the numbers short.
import sys, json
from sympy import factorint
EXC = [1, 121, 169, 289, 361, 529]

def divisors_sq_upto(N, lim):
    ds = [1]
    for p, e in factorint(N).items():
        ds = [a * p**i for a in ds for i in range(2 * e + 1) if a * p**i <= lim]
    return ds

def cert(n, T=8):
    best = None
    for t in range(T):
        x = n // 4 + 1 + t; d = 4 * x - n; N = n * x
        for u in divisors_sq_upto(N, N):
            if (N + u) % d == 0 and (N * ((N + u) // d)) % u == 0:
                if best is None or u < best[1]: best = (t, u)
                break                                   # divisors are not sorted; keep scanning
    if best is None:
        t = T
        while best is None:
            x = n // 4 + 1 + t; d = 4 * x - n; N = n * x
            us = [u for u in divisors_sq_upto(N, N) if (N + u) % d == 0 and (N * ((N + u) // d)) % u == 0]
            if us: best = (t, min(us))
            t += 1
    t, u = best
    x = n // 4 + 1 + t; d = 4 * x - n; N = n * x; y = (N + u) // d; z = N * y // u
    assert 4 * x * y * z == n * (y * z + x * z + x * y)
    return [t, u]

if __name__ == "__main__":
    K = int(sys.argv[1])
    small = [cert(r) for r in EXC[1:]]
    rows = [[cert(840 * k + r) for r in EXC] for k in range(1, K)]
    flat = [c for row in rows for c in row]
    print("max t:", max(c[0] for c in flat), " max u:", max(c[1] for c in flat),
          " avg digits:", sum(len(str(c[0])) + len(str(c[1])) for c in flat) / len(flat))
    json.dump({"small": small, "rows": rows}, open(sys.argv[2], "w"))
