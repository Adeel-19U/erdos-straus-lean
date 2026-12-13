"""Brief 110 (C1): for every positive solution of 4/p = 1/x+1/y+1/z (p prime, small), compute the local
invariants of the quaternion algebra (-xz, -yz), i.e. of the conic xX^2+yY^2+zZ^2=0.
Prints primes where some solution has a ramified place other than {p, inf}.  Usage: python3 -I hilbert_check.py PMAX"""
import sys
from sympy import primerange, factorint

def val(a, q):
    v = 0
    while a % q == 0:
        a //= q; v += 1
    return v, a

def leg(a, q):
    r = pow(a % q, (q - 1) // 2, q)
    return -1 if r == q - 1 else r

def hilbert(a, b, q):
    """Hilbert symbol (a,b)_q for nonzero integers a,b and prime q."""
    al, u = val(a, q); be, v = val(b, q)
    if q != 2:
        e = (q - 1) // 2
        s = (-1) ** (al * be * e) * leg(u, q) ** be * leg(v, q) ** al
        return s
    eps = lambda t: ((t - 1) // 2) % 2
    om = lambda t: ((t * t - 1) // 8) % 2
    u %= 8; v %= 8
    ex = eps(u) * eps(v) + al * om(v) + be * om(u)
    return (-1) ** ex

def solutions(p):
    for x in range(p // 4 + 1, 3 * p // 4 + 1):
        num = 4 * x - p
        if num <= 0: continue
        # 1/y+1/z = num/(p x)
        den = p * x
        for y in range(max(x, den // num + 1), 2 * den // num + 1):
            zn = den * y; zd = num * y - den
            if zd > 0 and zn % zd == 0:
                z = zn // zd
                if z >= y: yield x, y, z

pmax = int(sys.argv[1])
bad = 0; nsol = 0
for p in primerange(3, pmax):
    for x, y, z in solutions(p):
        nsol += 1
        a, b = -x * z, -y * z
        qs = set(factorint(2 * p * x * y * z))
        ram = sorted(q for q in qs if hilbert(a, b, q) == -1)
        if ram != [p]:
            bad += 1
            if bad <= 10: print("exception", p, (x, y, z), ram)
print(f"primes < {pmax}: {nsol} solutions checked, {bad} with finite ramification != {{p}}")
