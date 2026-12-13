# Brief 71: independent re-check of gshare.c for p < X (default 1e8).  [computed]
# Different code path: primes by sympy, G_l by the note's formula (cond_gchain.py: -e and -1/e mod l),
# unit squares by brute force over a = x^2 mod each prime power, listed classes from Base.lean.
# Prints the same "D" lines as gshare.c (decade, N, S7, cov.., left.., leftS.., none, noneS).
import sys, re
from sympy import primerange, divisors, sieve
X = int(sys.argv[1]) if len(sys.argv) > 1 else 10**8
LMAX = 10**4
def G(l):
    out = set()
    for k in (1, 2, 3, 6):
        for a in divisors(k):
            b = (k // a) * l
            for e in divisors(a + b):
                if e % (4 * k) == 4 * k - 1:
                    out.add((-e) % l); out.add((-pow(e, -1, l)) % l)
    return out
ls = list(primerange(5, LMAX + 1)); Gs = [G(l) for l in ls]
src = open(sys.argv[2]).read()
L = set()
for i in range(3):
    m = re.search(r"def salez7Listed%d : List Nat := \[(.*?)\]" % i, src, re.S)
    L |= {int(x) for x in m.group(1).replace("\n", " ").split(",") if x.strip()}
SQ = {q: {(x * x) % q for x in range(q) if x % 2 and (q != 8) or (q == 8 and x % 2)} for q in (8,)}
for q in (3, 5, 7, 11, 13, 17, 19, 23):
    SQ[q] = {(x * x) % q for x in range(1, q)}
def usq(n): return all(n % q in SQ[q] for q in SQ)
LS = (13, 61, 1000, 10000)
D = {}
for p in sieve.primerange(2, X):
    if p % 840 not in (1, 121, 169, 289, 361, 529): continue
    d = len(str(p)) - 1
    el = next((l for l, g in zip(ls, Gs) if p % l in g), 0)
    r = p % 892371480; s7 = int(usq(r) or r in L)
    row = D.setdefault(d, [0] * 16)
    row[0] += 1; row[1] += s7
    for k, Lk in enumerate(LS):
        cov = int(el != 0 and el <= Lk); row[2 + k] += cov
        if not cov: row[6 + k] += 1; row[10 + k] += s7
    if not el: row[14] += 1; row[15] += s7
for d in sorted(D): print("D", d, *D[d], sep="\t")
