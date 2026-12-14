"""Brief 145 (computed, exact): check an integer packing for Theorem F'.
Usage: packcheck.py n phi_file h pack.npy
Recomputes alpha/beta from an explicit map m -> phi(m) with Brief 132's independent thmB code (via thmF.Fibre),
checks every column BAD exactly (Fractions + Bernstein/Sturm) and the column sum <= beta exactly.
If the number of columns is >= y_h, Theorem F' cannot exclude (n, phi, h): the y_h fibres of a hypothetical
covering could have exactly these trace vectors, so the F' hypothesis "no such family" is false."""
import sys, numpy as np
sys.path.insert(0, '../fibres-2-data'); sys.path.insert(0, '../fibres-data')
from thmF import Fibre
from thm import fac_of, read_opt
from cgfast import setup
from exactcheck import phi_dict
n = int(sys.argv[1]); ch = read_opt(sys.argv[2]); h = int(sys.argv[3]); A = np.load(sys.argv[4])
fac = fac_of(n); F = Fibre(n, fac, phi_dict(n, fac, ch), h)
_, y, oth, m, Ks, base, beta = setup(n, ch, h)
pos = {K: F.Ks.index(frozenset(oth[j] for j in range(m) if K >> j & 1)) for K in Ks}
assert list(F.y) == list(y) and all(F.beta[pos[K]] == beta[k] for k, K in enumerate(Ks))
cols = []
for j in range(A.shape[1]):
    c = [0] * len(F.Ks)
    for k, K in enumerate(Ks): c[pos[K]] = int(round(A[k, j]))
    cols.append(tuple(c))
bad = [not F.good(c) for c in cols]
tot = [sum(c[k] for c in cols) for k in range(len(F.Ks))]
fits = all(t <= b for t, b in zip(tot, F.beta))
print('columns', len(cols), 'all exactly bad:', all(bad), 'sum <= beta exactly:', fits, 'y_h', F.y[h])
print('VERDICT:', "integer packing reaches y_h: Theorem F' CANNOT exclude this (n, phi, hub)"
      if all(bad) and fits and len(cols) >= F.y[h] else 'packing below y_h or invalid (inconclusive)')
