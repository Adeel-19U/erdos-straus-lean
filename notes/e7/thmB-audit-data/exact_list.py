"""Exact re-test (Fractions, integer sigma) of every n listed by enum3/brute, and comparison with Brief 127's list
(beyond-bff-data/pass_2e9.txt + pass_2e10.txt below 4,583,103,525)."""
import sys
from fractions import Fraction as Fr
from thmB import factor
def psi_sigma(n):
    P, S, sig = Fr(1), Fr(0), 1
    for p, s in factor(n):
        x = Fr(p**s - 1, (p - 2) * p**s + 1); P *= 1 + x; S += x; sig *= (p**(s + 1) - 1) // (p - 1)
    return P - S - 1, sig
lo, hi = int(sys.argv[2]), int(sys.argv[3])
L = sorted(int(t) for t in open(sys.argv[1]) if lo <= int(t) < hi)
good = [n for n in L if (lambda ps: ps[0] >= 1 and ps[1] >= 2 * n)(psi_sigma(n))]
mn = min(psi_sigma(n)[0] for n in good)
print('listed', len(L), 'exactly psi>=1 & sigma>=2n:', len(good), 'min psi %.6f' % float(mn))
ref = sorted(set(int(l.split()[0]) for f in ('../beyond-bff-data/pass_2e9.txt', '../beyond-bff-data/pass_2e10.txt')
                 for l in open(f) if lo <= int(l.split()[0]) < hi))
print('Brief 127 list:', len(ref), 'identical:', ref == good,
      'only mine:', sorted(set(good) - set(ref))[:5], 'only 127:', sorted(set(ref) - set(good))[:5])
open('list_exact.txt', 'w').write(''.join('%d\n' % n for n in good))
