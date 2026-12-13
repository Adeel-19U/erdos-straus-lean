"""Brief 127: frontier scan. Input: enum_psi output (all odd n in range with sigma>=2n, psi>=1-1e-9).
Stage 0: exact psi < 1 -> BFF I. Stage 1 (float screen): BFF-II rules, then the template rules (hub 3 drops
v_3 = 1 on every support without 5; hub 5 drops on {5,q}), then local search. Survivors of the float screen are
printed; n passing in float are listed in 'pass_float.txt' with the rule set used, for the exact pass (cert.py)."""
import sys, itertools
from general import ubar, zfloat, search, bff_rules
from shearer_slab import fac_of
sys.path.insert(0, '../bff-data')
from bffcheck import psi, parse

def template(fac):
    n = len(fac); R = []
    five = [i for i, (p, s) in enumerate(fac) if p == 5]
    for k in range(2, n+1):
        for S in itertools.combinations(range(n), k):
            if 0 in S and not (set(S) & set(five)): R.append((0, frozenset(S)))
    for f in five:
        for i in range(n):
            if i not in (0, f): R.append((f, frozenset([f, i])))
    return R

if __name__ == '__main__':
    fn = sys.argv[1]; out = open(sys.argv[2], 'w'); surv = []; c = {'I': 0, 'II': 0, 'T': 0, 'S': 0}
    for line in open(fn):
        n, fac = parse(line)
        if psi(fac) < 1: c['I'] += 1; continue
        assert fac[0][0] == 3
        m = len(fac); done = False
        for tag, R in (('II', bff_rules(fac, range(1, m))), ('T', template(fac))):
            u = ubar(fac, R, False)
            if u and zfloat(u, m) > 1e-9:
                c[tag] += 1; out.write(f"{n} {tag}\n"); done = True; break
        if done: continue
        R, z = search(fac, start=template(fac))
        if z > 1e-9:
            c['S'] += 1; out.write(f"{n} S {sorted((a, sorted(S)) for a, S in R)}\n"); continue
        surv.append((n, z, ' '.join(line.split()[1:])))
    print(fn, c, 'survivors', len(surv))
    for s in sorted(surv): print('SURV', s[0], 'Z=%.5f' % s[1], s[2])
