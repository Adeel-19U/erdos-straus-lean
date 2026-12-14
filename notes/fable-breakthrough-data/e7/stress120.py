"""Soundness stress test with a real covering that is not trivial for the method: Erdos's covering with least
modulus 3 (all 14 divisors of 120 that are >= 3).  For every multiple N of 120 and every hub p | N with p >= 3,
decide(N, p, minmod=3) must be False (a covering with distinct moduli >= 3 dividing N exists)."""
from thmD import decide, factor
cov = [(0,3),(0,4),(0,5),(1,6),(6,8),(3,10),(5,12),(11,15),(7,20),(10,24),(2,30),(34,40),(59,60),(98,120)]
unc = [x for x in range(120) if not any(x % m == a for a, m in cov)]
print('classical system: moduli', sorted(m for a, m in cov), '; uncovered residues mod 120:', unc)
assert not unc and len(set(m for a, m in cov)) == len(cov) and min(m for a, m in cov) == 3
bad = 0; rows = []
for N in range(120, 2041, 120):
    for p, s in factor(N):
        if p < 3: continue
        st = {}
        r = decide(N, p, minmod=3, maxnodes=200000, stats=st)
        rows.append((N, p, r, st.get('nodes')))
        if r: bad += 1; print('VIOLATION', N, p)
print('pairs tested', len(rows), '; violations', bad)
print('node counts:', sorted(set(x[3] for x in rows if x[3] is not None)), '; base outside the region in', sum(1 for x in rows if x[3] is None), 'pairs')
print(rows[:6])
