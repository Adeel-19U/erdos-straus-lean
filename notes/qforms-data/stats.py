"""Brief 110 (C2) statistics: independence of ES witness indicators from definite-form invariants.
Usage: python3 -I stats.py hard-1e8.tsv"""
import sys, csv
from collections import defaultdict
from scipy.stats import chi2_contingency, chi2
rows = list(csv.DictReader(open(sys.argv[1]), delimiter="\t"))
print("hard primes:", len(rows))
E = [11, 19, 23, 31, 43, 47, 59, 67]

def gtest(tables):
    """sum of G statistics over strata; tables: list of 2D count lists"""
    G = 0.0; df = 0
    for t in tables:
        t = [r for r in t if sum(r) > 0]
        cols = [j for j in range(len(t[0])) if sum(r[j] for r in t) > 0]
        t = [[r[j] for j in cols] for r in t]
        if len(t) < 2 or len(cols) < 2: continue
        g, pv, d, _ = chi2_contingency(t, lambda_="log-likelihood")
        G += g; df += d
    return G, df, (chi2.sf(G, df) if df else float('nan'))

print("\n(1) W(p,e) vs Gaussian class g_e = (ab)^2 mod e, stratified by p mod e")
for e in E:
    strata = defaultdict(lambda: defaultdict(lambda: [0, 0]))
    for r in rows:
        p = int(r["p"]); strata[p % e][int(r[f"g{e}"])][int(r[f"W{e}"])] += 1
    tables = [[v for v in s.values()] for s in strata.values()]
    G, df, pv = gtest(tables)
    tot = sum(int(r[f"W{e}"]) for r in rows)
    print(f"  e={e:3d}: P(W)={tot/len(rows):.3f}  G={G:8.2f} df={df:4d} p-value={pv:.3f}")

print("\n(2) least e and W(p,e) vs quartic/class-group invariants (8|h(-4p) <=> p=x^2+32y^2; (2/p)_4=1 <=> p=x^2+64y^2)")
for inv in ["x2_32y2", "x2_64y2"]:
    # least e bucketed
    b = lambda le: min(int(le), 23)
    t = defaultdict(lambda: defaultdict(int))
    for r in rows: t[int(r[inv])][b(r["least_e"])] += 1
    keys = sorted({k for v in t.values() for k in v})
    tab = [[t[i][k] for k in keys] for i in (0, 1)]
    G, df, pv = gtest([tab])
    share = sum(tab[1]) / len(rows)
    print(f"  {inv}: share={share:.3f}; least e (3,7,11,15,19,>=23): inv=0 {tab[0]}  inv=1 {tab[1]}  G={G:.2f} df={df} p={pv:.3f}")
    for e in E[:4]:
        strata = defaultdict(lambda: defaultdict(lambda: [0, 0]))
        for r in rows: strata[int(r["p"]) % e][int(r[inv])][int(r[f"W{e}"])] += 1
        G, df, pv = gtest([[v for v in s.values()] for s in strata.values()])
        print(f"     W{e} vs {inv} | p mod e: G={G:.2f} df={df} p={pv:.3f}")

print("\n(3) control: W(p,e) vs p mod e (expected strong dependence: admissible e, (p/e)=-1)")
for e in E[:4]:
    t = defaultdict(lambda: [0, 0])
    for r in rows: t[int(r["p"]) % e][int(r[f"W{e}"])] += 1
    G, df, pv = gtest([list(t.values())])
    print(f"  e={e}: G={G:.1f} df={df} p={pv:.2e}")
