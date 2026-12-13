# hstat.py -- Brief 75: distribution of the number of G hits N(p) (and distinct l, D(p)) in a sample. [computed]
import sys, math, collections
for f in sys.argv[1:]:
    rows = [l.split('\t') for l in open(f) if l[0].isdigit()]
    N = [int(r[1]) for r in rows]; D = [int(r[2]) for r in rows]; P = [int(r[0]) for r in rows]
    n = len(N); m = sum(N) / n; v = sum((x - m) ** 2 for x in N) / n
    md = sum(D) / n
    c = collections.Counter(D)
    lp = sum(math.log(p) for p in P) / n
    print(f"{f}: n={n} mean ln p={lp:.2f}  mean N={m:.2f} var N={v:.2f}  mean D={md:.2f}  "
          f"P(D<=1)={(c[0]+c[1])/n:.4f} P(D<=2)={(c[0]+c[1]+c[2])/n:.4f} P(D<=3)={sum(c[i] for i in range(4))/n:.4f} min D={min(D)}")
    print("   D histogram (first 12):", [c[i] for i in range(12)])
