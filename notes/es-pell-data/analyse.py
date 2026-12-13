"""Brief 120: oracle hit rates vs stratum-matched control, bootstrap over primes.
usage: python3 analyse.py out.txt [out2.txt ...]"""
import sys, random, collections
rows = collections.defaultdict(list)   # oracle -> list of (p, e, h2, h1, c2, c1, jac, split)
div = [0, 0, 0]
for fn in sys.argv[1:]:
    for line in open(fn):
        f = line.split()
        if (f[0] == 'DIV' and len(f) < 4) or (f[0] != 'DIV' and len(f) < 9): continue
        if f[0] == 'DIV':
            div[0] += 1; div[1] += int(f[2]); div[2] += int(f[3]); continue
        rows[f[0]].append((int(f[1]), int(f[2]), int(f[3]), int(f[4]), float(f[5]), float(f[6]), int(f[7]), int(f[8])))
random.seed(120)
def boot(byp, k, B=400):
    ps = list(byp)
    def stat(sample):
        num = sum(sum(r[k] - r[k + 2] for r in byp[p]) for p in sample)
        den = sum(len(byp[p]) for p in sample)
        return num / den
    est = stat(ps)
    bs = sorted(stat([random.choice(ps) for _ in ps]) for _ in range(B))
    return est, bs[int(0.025 * B)], bs[int(0.975 * B)]
print(f"divisor-source test (a*d | Q-value of CF(sqrt p), e | a+d): primes {div[0]}, (a,d,e) tested {div[1]}, witnesses {div[2]}")
print("oracle  primes  cands  split%  jac+%  hitII ctrlII  excessII [95% CI]      hitI  ctrlI  excessI [95% CI]")
for o in ['A', 'A2', 'B', 'C', 'D1', 'D2', 'D3', 'F']:
    R = rows.get(o, [])
    if not R: print(o, 'none'); continue
    byp = collections.defaultdict(list)
    for r in R: byp[r[0]].append(r)
    n = len(R)
    sp = 100 * sum(r[7] for r in R) / n; jp = 100 * sum(r[6] == 1 for r in R) / n
    h2 = sum(r[2] for r in R) / n; c2 = sum(r[4] for r in R) / n
    h1 = sum(r[3] for r in R) / n; c1 = sum(r[5] for r in R) / n
    e2 = boot(byp, 2); e1 = boot(byp, 3)
    print(f"{o:5s} {len(byp):7d} {n:6d} {sp:6.1f} {jp:6.1f}  {h2:.3f} {c2:.3f} {e2[0]:+.4f} [{e2[1]:+.4f},{e2[2]:+.4f}]  {h1:.3f} {c1:.3f} {e1[0]:+.4f} [{e1[1]:+.4f},{e1[2]:+.4f}]")
# by stratum flag, all oracles pooled: excess within split / non-split
print("\npooled by allsplit flag (e every prime factor split in Q(sqrt p)):")
for flag in (1, 0):
    R = [r for o in rows for r in rows[o] if r[7] == flag]
    if not R: continue
    n = len(R)
    print(f" split={flag}: n={n} hitII {sum(r[2] for r in R)/n:.3f} ctrlII {sum(r[4] for r in R)/n:.3f} "
          f"hitI {sum(r[3] for r in R)/n:.3f} ctrlI {sum(r[5] for r in R)/n:.3f}")
