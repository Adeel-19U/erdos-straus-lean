# Polynomial families for the classes mod M left after congruence witnesses and divisors.
# usage: big_families.py M left.json out.json [maxd maxc]  — writes progress incrementally.
import json, sys, time
M = int(sys.argv[1]); LEFT = sys.argv[2]; OUT = sys.argv[3]
lim = sys.argv[4:6] or ['600', '600']
sys.argv = ['families.py', '11', '/dev/null'] + lim
g = {}; exec(open(__file__.replace('analysis/big_families.py', 'families.py')).read().split('if __name__')[0], g)
g['M'] = M
left = json.load(open(LEFT))
sq = {x * x % M for x in range(M)}
todo = [r for r in left if r not in sq]
found, t0 = [], time.time()
for i, r in enumerate(todo):
    f = g['find'](r)
    if f: found.append(f)
    if i % 50 == 0 or i == len(todo) - 1:
        json.dump(found, open(OUT, 'w'))
        print(f"{i + 1}/{len(todo)} tried, {len(found)} found, {time.time() - t0:.0f}s", flush=True)
