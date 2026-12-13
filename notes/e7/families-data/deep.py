"""Many-start hill climb at the limit for given prime tuples (float screen of the best rule set)."""
import random, sys
from families import *
for arg in sys.argv[1:]:
    P = [int(x) for x in arg.split(',')]; rng = random.Random(1); allr = all_rules(P)
    starts = [bff_rules(len(P)), template(P), []]
    for t in range(25):
        R = []
        for r in rng.sample(allr, rng.randint(3, min(60, len(allr)))):
            if all(x[1] != r[1] for x in R): R.append(r)
        starts.append(R)
    best = max((search(P, [st], seed=i) for i, st in enumerate(starts)), key=lambda x: x[1])
    print(P, 'best limit Z(1) = %.6f' % best[1], desc(P, best[0]), flush=True)
