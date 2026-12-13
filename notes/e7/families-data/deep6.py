"""Harder search at the limit for S = {3,5,7,11,13,17}: many random starts + hill climb (float screen)."""
import random
from families import *
P = [3,5,7,11,13,17]; rng = random.Random(2026); best = (-9, None)
starts = [bff_rules(6), template(P), []]
allr = all_rules(P)
for t in range(40):
    R = []
    for r in rng.sample(allr, rng.randint(3, 40)):
        if all(x[1] != r[1] for x in R): R.append(r)
    starts.append(R)
for i, st in enumerate(starts):
    R, z = search(P, [st], seed=i)
    if z > best[0]: best = (z, R); print(i, '%.6f' % z, desc(P, R), flush=True)
print('BEST %.6f' % best[0])
