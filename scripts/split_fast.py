# Split listed classes r mod M0 into the Q classes r + M0·j mod Q·M0 and keep the classes whose
# every piece has a congruence witness or an Elsholtz–Tao family (or, for a new prime Q, is
# divisible by Q). Vectorized version of split_search.py + split_build.py for large M0; writes
# the JSON that gen_split.py reads. Lean re-checks everything.
#   usage: split_fast.py M0 Q listed.json out.json
import json, sys
import numpy as np
from big_pipeline import witnesses, family_tags, first_family

M0, Q = int(sys.argv[1]), int(sys.argv[2]); L0 = json.load(open(sys.argv[3])); OUT = sys.argv[4]
MM = M0 * Q
new_prime = M0 % Q != 0 and all(Q % k for k in range(2, Q))
pieces = [(r, r + M0 * j) for r in L0 for j in range(Q)]
vals = np.array([s for _, s in pieces], dtype=np.int64)
kind = np.full(len(vals), -1, dtype=np.int64)
wa = np.zeros(len(vals), dtype=np.int64); wb = np.zeros_like(wa); wx = np.zeros_like(wa)
if new_prime: kind[vals % Q == 0] = 3
witnesses(MM, vals, kind, wa, wb, wx)
open_idx = np.nonzero(kind < 0)[0]
tags = family_tags(MM, vals[open_idx])
fam = {}
for j, tl in tags.items():
    f = first_family(int(vals[open_idx[j]]), tl, MM)
    if f: fam[int(open_idx[j])] = f; kind[open_idx[j]] = 4
ok = {}
for i, (r, _) in enumerate(pieces):
    ok[r] = ok.get(r, True) and kind[i] >= 0
classes = [r for r in L0 if ok[r]]
cs = set(classes)
out = dict(M0=M0, Q=Q, classes=classes,
           div=[int(vals[i]) for i, (r, _) in enumerate(pieces) if r in cs and kind[i] == 3],
           wit=[[int(vals[i]), [int(kind[i]), int(wa[i]), int(wb[i]), int(wx[i])]]
                for i, (r, _) in enumerate(pieces) if r in cs and kind[i] in (1, 2)],
           fam=[fam[i] for i, (r, _) in enumerate(pieces) if r in cs and kind[i] == 4])
print(f"Q={Q}: {len(classes)} of {len(L0)} classes covered; open pieces {int((kind < 0).sum())}")
json.dump(out, open(OUT, "w"))
