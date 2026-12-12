# Follow uncovered classes through further primes. Start from the listed classes of a tree whose
# only non-square prime is P; at each new prime q, split every survivor into its q lifts and keep
# the lifts with no reason (divisor, congruence witness, Elsholtz–Tao family), as gen_tree.py
# would. Prints, per prime, how many survive and how many of the survivors are squares mod q.
# Search guide only (bounded search, nothing trusted).
#   usage: survivors.py <Base.lean> <M> <P> q1,q2,... [shard/nshards] [out.json]
import os, re, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from frontier import has_reason, prime_factors   # noqa: E402  (frontier.py's search)

src = open(sys.argv[1]).read(); M = int(sys.argv[2]); P = int(sys.argv[3])
QS = [int(q) for q in sys.argv[4].split(",")]
listed = []
for m in re.finditer(r"def \w+Listed\d* : List Nat := \[(.*?)\]", src, re.S):
    listed += [int(x) for x in m.group(1).replace("\n", " ").split(",") if x.strip()]
def qr(r, q): return r % q and pow(r % q, (q - 1) // 2, q) == 1
S = [r for r in listed if [p for p in prime_factors(M) if p > 7 and not qr(r, p)] == [P]]
if len(sys.argv) > 5:                       # divide the starting classes into shards
    k, n = map(int, sys.argv[5].split("/")); S = S[k::n]
print(f"start: {len(S)} listed classes mod {M} whose only non-square prime is {P}", flush=True)
log = {"M": M, "P": P, "start": S, "steps": []}
mod = M
for q in QS:
    vals = np.array([c + mod * j for c in S for j in range(q)], dtype=object if mod * q > 2**62 else np.int64)
    ok = has_reason(mod * q, vals, need=q)   # earlier moduli already failed for every survivor
    S = [int(vals[i]) for i in range(len(vals)) if not ok[i]]
    mod *= q
    sq = sum(1 for c in S if qr(c, q))
    print(f"after {q}: {len(S)} survivors mod {mod} ({sq} squares mod {q}, {len(S) - sq} not); "
          f"lifts tried {len(vals)}", flush=True)
    log["steps"].append({"q": q, "lifts": len(vals), "survivors": len(S), "squares": sq, "mod": mod})
    if len(sys.argv) > 6:
        import json; json.dump(log, open(sys.argv[6], "w"))
    if not S: break
