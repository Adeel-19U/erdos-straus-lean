# Follow uncovered classes through further primes and prime powers. Start from the listed classes
# of a tree whose only non-square prime is P ("near-squares"); at each step multiply the modulus
# by one prime q (a new prime, or one already dividing it, which refines by q^2, 2^4, 3^2, ...),
# split every survivor into its q lifts and keep the lifts with no reason (divisor, congruence
# witness, Elsholtz–Tao family), as gen_tree.py would. Only moduli divisible by the new q-part are
# searched: every other divisor of the new modulus divides the old one, where the parent failed.
# Prints, per step, how many lifts are squares at q (squares of units mod q for odd q; ≡ 1 mod 8
# for q = 2), and how many of those, and of the others, survive.
# Search guide only (bounded search, nothing trusted).
#   usage: survivors.py <Base.lean> <M> <P> <steps> [shard/nshards] [out.json] [--slow] [--sample N]
#   steps: comma-separated; "q" multiplies the modulus by q, "q^k" raises the q-part to q^k
#   (one step per extra factor of q), e.g. 2^4,3^2,29,31,29^2,31^2.
#   --slow uses frontier.has_reason (the original search); the default, fastreason.has_reason,
#   gives the same answers (same candidate lists, same cap) much faster.
#   --resume run.json: continue from the survivors of the last step of an earlier run (steps
#   are then relative to that run's final modulus; "start" in the new log is those survivors).
#   --seed S: seed for --sample (default 12345).
#   --sample N: when more than N survive a step, continue from a uniform random sample of N of
#   them (seeded); later counts are then for the sample, and rates are estimates.
import json, os, random, re, sys, time
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from frontier import prime_factors   # noqa: E402

args = [a for a in sys.argv[1:]]
SLOW = "--slow" in args; args = [a for a in args if a != "--slow"]
SAMPLE = None
RESUME = None
SEED = 12345
if "--seed" in args:
    i = args.index("--seed"); SEED = int(args[i + 1]); del args[i:i + 2]
if "--resume" in args:
    i = args.index("--resume"); RESUME = args[i + 1]; del args[i:i + 2]
if "--sample" in args:
    i = args.index("--sample"); SAMPLE = int(args[i + 1]); del args[i:i + 2]
if SLOW: from frontier import has_reason        # noqa: E402
else: from fastreason import has_reason         # noqa: E402

src = open(args[0]).read(); M = int(args[1]); P = int(args[2])

def vq(n, q):
    k = 0
    while n % q == 0: n //= q; k += 1
    return k

def plan(steps, mod):
    res = []
    for tok in steps.split(","):
        if "^" in tok:
            q, k = map(int, tok.split("^")); n = max(0, k - vq(mod, q))
        else:
            q, n = int(tok), 1
        for _ in range(n): res.append(q); mod *= q
    return res

prev = json.load(open(RESUME)) if RESUME else None
start_mod = prev["steps"][-1]["mod"] if prev else M
QS = plan(args[3], start_mod)
listed = []
for m in re.finditer(r"def \w+Listed\d* : List Nat := \[(.*?)\]", src, re.S):
    listed += [int(x) for x in m.group(1).replace("\n", " ").split(",") if x.strip()]
def qr(r, q): return r % q and pow(r % q, (q - 1) // 2, q) == 1
def square_at(r, q): return r % 8 == 1 if q == 2 else bool(qr(r, q))
S = [r for r in listed if [p for p in prime_factors(M) if p > 7 and not qr(r, p)] == [P]]
if prev:                                   # continue from the last step of an earlier run
    S = prev["steps"][-1]["survivor_classes"]; assert S is not None and prev["P"] == P
rest = args[4:]; OUT = None
for a in rest:
    if "/" in a and not a.endswith(".json"):   # divide the starting classes into shards
        k, n = map(int, a.split("/")); S = S[k::n]
    else: OUT = a
print(f"start: {len(S)} classes mod {start_mod} whose only non-square prime is {P}{' (resumed)' if prev else ''}; "
      f"steps {QS}{' (slow search)' if SLOW else ''}", flush=True)
log = {"M": M, "P": P, "start": S, "steps": [], "sample": SAMPLE, "resumed_from": RESUME}
mod = start_mod; rng = random.Random(SEED); sampled = bool(prev and any(
    st.get("kept_sample") or st.get("sampled_input") for st in prev["steps"]))
if SAMPLE and len(S) > SAMPLE:
    S = sorted(rng.sample(S, SAMPLE)); sampled = True
    print(f"  starting from a random sample of {SAMPLE}", flush=True)
for q in QS:
    t0 = time.time()
    new = mod * q
    need = q ** vq(new, q)
    vals = np.array([c + mod * j for c in S for j in range(q)], dtype=np.int64)
    if SLOW and new > 2**62: vals = vals.astype(object)
    ok = has_reason(new, vals, need=need)
    sqv = np.array([square_at(int(v), q) for v in vals], dtype=bool)
    S = [int(vals[i]) for i in range(len(vals)) if not ok[i]]
    mod = new
    st = {"q": q, "need": need, "mod": mod, "parents": len(vals) // q, "lifts": len(vals),
          "sq_lifts": int(sqv.sum()), "sq_survivors": int((sqv & ~ok).sum()),
          "nonsq_lifts": int((~sqv).sum()), "nonsq_survivors": int((~sqv & ~ok).sum()),
          "survivors": len(S), "sampled_input": sampled, "seconds": round(time.time() - t0, 1)}
    rate = st["survivors"] / max(1, st["lifts"])
    print(f"after {q} (q-part {need}): {len(S)} of {len(vals)} lifts survive mod {mod} "
          f"(rate {rate:.4f}); squares at {q}: {st['sq_survivors']} of {st['sq_lifts']}, "
          f"others: {st['nonsq_survivors']} of {st['nonsq_lifts']}"
          f"{' [from a sample]' if sampled else ''}; {st['seconds']}s", flush=True)
    if SAMPLE and len(S) > SAMPLE:
        S = sorted(rng.sample(S, SAMPLE)); sampled = True; st["kept_sample"] = SAMPLE
        print(f"  continuing from a random sample of {SAMPLE}", flush=True)
    st["survivor_classes"] = S if len(S) <= 200000 else None
    log["steps"].append(st)
    if OUT: json.dump(log, open(OUT, "w"))
    if not S: break
