# Mixed moduli for the generalised type-ad system (notes/xi5-ad.md §5.2).
# 1. all (t,u)-orbits for d1 <= D1, s <= S (xi_ad_tu.tu_orbits, u-search capped at UCAP);
# 2. "useful" orbits: some element meets every side condition with 17^2 | R;
# 3. for each N' <= NMAX prime to 17: is there an element of a useful orbit with every side condition,
#    17^2 | R and R = 17^i (mod N')?   (exact modular walk along the orbit; see xi_ad_tu.reach_tu)
# usage: python3 xi_ad_mixed.py tau D1 S UCAP NMAX out.json [N1,N2,...]   (optional list replaces 1..NMAX)
import sys, json, xi_ad_tu as m
tau, D1, S, UC, NMAX = map(int, sys.argv[1:6]); out = sys.argv[6]
obs = m.tu_orbits(tau, D1, S, XCAP=10**400, UCAP=UC)
useful = [o for o in obs if any(ok for r, ok in m.reach_tu(tau, o, 2, 1, 60000))]
print(f"tau={tau} d1<={D1} s<={S}: {len(obs)} orbits, {len(useful)} useful", flush=True)
res = {}
Nlist = [int(v) for v in sys.argv[7].split(',')] if len(sys.argv) > 7 else range(1, NMAX + 1)
for N in Nlist:
    if N % 17 == 0: continue
    pw = set(); z = 1 % N
    for _ in range(N + 1): pw.add(z); z = z * 17 % N
    res[N] = None
    for o in useful:
        rs = set(r for r, ok in m.reach_tu(tau, o, 2, N, 60000) if ok)
        if rs & pw: res[N] = [o['d1'], o['s'], o['D'], list(o['v'])]; break
fail = [N for N, v in res.items() if v is None]
print(f"N' tested {len(res)}: {len(res) - len(fail)} reached; failures {fail}; hits {[(N, v) for N, v in res.items() if v][:12]}")
json.dump(dict(tau=tau, D1=D1, S=S, UCAP=UC, orbits=len(obs),
               useful=[[o['d1'], o['s'], o['D'], list(o['v'])] for o in useful],
               result={str(k): v for k, v in res.items()}, failures=fail), open(out, 'w'))
