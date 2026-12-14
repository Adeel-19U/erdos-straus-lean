import json
from refined import *
TH = 138.877
def phistar(caps):
    lo, hi = 0.0, 12.0
    for _ in range(14):
        mid = (lo+hi)/2
        v,_ = worst_on_line(mid, caps, step=0.1)
        lo, hi = (mid, hi) if v <= TH else (lo, mid)
    return lo
mid = [13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]
res = {}
pats = {
 "13..73 squarefree": {},
 "13 unbounded": {13:None},
 "13..73 cap 2": {p:2 for p in mid},
 "13..73 unbounded": {p:None for p in mid},
}
for name,c in pats.items():
    res[name] = phistar(c); print(f"Phi* [{name}] = {res[name]:.4f}", flush=True)
json.dump(res, open('phistar.json','w'), indent=1)
# head: optimistic test
heads = {
 "3,5,7,11 squarefree": {3:1,5:1,7:1,11:1},
 "3^2": {3:2,5:1,7:1,11:1},
 "3^3": {3:3,5:1,7:1,11:1},
 "3^inf": {3:None,5:1,7:1,11:1},
 "5^inf": {3:1,5:None,7:1,11:1},
 "7^inf": {3:1,5:1,7:None,11:1},
 "11^inf": {3:1,5:1,7:1,11:None},
 "3^2,5^2": {3:2,5:2,7:1,11:1},
 "3^inf,5^inf": {3:None,5:None,7:1,11:1},
 "all head unbounded": {3:None,5:None,7:None,11:None},
}
hout = {}
for name,h in heads.items():
    L1,L3 = head_L(h)
    for mname, m in [("13..73 sqfree",{}),("13..73 unbounded",{p:None for p in mid})]:
        v,_ = f21(1+(L3-1)/3, L3, m)
        phi_lb = L3 - 0.75*(1+(L3-1)/3)
        hout[name+" | "+mname] = (L3, phi_lb, v)
        print(f"head {name:22s} {mname:17s} L3={L3:.4f}  best-case f21={v:10.3f}  {'PASS' if v<=TH else 'FAIL'}", flush=True)
json.dump(hout, open('head.json','w'), indent=1)
