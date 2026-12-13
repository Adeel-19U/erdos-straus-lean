# Brief 41 checks on type-B solutions (any P) listed by xi_bconv with ALLSOL=1 (research-notes, scripts/analysis).
#   ALLSOL=1 ./xi_bconv 17 5 4 200000 12 > sol5.txt ; python3 xi5_fresh_checks.py sol5.txt
# 1. the identities Z^2 = Delta P^2 - 16 d tau r^2 and (T P)^2 - Z^2 = 4 tau (P^2 + 4 d r^2), Z = 8 d tau r W - (4k + tau - 1) P;
# 2. where the solutions sit mod 5 (k = 4 mod 5 is the only class with a unit polynomial in k), and those with 17 | P.
import re, sys, collections
tau = 5
rows = [{k: int(v) for k, v in re.findall(r'(\w+)=(\d+)', L)} for L in open(sys.argv[1]) if L.startswith('SOL')]
ok = 0
for R in rows:
    k, d, r, s, A, W, P = R['k'], R['d'], R['r'], R['s'], R['A'], R['W'], R['P']
    T = 4*k - tau - 1; D = T*T - 4*tau; Z = 8*d*tau*r*W - (4*k + tau - 1)*P
    ok += (Z*Z == D*P*P - 16*d*tau*r*r) and ((T*P)**2 - Z*Z == 4*tau*(P*P + 4*d*r*r))
print("identities hold on", ok, "of", len(rows))
print("k mod 5, all solutions:", sorted(collections.Counter(R['k'] % 5 for R in rows).items()))
print("solutions with 17 | P (k, k mod 5, v17):", [(R['k'], R['k'] % 5, R['v']) for R in rows if R['v'] >= 1])
for m in range(50):   # eps = (T/5) theta - 1 is a unit of norm 1 when k = 4 mod 5
    k = 5*m + 4; T = 4*k - 6; c = T // 5; assert T % 10 == 0 and 5*c*c - c*T + 1 == 1
print("unit (T/5)theta - 1 has norm 1 for k = 4 mod 5 (checked m < 50)")
