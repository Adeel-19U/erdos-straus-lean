"""Brief 130 cross-check: thm.py (per-divisor choices) reproduces Brief 127's general.py Z(1) exactly on its recorded
rule sets (all S and T entries below 4,583,103,525 and every 50th II entry), and opt.c's descent never does worse."""
import sys, ast, subprocess
sys.path.insert(0, '../beyond-bff-data'); sys.path.insert(0, '../bff-data')
from fractions import Fraction as Fr
import general, scan2
from shearer_slab import Zpoly, ev
from thm import theorem, divisors, supp, fac_of
def to_choice(fac, rules):
    ch = {}
    for e in divisors(fac):
        S = frozenset(i for i in range(len(fac)) if e[i])
        for a, T in rules:
            if T == S and e[a] == 1: ch[e] = supp(e) ^ (1 << a); break
    return ch
rec = []
for f in ('../beyond-bff-data/pass_2e9.txt', '../beyond-bff-data/pass_2e10.txt'):
    for line in open(f):
        t = line.split(maxsplit=2); n = int(t[0])
        if n < 4583103525: rec.append((n, t[1], t[2] if len(t) > 2 else None))
k = 0; mism = 0; worse = 0; cnt = 0
for n, tag, R in rec:
    if tag == 'II':
        k += 1
        if k % 50: continue
    fac = fac_of(n); m = len(fac)
    if tag == 'II': rules = general.bff_rules(fac, range(1, m))
    elif tag == 'T': rules = scan2.template(fac)
    else: rules = [(a, frozenset(S)) for a, S in ast.literal_eval(R)]
    z127 = ev(Zpoly(general.ubar(fac, rules, True), m), Fr(1))
    P, ok, y, _ = theorem(fac, to_choice(fac, rules)); z = ev(P, Fr(1))
    mism += (z != z127)
    out = subprocess.run(['./opt', '1', '0'] + [str(x) for t in fac for x in t], capture_output=True, text=True).stdout
    zo = float(out.split()[1]); worse += (zo < float(z127) - 1e-9); cnt += 1
print('checked', cnt, 'exact mismatches', mism, 'opt descent worse than Brief 127', worse)
