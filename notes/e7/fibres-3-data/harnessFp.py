"""Brief 145 item 3 (adapted from Brief 143 harnessF.py): soundness of the Theorem F'' certificate (thmFp).
Brief 143: soundness harness for Theorem F on Brief 132's 421 N (minU from falsify_2_400.out).
Maps phi: identity, BFF's phi for every hub, R random arbitrary maps; every hub h.  For the N with a covering
(minU = 0) also an adversarial hill climb over arbitrary phi that MINIMISES the LP value minus y_h (tries to make
Theorem F claim exclusion).  Violation = an exact certificate (thmF.certify) for an N whose minU is 0 (a covering
exists).  Also counts (N, phi) where Theorem F certifies but Theorem B (same phi) does not."""
import sys, re, random, time
sys.path.insert(0, '.'); sys.path.insert(0, '../fibres-2-data'); sys.path.insert(0, '../thmB-audit-data')
from thmF import *
from thmFp import certify_Fp
from thmB import phi_id, phi_bff, phi_random, bound

def margin(N, fac, ph, h):
    ok, info = certify_Fp(N, fac, ph, h)
    if ok: return 1e9, ok
    if 'V' in info: return Fibre(N, fac, ph, h).y[h] - float(info['V']), ok   # y_h - LP; > 0 would mean LP < y_h
    return -1e9, ok

rows = []
for line in open('../thmB-audit-data/falsify_2_400.out'):
    m = re.match(r'\s*(\d+)\s+\S+\s+minU (\d+)\s+(\(lb (\d+)\))?\s*(\S+)', line)
    if m: rows.append((int(m[1]), int(m[2]), int(m[4]) if m[4] else int(m[2]), m[5]))
R = int(sys.argv[1]) if len(sys.argv) > 1 else 20
CLIMB = sys.argv[2] if len(sys.argv) > 2 else 'all'   # 'all', 'none' or a comma list of N
ONLY = set(map(int, sys.argv[3].split(','))) if len(sys.argv) > 3 else None
if ONLY: rows = [r for r in rows if r[0] in ONLY]
rng = random.Random(143); t0 = time.time()
viol = 0; fpnotf = 0; fponly_N = set(); claims = 0; fnotb = 0; ncov = 0; undecided = []; tested = 0; fonly_N = set(); excl_N = set()
for N, hi, lo, st in rows:
    fac = factor(N); cov = (hi == 0)
    ncov += cov
    phis = [('id', phi_id(N))] + [('bff%d' % h, phi_bff(N, fac, h)) for h in range(len(fac))]
    phis += [('rnd', phi_random(N, rng, rng.random())) for _ in range(R)]
    for name, ph in phis:
        bB = bound(N, fac, ph, exact=False) is not None
        for h in range(len(fac)):
            ok, info = certify_Fp(N, fac, ph, h); tested += 1
            if ok and not certify(N, fac, ph, h)[0]: fpnotf += 1; fponly_N.add(N)
            if ok:
                claims += 1; excl_N.add(N)
                if cov: viol += 1; print('*** VIOLATION', N, name, h, info, flush=True)
                if lo == 0 and not cov: undecided.append(N)
                if not bB: fnotb += 1; fonly_N.add(N)
    if cov and (CLIMB == 'all' or (CLIMB != 'none' and str(N) in CLIMB.split(','))):   # adversarial climb on arbitrary phi, all hubs
        D = divisors(N); best = -1e18
        for h in range(len(fac)):
            cur = phi_id(N); bm, ok = margin(N, fac, cur, h)
            for _ in range(2):
                for m in rng.sample(D, len(D)):
                    for d in divisors(m):
                        if d == cur[m]: continue
                        old = cur[m]; cur[m] = d; mm, ok = margin(N, fac, cur, h)
                        if ok: viol += 1; print('*** VIOLATION (climb)', N, h, cur, flush=True)
                        if mm > bm: bm = mm
                        else: cur[m] = old
            best = max(best, bm)
        print('covering N %5d: best climbed (y_h - LP) = %.4f (must stay <= 0)' % (N, best), flush=True)
print('N', len(rows), 'with covering', ncov, '(N,phi,hub) tested', tested, 'exact exclusion claims', claims,
      'N excluded', len(excl_N), 'violations', viol, 'claims where B fails (same phi)', fnotb, 'on N', sorted(fonly_N),
      'claims on N with minU undecided', sorted(set(undecided)), '%.0fs' % (time.time() - t0))
print("claims where F'' certifies but Theorem F (LP) does not:", fpnotf, 'on N', sorted(fponly_N))
