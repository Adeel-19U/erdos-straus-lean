"""Brief 132 step 2: brute-force falsification of Theorem B.
For each N: exact minU (CP-SAT; or an upper bound = best covering found, or Brief 97's exact value), then Theorem B's
guarantee prod(y)*Z(1) for many enlargement maps phi: identity, BFF's phi for every hub, random arbitrary phi, and an
adversarial hill climb that MAXIMISES the guarantee over arbitrary phi. Violation = guarantee > minU (or > a found
covering's leftover). Float screen for the search; the best phi per N is re-certified exactly (thmB.bound)."""
import sys, random, time
from fractions import Fraction as Fr
from thmB import factor, divisors, bound, phi_id, phi_random, phi_bff
from minu import minU

def fbound(N, fac, phi):
    b = bound(N, fac, phi, exact=False)
    return -1.0 if b is None else float(b)

def climb(N, fac, rng, start, rounds=3):
    D = divisors(N); cur = dict(start); best = fbound(N, fac, cur)
    for _ in range(rounds):
        imp = False
        for m in rng.sample(D, len(D)):
            for d in divisors(m):
                if d == cur[m]: continue
                old = cur[m]; cur[m] = d; b = fbound(N, fac, cur)
                if b > best + 1e-9: best, imp = b, True
                else: cur[m] = old
        if not imp: break
    return cur, best

KNOWN97 = {105:35,135:43,165:63,189:71,315:74,375:157,495:138,525:155,585:170,693:230,735:231,945:191,1575:314,4725:791}

def run(N, tl, nrand, rng):
    fac = factor(N)
    if N in KNOWN97 and N > 735: lo = hi = KNOWN97[N]; st = 'Brief97'
    else:
        lo, hi, st = minU(N, tl)
        if N in KNOWN97: assert KNOWN97[N] == hi or st != 'OPTIMAL', (N, hi)
    truth = hi                      # exact if OPTIMAL; otherwise an upper bound on minU (a real system attains it)
    cands = [('id', phi_id(N))] + [('bff%d' % h, phi_bff(N, fac, h)) for h in range(len(fac))]
    cands += [('rnd', phi_random(N, rng, rng.random())) for _ in range(nrand)]
    best = (-1.0, None, None); viol = 0
    for name, ph in cands:
        b = fbound(N, fac, ph)
        if b > truth + 1e-9: viol += 1
        if b > best[0]: best = (b, name, ph)
    if best[2] is not None:
        ph, bb = climb(N, fac, rng, best[2])
        if bb > best[0]: best = (bb, 'climb', ph)
    # exact re-certification of the best phi
    eb = bound(N, fac, best[2]) if best[0] >= 0 else None
    flag = eb is not None and eb > truth
    return dict(N=N, fac=fac, minU=truth, lo=lo, status=st, best=float(eb) if eb is not None else None,
                via=best[1], violation=flag or viol > 0)

if __name__ == '__main__':
    lo, hi, tl, nrand = map(float, sys.argv[1:5]); extra = [int(a) for a in sys.argv[5:]]
    rng = random.Random(132); Ns = [n for n in range(int(lo), int(hi) + 1) if len(factor(n)) >= 1] + extra
    nv = 0; t0 = time.time()
    for N in Ns:
        r = run(N, tl, int(nrand), rng); nv += r['violation']
        print('%6d %-22s minU %s %-8s %-9s bestB %s via %-6s %s' % (N, '.'.join('%d^%d' % f for f in r['fac']),
              r['minU'], '(lb %d)' % r['lo'] if r['status'] != 'OPTIMAL' else '', r['status'],
              'none' if r['best'] is None else '%.2f' % r['best'], r['via'], '*** VIOLATION ***' if r['violation'] else ('tight' if r['best'] is not None and abs(r['best']-r['minU'])<1e-9 else 'ok')), flush=True)
    print('N tested', len(Ns), 'violations', nv, '%.0fs' % (time.time() - t0))
