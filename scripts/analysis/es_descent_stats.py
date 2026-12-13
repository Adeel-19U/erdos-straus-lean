#!/usr/bin/env python3
"""es_descent_stats.py -- Brief 112: statistics on es_descent.c output.  [computed]

Usage: es_descent_stats.py label file [label file ...]
For each file: (a) Mordell-class rate of q (F: factors of failing N_T(e); A: QR factors, same (T,e), random prime in
the same class mod 840 near p; B: same, random prime = 1 mod 24 outside Mordell's classes), stratified by e;
(b) e1(q) and Pmin(q)/log^3 q among Mordell q, by size bin; (c) per-p Spearman correlation between hardness of p and
of its q; lift rates.  Error bars: 95% bootstrap over p (cluster bootstrap, 400 resamples).
"""
import sys, math, random
from collections import defaultdict

random.seed(112)

def load(fn):
    P, R = {}, []
    for line in open(fn):
        t = line.split()
        if t[0] == 'P':
            p, n2, eII, eI, pm = int(t[1]), int(t[2]), int(t[3]), int(t[4]), int(t[5])
            e1 = min(x for x in (eII, eI) if x > 0)
            P[p] = dict(n2=n2, e1=e1, pmin=pm)
            cur = p
        else:
            tag = t[0]; v = list(map(int, t[1:]))
            R.append(dict(tag=tag, owner=cur, p=v[0], T=v[1], e=v[2], q=v[3], qr=v[4], mord=v[5], e1=v[6],
                          eII=v[7], eI=v[8], pmin=v[9], lt=v[10], lift=v[11], liftc=v[12], fails=v[13]))
    return P, R

def boot(R, f, sel, B=400):
    """mean of f over records with sel, cluster bootstrap over owner p; returns (mean, lo, hi, n)"""
    by = defaultdict(list)
    for r in R:
        if sel(r): by[r['owner']].append(f(r))
    keys = list(by)
    if not keys: return (float('nan'),) * 3 + (0,)
    tot = sum(sum(v) for v in by.values()); n = sum(len(v) for v in by.values())
    ms = []
    for _ in range(B):
        s = c = 0
        for _ in keys:
            v = by[keys[random.randrange(len(keys))]]; s += sum(v); c += len(v)
        ms.append(s / c)
    ms.sort()
    return tot / n, ms[int(0.025 * B)], ms[int(0.975 * B)], n

def fmt(m):
    return f"{m[0]:.4f} [{m[1]:.4f}, {m[2]:.4f}] (n={m[3]})"

def spearman(x, y):
    def rk(a):
        o = sorted(range(len(a)), key=lambda i: a[i]); r = [0] * len(a); i = 0
        while i < len(a):
            j = i
            while j + 1 < len(a) and a[o[j + 1]] == a[o[i]]: j += 1
            for k in range(i, j + 1): r[o[k]] = (i + j) / 2
            i = j + 1
        return r
    rx, ry = rk(x), rk(y); n = len(x); mx = sum(rx) / n; my = sum(ry) / n
    sxy = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    sx = math.sqrt(sum((a - mx) ** 2 for a in rx)); sy = math.sqrt(sum((b - my) ** 2 for b in ry))
    return sxy / (sx * sy) if sx and sy else float('nan')

def spear_boot(x, y, B=300):
    n = len(x); v = []
    for _ in range(B):
        idx = [random.randrange(n) for _ in range(n)]
        v.append(spearman([x[i] for i in idx], [y[i] for i in idx]))
    v.sort(); return spearman(x, y), v[int(0.025 * B)], v[int(0.975 * B)], n

def report(label, fn):
    P, R = load(fn)
    print(f"## {label}: {len(P)} primes p, {sum(r['tag']=='F' for r in R)} F records, "
          f"{sum(r['tag']=='A' for r in R)} A, {sum(r['tag']=='B' for r in R)} B")
    F = lambda r: r['tag'] == 'F'
    Fq = lambda r: r['tag'] == 'F' and r['qr'] == 1
    print("share of F factors that are QR mod p:", fmt(boot(R, lambda r: r['qr'] == 1, F)))
    print("(a) Mordell-class rate of q (all sizes; random-prime base rate 6/192 = 0.03125)")
    for name, sel in [('F all', F), ('F, q QR mod p', Fq), ('A', lambda r: r['tag'] == 'A'),
                      ('A, e fails for p\'', lambda r: r['tag'] == 'A' and r['fails']),
                      ('A, e works for p\'', lambda r: r['tag'] == 'A' and not r['fails']),
                      ('B', lambda r: r['tag'] == 'B')]:
        print(f"   {name:22s}", fmt(boot(R, lambda r: r['mord'], sel)))
    print("   by e (F-QR vs A vs B):")
    es = sorted({r['e'] for r in R if r['tag'] == 'F'})
    for e in es[:12]:
        row = [boot(R, lambda r: r['mord'], lambda r, t=t: r['tag'] == t and r['e'] == e and (t != 'F' or r['qr'] == 1))
               for t in 'FAB']
        if row[0][3] < 30: continue
        print(f"     e={e:4d}  F {row[0][0]:.4f}±{(row[0][2]-row[0][1])/2:.4f} (n={row[0][3]})   "
              f"A {row[1][0]:.4f}±{(row[1][2]-row[1][1])/2:.4f} (n={row[1][3]})   B {row[2][0]:.4f}±{(row[2][2]-row[2][1])/2:.4f}")
    print("(b) hardness of Mordell-class q (e1 = least e of either kind; Pmin/log^3 q), by size of q")
    for lo, hi in [(0, 6), (6, 8), (8, 10), (10, 13)]:
        line = f"   log10 q in [{lo},{hi}): "
        for t in 'FAB':
            sel = lambda r, t=t: (r['tag'] == t and r['mord'] and (t != 'F' or r['qr'] == 1)
                                   and lo <= math.log10(r['q']) < hi)
            m1 = boot(R, lambda r: r['e1'], sel)
            m2 = boot(R, lambda r: r['pmin'] / math.log(r['q']) ** 3 if r['pmin'] > 0 else 0, sel)
            m3 = boot(R, lambda r: r['e1'] >= 11, sel)
            if m1[3]: line += f"{t}: e1 {m1[0]:.2f}±{(m1[2]-m1[1])/2:.2f}, P[e1≥11] {m3[0]:.3f}, Pmin/log³ {m2[0]:.4f}±{(m2[2]-m2[1])/2:.4f} (n={m1[3]})  "
        print(line)
    print("   all q (not only Mordell): P[e1>=7], P[e1>=11]")
    for t in 'FAB':
        sel = lambda r, t=t: r['tag'] == t and (t != 'F' or r['qr'] == 1) and r['q'] % 4 == 1
        print(f"     {t} (q=1 mod 4):", fmt(boot(R, lambda r: r['e1'] >= 7, sel)), fmt(boot(R, lambda r: r['e1'] >= 11, sel)))
    # (c) per-p correlation
    agg = defaultdict(lambda: [0, 0, 0, 0])
    for r in R:
        if r['tag'] == 'F' and r['qr'] == 1:
            a = agg[r['owner']]; a[0] += 1; a[1] += r['mord']; a[2] += r['e1'] >= 7; a[3] += r['e1']
    ps = [p for p in P if agg[p][0] > 0]
    if len(ps) > 30:
        print("(c) Spearman over p (95% bootstrap):")
        for hn in ['e1', 'pmin', 'n2']:
            x = [P[p][hn] for p in ps]
            for yn, yf in [('frac Mordell q', lambda a: a[1] / a[0]), ('frac q with e1>=7', lambda a: a[2] / a[0]),
                           ('mean e1(q)', lambda a: a[3] / a[0])]:
                y = [yf(agg[p]) for p in ps]
                s = spear_boot(x, y)
                print(f"   {hn:5s} vs {yn:18s}: {s[0]:+.3f} [{s[1]:+.3f}, {s[2]:+.3f}] (n={s[3]})")
    print("lift (2): p has a witness with modulus | 4k*m_q (q's least-e witness)  vs control m from a random prime")
    print("   F lift      ", fmt(boot(R, lambda r: r['lift'] == 1, lambda r: F(r) and r['lift'] >= 0)))
    print("   F control   ", fmt(boot(R, lambda r: r['liftc'] == 1, lambda r: F(r) and r['liftc'] >= 0)))
    print("   F lift, q<p ", fmt(boot(R, lambda r: r['lift'] == 1, lambda r: F(r) and r['lift'] >= 0 and r['lt'])))
    print("   skipped (too many divisors):", sum(1 for r in R if F(r) and r['lift'] == -1))
    print()

if __name__ == '__main__':
    a = sys.argv[1:]
    for i in range(0, len(a), 2): report(a[i], a[i + 1])

def matched(label, fn):
    """F vs A restricted to e failing for p' (the fair baseline), per (T, e) and e-mix weighted; (c) with the
    expected Mordell rate per (T, e) from A-fails removed, and the same correlation for A-fails as a control."""
    P, R = load(fn)
    rate = defaultdict(lambda: [0, 0])
    for r in R:
        if r['tag'] == 'A' and r['fails']:
            k = (r['T'], r['e']); rate[k][0] += r['mord']; rate[k][1] += 1
    exp = lambda r: (rate[(r['T'], r['e'])][0] / rate[(r['T'], r['e'])][1]) if rate[(r['T'], r['e'])][1] >= 50 else None
    Fs = [r for r in R if r['tag'] == 'F' and r['qr'] == 1 and exp(r) is not None]
    print(f"## {label}: matched baseline (A with e failing for p', same T and e)")
    print("   F observed Mordell rate  ", fmt(boot(Fs, lambda r: r['mord'], lambda r: True)))
    print("   expected from A-fails    ", fmt(boot(Fs, exp, lambda r: True)))
    print("   excess (obs - exp)       ", fmt(boot(Fs, lambda r: r['mord'] - exp(r), lambda r: True)))
    for T in (2, 1):
        for e in (3, 7, 11, 15, 19, 23):
            sel = lambda r: r['T'] == T and r['e'] == e
            m = boot(Fs, lambda r: r['mord'] - exp(r), sel)
            if m[3] >= 200: print(f"     T={'II' if T==2 else 'I '} e={e:3d}: excess {m[0]:+.4f} [{m[1]:+.4f}, {m[2]:+.4f}] (n={m[3]}, exp {exp(next(r for r in Fs if sel(r))):.4f})")
    for tag, src in [('F (residual)', [(r, r['mord'] - exp(r)) for r in Fs]),
                     ('A-fails control', [(r, r['mord'] - exp(r)) for r in R if r['tag'] == 'A' and r['fails'] and exp(r) is not None])]:
        agg = defaultdict(list)
        for r, v in src: agg[r['owner']].append(v)
        ps = [p for p in P if agg[p]]
        for hn in ('e1', 'pmin', 'n2'):
            s = spear_boot([P[p][hn] for p in ps], [sum(agg[p]) / len(agg[p]) for p in ps])
            print(f"   (c) {tag:16s} {hn:5s} vs mean(mord - expected): {s[0]:+.3f} [{s[1]:+.3f}, {s[2]:+.3f}] (n={s[3]})")
    print()

if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == '--matched':
    pass

def pooled_by_hardness(label, fn):
    """pooled excess Mordell rate (obs - expected from A-fails at same T, e) by bins of e1(p) and n2(p); F vs A-fails"""
    P, R = load(fn)
    rate = defaultdict(lambda: [0, 0])
    for r in R:
        if r['tag'] == 'A' and r['fails']:
            k = (r['T'], r['e']); rate[k][0] += r['mord']; rate[k][1] += 1
    exp = lambda r: (rate[(r['T'], r['e'])][0] / rate[(r['T'], r['e'])][1]) if rate[(r['T'], r['e'])][1] >= 50 else None
    print(f"## {label}: pooled excess Mordell rate of q by hardness of p (F: q | failing N_T(e) of p, QR mod p; "
          f"A-fails: control primes p' at the same e)")
    for hn, bins in [('e1', [(3, 12), (12, 24), (24, 40), (40, 10**9)]), ('n2', [(0, 14), (14, 20), (20, 30), (30, 10**9)]),
                     ('pmin', [(0, 1000), (1000, 2500), (2500, 5000), (5000, 10**9)])]:
        for lo, hi in bins:
            row = []
            for t in ('F', 'A'):
                sel = lambda r: (r['tag'] == t and exp(r) is not None and lo <= P[r['owner']][hn] < hi and
                                 (r['qr'] == 1 if t == 'F' else r['fails']))
                row.append(boot(R, lambda r: r['mord'] - exp(r), sel))
            if row[0][3] >= 100:
                print(f"   {hn:4s} in [{lo},{hi}): F {row[0][0]:+.4f} [{row[0][1]:+.4f},{row[0][2]:+.4f}] (n={row[0][3]})   "
                      f"A-fails {row[1][0]:+.4f} [{row[1][1]:+.4f},{row[1][2]:+.4f}] (n={row[1][3]})")
    print()
