#!/usr/bin/env python3
"""he_model_fit.py -- Brief 66: predicted max e1 over hard primes p <= x from per-e failure rates.  [heuristic]

Input: he_sim / he_emp output files (columns e, fail_II, fail_I, fail_both ...).
Model: P(e1 > E) = prod_{e <= E} f(e) (independent e), f(e) = fail_both.
Predicted max e1 over p <= x: the least E with pi_h(x) * P(e1 > E) * K <= 1, where pi_h(x) = li(x)/32 is
the number of primes <= x in Mordell's six classes (6 of phi(840) = 192 classes) and K is a correction for
the positive dependence between different e (K = 1: independent; the data at 10^9 give K ~ 2..5).
Also prints sum_{e<=E} P_e with P_e = 1 - f(e), and the shape e * P_e / ln x (first-moment regime).
A thinned e-grid (he_joint 5th argument) is detected and each row counts st times.
Usage: he_model_fit.py log10x file [K]
"""
import sys, math

def li(x):
    # li(x) ~ x/ln x * sum k!/ln^k x (asymptotic, fine for x >= 1e6)
    L = math.log(x); s, t = 0.0, 1.0
    for k in range(0, 12):
        s += t; t *= (k + 1) / L
    return x / L * s

def load(fn):
    rows = []
    for line in open(fn):
        if line.startswith('#') or not line.strip():
            continue
        c = line.split()
        try:
            rows.append((int(c[0]), float(c[3])))
        except (ValueError, IndexError):
            pass
    return rows

def main():
    lx = float(sys.argv[1]); fn = sys.argv[2]; K = float(sys.argv[3]) if len(sys.argv) > 3 else 1.0
    x = 10.0 ** lx; lnx = lx * math.log(10); pih = li(x) / 32
    rows = load(fn)
    st = (rows[1][0] - rows[0][0]) // 4 if len(rows) > 1 else 1   # thinned grid: each row stands for st values of e
    logS = 0.0; Estar = None; sumP = 0.0
    for e, f in rows:
        f = max(f, 1e-6)
        logS += st * math.log(f); sumP += st * (1 - f)
        if Estar is None and math.log(pih) + logS + math.log(K) <= 0:
            Estar = e
    print(f"log10x={lx} ln x={lnx:.1f} pi_h(x)={pih:.3e} K={K}: predicted max e1 = {Estar}"
          f"  (E/ln x = {Estar/lnx if Estar else float('nan'):.2f}, ln E/ln ln x = "
          f"{math.log(Estar)/math.log(lnx) if Estar else float('nan'):.3f});  -ln S(EMAX={rows[-1][0]}) = {-logS:.1f}"
          f" vs ln pi_h = {math.log(pih):.1f}")

if __name__ == '__main__':
    main()
