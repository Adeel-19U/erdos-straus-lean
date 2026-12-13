#!/usr/bin/env python3
"""Brief 47: Lean (Brief 39 table, tau <= 13) against the computed data on research-notes.

For every prime 5 <= l <= 61, tau = 1..13 with l not dividing tau, and both points xi_l(tau),
xi_l(tau^-1) (l-adic), collect:
  lean   : 'hard' if l is outside Brief 39's exceptional list (Lean: *_not_in_witness and
           tau_not_in_abL, i.e. no witness class and no type-ab family class), else 'exc' (no claim)
  hp     : notes/hard-primes.md (Brief 22), l >= 11: QR / G / W / P of the residue mod l
  wit    : independent direct search (consistency_wsearch.py), least ab of a witness class containing the point
  ls     : notes/limit-set.md (Brief 13), l <= 43: level at which the point is first covered by any
           family class, and by a type-ab class, or 'surv' to the deepest level computed.
Search guide only.
"""
import json, pickle, sys, os

Z = {1: [2], 2: [3, 5], 3: [2, 5, 7, 10], 4: [], 5: [2, 3, 6, 7, 8, 12], 6: [7, 13, 14, 26],
     7: [2, 5, 10, 11, 15, 18, 22, 23, 30, 44], 8: [3, 5, 11, 19], 9: [2, 10, 14, 30],
     10: [7, 11, 17, 21, 23, 33, 63],
     11: [2, 3, 6, 12, 13, 14, 15, 17, 23, 26, 34, 47, 58, 69, 102], 12: [5, 7, 17, 19],
     13: [2, 5, 7, 8, 10, 14, 15, 18, 20, 28, 30, 40, 56]}
EXC = {1: [2], 2: [2, 3, 5], 3: [2, 3, 5, 7], 4: [2], 5: [2, 3, 5, 7], 6: [2, 3, 7, 13],
       7: [2, 5, 7, 11, 23], 8: [2, 3, 5, 11, 19], 9: [2, 3], 10: [2, 5, 7, 11, 17, 23],
       11: [2, 3, 11, 13, 17, 23, 47], 12: [2, 3, 5, 7, 17, 19], 13: [2, 5, 7, 13]}
PRIMES = [p for p in range(5, 62) if all(p % d for d in range(2, p))]
LSP = [11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

def is_pp_of(z, l):
    while z % l == 0:
        z //= l
    return z == 1

def main(root, wfile, work):
    # consistency of the Lean table itself: exc = {2} u primes | tau u primes with a power in Z
    for t in Z:
        exp = {2} | {p for p in range(2, 200) if all(p % d for d in range(2, p)) and
                     (t % p == 0 or any(is_pp_of(z, p) for z in Z[t]))}
        assert exp == set(EXC[t]), (t, exp, EXC[t])
    hp = json.load(open(os.path.join(root, 'notes/hard-primes-data/classes.json')))
    tm = {}
    for line in open(os.path.join(root, 'notes/hard-primes-data/tau-moduli.txt')):
        if line.startswith('tau='):
            f = line.split('\t')
            tm[int(f[0][4:])] = eval(f[2].split('=')[1])
    best = pickle.load(open(wfile, 'rb'))
    wit = {}
    for (l, P, r, ty), v in best.items():
        wit.setdefault(l, []).append((P, r, ty, v))
    ls = {}
    for p in LSP:
        J = 4 if os.path.exists(f'{work}/all4_{p}.bin') and os.path.exists(f'{work}/ab4_{p}.bin') else 3
        sfx = '4' if J == 4 else ''
        ls[p] = (J, open(f'{work}/all{sfx}_{p}.bin', 'rb').read(), open(f'{work}/ab{sfx}_{p}.bin', 'rb').read())
    rows = []
    for l in PRIMES:
        for t in range(1, 14):
            if t % l == 0:
                continue
            for inv in (False, True):
                if inv and t == 1:
                    continue
                s = pow(t, -1, l) if inv else t % l
                qr = pow(s, (l - 1) // 2, l) == 1
                lean = 'exc' if l in EXC[t] else 'hard'
                # hard-primes
                h = None
                if str(l) in hp:
                    d = hp[str(l)]
                    if qr:
                        h = 'QR'
                    elif str(s) in d['G']:
                        h = 'G'
                    elif s in d['W']:
                        h = 'W'
                    elif str(s) in d['P'] or s in d['P']:
                        h = 'P'
                    else:
                        h = '??'
                # witness search
                w = None
                for (P, r, ty, v) in wit.get(l, []):
                    tt = pow(t, -1, P) if inv else t % P
                    if tt % P == r and (w is None or v[0] < w[1][0]):
                        w = (ty, v, P)
                # limit set
                L = None
                if l in ls:
                    J, allb, abb = ls[l]
                    u = pow(t, -1, l ** J) if inv else t % l ** J
                    ca = allb[2 * u] | (allb[2 * u + 1] << 8)
                    cb = abb[2 * u] | (abb[2 * u + 1] << 8)
                    fa = min([j for j in range(J + 1) if ca >> j & 1], default=None)
                    fb = min([j for j in range(J + 1) if cb >> j & 1], default=None)
                    L = (J, fa, fb)
                rows.append(dict(l=l, t=t, inv=inv, s=s, qr=qr, lean=lean, hp=h,
                                 wit=None if w is None else (w[0], w[1], w[2]), ls=L))
    return rows, tm

if __name__ == '__main__':
    rows, tm = main(sys.argv[1], sys.argv[2], sys.argv[3])
    pickle.dump(rows, open(sys.argv[4], 'wb'))
    # also: data's Z(tau) against Lean's for tau <= 13 (data omits squares)
    for t in range(1, 14):
        if t in tm:
            print('Z', t, 'same' if tm[t] == Z[t] else ('DIFF', tm[t], Z[t]))
        else:
            print('Z', t, 'not in tau-moduli.txt')
    print(len(rows), 'rows')
