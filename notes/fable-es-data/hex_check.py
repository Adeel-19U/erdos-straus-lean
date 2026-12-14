#!/usr/bin/env python3
"""hex_check.py -- exhaustive check of the hexagon (type A_3 frieze) statements of notes/fable-es.md, sections 1.5 and 2.1.

For n in a list, ALL decompositions 1/n = 1/X1 + 1/X2 + 1/X3 (X1 <= X2 <= X3) are found by brute force, and independently
all integral friezes with coefficients on the hexagon are enumerated for the two boundary patterns

    Type II : sides (s12, s23, s34, s45, s56, s61) = (1, 1, n, n, 1, 1),  a + b = c e,  a b D = n + e
    Type I  : sides                                 (1, n, 1, 1, n, 1),  a + b = c e,  a b D = e n + 1

with diagonals  d13 = b, d14 = e, d15 = a, d24 = aD, d26 = cD, d46 = bD  and
    Type II: d35 = c n, d25 = (a + n c)/b, d36 = (b + n c)/a;     Type I: d35 = c, d25 = (1 + a^2 D)/e, d36 = (1 + b^2 D)/e.

Checked for every frieze:
 (H1) all nine diagonals are positive integers and all 15 Ptolemy relations hold;
 (H2) the vectors v1 = (1,0), v2 = (0,1), v_k = (-d2k, d1k) realise the frieze: det(v_i, v_j) = d_ij for all i < j;
 (H3) the frieze gives the decomposition 1/n = 1/(abD) + 1/(acDn) + 1/(bcDn)  (II)  or  1/(abDn) + 1/(acD) + 1/(bcD)  (I);
 (H4) [d24 = d26 = d46 = 0 mod 4]  <=>  [v2, v4, v6 give one point of P^1(Z/4)]  ==>  [all three denominators = 0 mod 4];
       for a primitive frieze (gcd(a, b, c) = 1, n odd) all three statements are equivalent to  D = 0 mod 4.
Checked for every prime n:
 (H5) every decomposition of 1/n is of exactly one kind: Type II (two denominators divisible by n), Type I (one) or
       n*(2,3,6), n*(2,4,4), n*(3,3,3); each decomposition of Type T comes from exactly one primitive frieze of Type T
       ("foreign" = primitive friezes whose decomposition is of another kind; they have n | e (II) or n | c (I));
 (H6) the solutions of 4/n = 1/x + 1/y + 1/z (= decompositions of 1/n with all denominators divisible by 4) are exactly
       the decompositions of the primitive friezes with D = 0 mod 4, each coming from one frieze of its own type.

Usage: python3 hex_check.py [PMAX=230] [extra n ...]
"""
import sys
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt


def divisors(m):
    ds = [d for d in range(1, isqrt(m) + 1) if m % d == 0]
    return sorted(set(ds + [m // d for d in ds]))


def decomps(n):
    res = []
    for X1 in range(n + 1, 3 * n + 1):
        num, den = X1 - n, n * X1
        g = gcd(num, den); num //= g; den //= g
        for X2 in range(max(X1, den // num + 1), 2 * den // num + 1):
            t = num * X2 - den
            if t > 0 and (den * X2) % t == 0:
                X3 = den * X2 // t
                if X3 >= X2:
                    res.append((X1, X2, X3))
    return res


def frieze(n, typ, a, b, c, e, D):
    """returns (sides, diag) as dicts on pairs (i, j), i < j, or None if some diagonal is not an integer"""
    s = {(1, 2): 1, (2, 3): 1, (3, 4): n, (4, 5): n, (5, 6): 1, (1, 6): 1} if typ == 'II' else \
        {(1, 2): 1, (2, 3): n, (3, 4): 1, (4, 5): 1, (5, 6): n, (1, 6): 1}
    d = dict(s)
    d[(1, 3)] = b; d[(1, 4)] = e; d[(1, 5)] = a
    d[(2, 4)] = a * D; d[(2, 6)] = c * D; d[(4, 6)] = b * D
    if typ == 'II':
        d[(3, 5)] = c * n
        q25, r25 = divmod(a + n * c, b); q36, r36 = divmod(b + n * c, a)
    else:
        d[(3, 5)] = c
        q25, r25 = divmod(1 + a * a * D, e); q36, r36 = divmod(1 + b * b * D, e)
    if r25 or r36:
        return None
    d[(2, 5)] = q25; d[(3, 6)] = q36
    return d


def ptolemy_ok(d):
    for (i, j, k, l) in combinations(range(1, 7), 4):
        if d[(i, k)] * d[(j, l)] != d[(i, j)] * d[(k, l)] + d[(j, k)] * d[(i, l)]:
            return False
    return True


def vectors_ok(d):
    v = {1: (1, 0), 2: (0, 1)}
    for k in range(3, 7):
        v[k] = (-d[(2, k)], d[(1, k)])
    for i in range(1, 7):
        for j in range(i + 1, 7):
            if v[i][0] * v[j][1] - v[i][1] * v[j][0] != d[(i, j)]:
                return False, v
    return True, v


def same_point_mod4(u, w):
    return (u[0] * w[1] - u[1] * w[0]) % 4 == 0


def friezes_II(n):
    out = []
    a = 1
    while (a - 1) * (a - 1) <= n + 1:
        b = a
        while (a - 1) * (b - 1) <= n + 1 and b <= 2 * n + 2:
            for e in divisors(a + b):
                if (n + e) % (a * b) == 0:
                    out.append((a, b, (a + b) // e, e, (n + e) // (a * b)))
            b += 1
        a += 1
    return out


def friezes_I(n):
    out = []
    for a in range(1, 3 * n + 1):
        for D in range(1, 3 * n // a + 1):
            for e in divisors(a * a * D + 1):
                m = (a * a * D + 1) // e
                if (n + m) % (a * D) == 0:
                    c = (n + m) // (a * D)
                    b = c * e - a
                    if b >= a:
                        out.append((a, b, c, e, D))
    return out


def run(n, verbose=False):
    is_prime = n > 1 and all(n % q for q in range(2, isqrt(n) + 1))
    D3 = set(decomps(n))
    viol = []
    res = {}
    for typ, fr in (('II', friezes_II(n)), ('I', friezes_I(n))):
        dec_all, dec_prim, n4, nprim, nfr = set(), {}, set(), 0, 0
        for (a, b, c, e, D) in fr:
            if typ == 'II' and not (a + b == c * e and a * b * D == n + e): viol.append(('eq', typ, a, b, c, e, D)); continue
            if typ == 'I' and not (a + b == c * e and a * b * D == e * n + 1): viol.append(('eq', typ, a, b, c, e, D)); continue
            d = frieze(n, typ, a, b, c, e, D)
            if d is None: viol.append(('H1int', typ, a, b, c, e, D)); continue
            nfr += 1
            if not ptolemy_ok(d): viol.append(('H1', typ, a, b, c, e, D))
            ok, v = vectors_ok(d)
            if not ok: viol.append(('H2', typ, a, b, c, e, D))
            Xs = (a * b * D, a * c * D * n, b * c * D * n) if typ == 'II' else (a * b * D * n, a * c * D, b * c * D)
            if sum(Fraction(1, X) for X in Xs) != Fraction(1, n) or tuple(sorted(Xs)) not in D3: viol.append(('H3', typ, a, b, c, e, D))
            central = d[(2, 4)] % 4 == 0 and d[(2, 6)] % 4 == 0 and d[(4, 6)] % 4 == 0
            all4 = all(X % 4 == 0 for X in Xs)
            p1 = same_point_mod4(v[2], v[4]) and same_point_mod4(v[2], v[6]) and same_point_mod4(v[4], v[6])
            if central != p1 or (central and not all4): viol.append(('H4', typ, a, b, c, e, D))
            prim = gcd(gcd(a, b), c) == 1
            if prim and n % 2 == 1 and not (central == all4 == (D % 4 == 0)): viol.append(('H4prim', typ, a, b, c, e, D))
            key = tuple(sorted(Xs))
            dec_all.add(key)
            if prim:
                nprim += 1
                dec_prim.setdefault(key, []).append((a, b, c, e, D))
                if D % 4 == 0: n4.add(key)
        res[typ] = dict(friezes=nfr, primitive=nprim, decs=dec_all, prim=dec_prim, four=n4)
    out = dict(n=n, prime=is_prime, total=len(D3), fII=res['II']['friezes'], pII=res['II']['primitive'], fI=res['I']['friezes'],
               pI=res['I']['primitive'], es_II=len(res['II']['four']), es_I=len(res['I']['four']), viol=viol)
    if is_prime:
        tII = {t for t in D3 if sum(X % n == 0 for X in t) == 2}
        tI = {t for t in D3 if sum(X % n == 0 for X in t) == 1}
        tIII = {t for t in D3 if sum(X % n == 0 for X in t) == 3}
        if tIII != {(2 * n, 3 * n, 6 * n), (2 * n, 4 * n, 4 * n), (3 * n, 3 * n, 3 * n)}: viol.append(('H5-III', sorted(tIII)))
        if len(tII) + len(tI) + len(tIII) != len(D3): viol.append(('H5-part',))
        # H5a: each decomposition of type T comes from exactly one primitive frieze of type T
        for typ, tT in (('II', tII), ('I', tI)):
            pr = res[typ]['prim']
            if not tT <= set(pr): viol.append(('H5-missing', typ, len(tT - set(pr))))
            if any(len(pr[k]) != 1 for k in tT if k in pr): viol.append(('H5-bij', typ))
            if not res[typ]['decs'] <= D3: viol.append(('H5-sound', typ))
        foreign = sum(len(fl) for k, fl in res['II']['prim'].items() if k not in tII) + sum(len(fl) for k, fl in res['I']['prim'].items() if k not in tI)
        # H6: solutions of 4/n = decompositions of 1/n with all denominators divisible by 4 = primitive friezes with 4 | D
        four = {t for t in D3 if all(X % 4 == 0 for X in t)}
        if four != (res['II']['four'] | res['I']['four']): viol.append(('H6', len(four), len(res['II']['four']), len(res['I']['four'])))
        if res['II']['four'] & res['I']['four']: viol.append(('H6-overlap',))
        if not (res['II']['four'] <= tII and res['I']['four'] <= tI): viol.append(('H6-type',))
        out.update(foreign=foreign)
        out.update(typeII=len(tII), typeI=len(tI), es=len(four))
    return out


if __name__ == '__main__':
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 230
    extra = [int(t) for t in sys.argv[2:]]
    ns = [p for p in range(5, PMAX, 4) if all(p % q for q in range(2, isqrt(p) + 1))] + extra
    tot = dict(fr=0, viol=0)
    print("n\tprime\t#dec(1/n)\ttypeII\ttypeI\tfriezes II (prim)\tfriezes I (prim)\tforeign\tES solutions II + I\tviolations")
    for n in ns:
        r = run(n)
        tot['fr'] += r['fII'] + r['fI']; tot['viol'] += len(r['viol'])
        print(f"{n}\t{int(r['prime'])}\t{r['total']}\t{r.get('typeII', '-')}\t{r.get('typeI', '-')}\t{r['fII']} ({r['pII']})\t"
              f"{r['fI']} ({r['pI']})\t{r.get('foreign', '-')}\t{r['es_II']} + {r['es_I']}\t{len(r['viol'])} {r['viol'][:3] if r['viol'] else ''}")
        sys.stdout.flush()
    print(f"TOTAL friezes checked: {tot['fr']}; violations: {tot['viol']}")
