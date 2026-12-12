# Checks the [paper] statements of notes/xi5-ad.md on type-ad solutions found by xi_adlev / xi_fastad:
#  §1.2 Lemma 1.1 (identities 1-5), §1.4 Lemma 1.3 (k bounds, when p >= 8 tau + 8), §4 (character identities,
#  for p = 1 mod 4 and tau a non-residue mod p).
# usage: python3 xi_ad_check.py hits1.txt [hits2.txt ...]
import re, sys
from math import gcd
def jac(a, n):
    a %= n; r = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5): r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3: r = -r
        a %= n
    return r if n == 1 else 0
n_id = n_k = n_ch = n_jac = 0; bad = 0; seen = set()
for fn in sys.argv[1:]:
    for l in open(fn):
        if not l.startswith('HIT'): continue
        d = {k: int(v) for k, v in re.findall(r'(\w+)=(\d+)', l)}
        p, j, tau, x, y, D, a1, d1 = (d[k] for k in ('p', 'j', 'tau', 'x', 'y', 'D', 'a1', 'd1'))
        key = (p, j, tau, min(x, y), max(x, y), d1)
        if key in seen: continue
        seen.add(key)
        P = p ** j; rho = p ** (j - 1); Q = P * rho; m = 4 * a1 * d1
        assert 4 * d1 * x * y == Q + D and (x + y) == a1 * D
        for X, Y in ((x, y), (y, x)):
            if (m * X - 1 + tau) % P: continue
            t = (m * X - 1 + tau) // P; u = (tau * (m * Y - 1) + 1) // P; s = (X + tau * Y) // P
            assert (tau * (m * Y - 1) + 1) % P == 0 and (X + tau * Y) % P == 0
            k = 4 * d1 * s * s; c = 4 * d1 * s * X - tau * rho; ct = 4 * d1 * s * Y - rho
            B = k * p - 2 * tau; W = k * p + (tau - 1) ** 2
            ok = (c + tau * ct == B * rho and c * ct == tau * rho * rho + k * D and t * D == c + rho
                  and u * D == ct + tau * rho and t + u == 4 * a1 * d1 * s and c * P == 4 * d1 * X * X + tau * D
                  and ct * P == 4 * d1 * tau * Y * Y + D and D * (t + tau * u) == rho * W
                  and D * t * u == k + rho * (tau * t + u) and D * (tau * t * t - B * t * u + tau * u * u) == -k * W
                  and c >= 1 and ct >= 1)
            n_id += 1
            if not ok: bad += 1; print('IDENTITY FAILS', l.strip())
            if p >= 8 * tau + 8:
                n_k += 1
                reg = 'S' if 2 * c <= B * rho else 'L'
                bound = 4 * tau * tau * rho + 2 * tau + 1 if reg == 'S' else 4 * tau * rho + 2 * tau + 1
                if not k * p < bound: bad += 1; print('K BOUND FAILS', l.strip())
            if p % 4 == 1 and jac(tau, p) == -1 and j >= 2:
                n_ch += 1
                if D % p and jac(d1 * D, p) != -1: bad += 1; print('GENUS FAILS', l.strip())
                if k % tau and tau > 1 and (P * u - 1) % tau: bad += 1; print('u = P^-1 (mod tau) FAILS', l.strip())
                if t % 2 and u % 2 and gcd(t, u) == 1 and gcd(t * u, 2 * d1 * s * p * tau) == 1:
                    n_jac += 1
                    if jac(tau, u) != (-1) ** j: bad += 1; print('(tau/u) FAILS', l.strip())
print(f"solutions {len(seen)}; identities checked {n_id}; k bounds checked {n_k}; characters checked {n_ch} "
      f"(Jacobi part {n_jac}); failures {bad}")
