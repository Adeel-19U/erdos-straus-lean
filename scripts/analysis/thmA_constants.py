#!/usr/bin/env python3
"""Explicit constants in Brief 83's Theorem A (Brief 89).  See notes/thmA-constants.md.

Main term (linear sieve lower bound, kappa = 1, level D = x^theta, sifting limit z = x^alpha):
    f(s), s = theta/alpha,  f(s) = 2 e^g log(s-1)/s  (2 <= s <= 4).
Switching (one kind), normalised by M = X V(z):
    U(alpha) = C * alpha * I(alpha),
    I(alpha) = iint_{R(alpha)} mu^{-1/2} t1^{-1} t2^{-5/2} dmu dt1,
    R(alpha) = {mu >= 0, t1 >= alpha, t2 = 1 - mu - t1 >= t1},
    C = e^g * Lam / (4 sqrt(pi)), Lam = loss factor of the dimension-5/2 upper sieve at w = Y^{1/2};
    Selberg: Lam = Gamma(7/2) 2^{5/2} = 18.80, C = 4.7228 (derivation in the note, section 3).
Theorem A closes at (alpha, theta) iff  f(theta/alpha) - 2 U(alpha) > 0, with 1/4 < alpha < theta/2.
theta0 = inf of such theta.

Usage: python3 -I thmA_constants.py      (pure numerics, < 10 s; needs scipy)
"""
import math
from scipy import integrate, optimize

G = 0.5772156649015329          # Euler's gamma
EG = math.exp(G)


def f_lin(s):
    """Lower linear-sieve function f(s) for 2 <= s <= 4 (Jurkat-Richert / Iwaniec)."""
    if s <= 2:
        return 0.0
    if s <= 4:
        return 2 * EG * math.log(s - 1) / s
    raise ValueError("s > 4 not needed here")


def I(alpha):
    """iint mu^{-1/2} t1^{-1} t2^{-5/2} over R(alpha); substitute mu = v^2 (mu^{-1/2} dmu = 2 dv)."""
    vmax = math.sqrt(max(0.0, 1 - 2 * alpha))

    def inner(v):
        mu = v * v
        hi = (1 - mu) / 2
        if hi <= alpha:
            return 0.0
        g = lambda t1: 1.0 / (t1 * (1 - mu - t1) ** 2.5)
        return 2 * integrate.quad(g, alpha, hi, epsabs=1e-13, epsrel=1e-11)[0]

    return integrate.quad(inner, 0, vmax, epsabs=1e-13, epsrel=1e-11, limit=200)[0]


def C_of(loss):
    """Switching constant for an upper sieve that loses `loss` against Selberg's normalisation 1."""
    # e^{g/2}/(4 sqrt pi)  [model density of the N2-shape relative to V_{N2}(z)]
    # * e^{g/2} * loss     [upper sieve per (m, q1) relative to the reference count; Selberg loss = Gamma(7/2) 2^{5/2}]
    return EG * loss / (4 * math.sqrt(math.pi))


LOSS_SELBERG = math.gamma(3.5) * 2 ** 2.5


def margin(alpha, theta, C):
    return f_lin(theta / alpha) - 2 * C * alpha * I(alpha)


def best_alpha(theta, C):
    lo, hi = 0.25 + 1e-9, theta / 2 - 1e-12
    r = optimize.minimize_scalar(lambda a: -margin(a, theta, C), bounds=(lo, hi), method="bounded",
                                 options={"xatol": 1e-12})
    return r.x, -r.fun


def theta0(C):
    """Least theta with max_alpha margin > 0 (bisection; margin is increasing in theta)."""
    lo, hi = 0.5, 1.0
    if best_alpha(hi, C)[1] <= 0:
        return None
    for _ in range(60):
        mid = (lo + hi) / 2
        if best_alpha(mid, C)[1] > 0:
            hi = mid
        else:
            lo = mid
    return hi


def main():
    C = C_of(LOSS_SELBERG)
    print(f"Gamma(7/2) 2^(5/2) = {LOSS_SELBERG:.6f};  C (Selberg) = {C:.6f}")
    print("I(alpha) check, small eta: I(1/2-eta) / ((2/3)(2eta)^{3/2} * 2^{5/2}/(1/2)):")
    for eta in (1e-2, 1e-3, 1e-4):
        a = 0.5 - eta
        print(f"  eta={eta:g}: {I(a) / ((2/3) * (2*eta) ** 1.5 * 2 ** 2.5 / a):.5f}")
    print("\nalpha  U(alpha) [Selberg]   f(1/alpha)   margin at theta=1")
    for a in (0.26, 0.3, 0.35, 0.4, 0.45, 0.48, 0.49, 0.495, 0.4975, 0.499):
        U = C * a * I(a)
        print(f"  {a:.4f}  {U:12.6g}  {f_lin(1/a):10.6f}  {margin(a, 1.0, C):+.6f}")
    print("\nloss factor           C        theta0        delta0=1-theta0   best alpha at theta0   (1/2-alpha)")
    for name, loss in (("Selberg 18.80", LOSS_SELBERG), ("10", 10.0), ("4", 4.0), ("2", 2.0), ("1 (ideal)", 1.0)):
        c = C_of(loss)
        t0 = theta0(c)
        a, _ = best_alpha(t0, c)
        print(f"  {name:16s} {c:8.4f}  {t0:.7f}   {1 - t0:.3e}        {a:.6f}             {0.5 - a:.3e}")
    # Asymptotic formula: margin ~ e^g(4 eta - 2 delta) - 2 C (4 sqrt 2 / 3) 2^{5/2} ... check vs exact
    c = C
    k = 2 * c * 0.5 * (2 / 3) * 2 ** 1.5 * 2 ** 2.5 / 0.5   # 2U ~ k eta^{3/2}
    eta_star = (2 * 4 * EG / (3 * k)) ** 2
    d0 = (4 * EG * eta_star - k * eta_star ** 1.5) / (2 * EG)
    print(f"\nsmall-eta approximation (Selberg): 2U ~ {k:.3f} eta^(3/2), eta* = {eta_star:.3e}, delta0 ~ {d0:.3e}")


if __name__ == "__main__":
    main()


def loss_needed(theta):
    """Largest loss factor (in place of Gamma(7/2) 2^{5/2}) for which Theorem A closes at level theta."""
    lo, hi = 1e-3, 100.0
    if best_alpha(theta, C_of(lo))[1] <= 0:
        return 0.0
    for _ in range(60):
        mid = (lo + hi) / 2
        if best_alpha(theta, C_of(mid))[1] > 0:
            lo = mid
        else:
            hi = mid
    return lo


if __name__ == "__main__":
    print("\nlevel theta (source)                         loss factor needed (Selberg has 18.80)")
    for name, th in (("1/2 + 1/40 (Stadlmann, smooth moduli)", 0.5 + 1 / 40), ("4/7 (BFI, fixed a)", 4 / 7),
                     ("3/5 (Maynard, fixed a)", 0.6), ("66/107 (Lichtman, fixed a)", 66 / 107),
                     ("5/8 (Pascadi, fixed a)", 5 / 8), ("0.9", 0.9), ("0.99", 0.99)):
        print(f"  {name:42s} {loss_needed(th):.4f}")
