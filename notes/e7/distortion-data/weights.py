"""Exact per-prime weights (Fractions).  For prime p and exponent cap g (inf = limit):
 plain (Invent Lemma 3.6-3.7):  a1 = sum_{t<=g} p^-t,  a3 = sum_{t<=g} (2t+1) p^-t
 after removing the prime-power classes (worst case):  s1 = (p^g-1)/((p-2)p^g+1) (= BFF x_p),  s3 = sum (2t+1) w(t)
 head lower bounds (any measure):  l1 = sum 1/N(p,t),  l3 = sum (2t+1)/N(p,t),  N(p,t) = p^t-(p^t-1)/(p-1)
 sat = largest share of Y_p that the classes m*p^t (one m, t = 1..g) can cover = (p^g-1)/((p-1)|Y_p|)."""
from fractions import Fraction as F
def row(p, g):
    if g == 'inf':
        a1 = F(1, p-1); a3 = F(3*p-1, (p-1)**2); s1 = F(1, p-2); s3 = F(3*p-1, (p-1)*(p-2)); sat = F(1, p-2)
        l1 = l3 = None
    else:
        Y = p**g - (p**g-1)//(p-1)
        w = {t: F(p**(g-t), Y) for t in range(1, g+1)}
        a1 = sum(F(1, p**t) for t in range(1, g+1)); a3 = sum(F(2*t+1, p**t) for t in range(1, g+1))
        s1 = sum(w.values()); s3 = sum((2*t+1)*w[t] for t in w)
        N = lambda t: p**t - (p**t-1)//(p-1)
        l1 = sum(F(1, N(t)) for t in range(1, g+1)); l3 = sum(F(2*t+1, N(t)) for t in range(1, g+1))
        sat = s1
    return a1, a3, s1, s3, l1, l3
if __name__ == "__main__":
    print("p g | a1 a3 (plain) | s1 s3 (after removal) | l1 l3 (head lower bounds)")
    for p in (3,5,7,11,13):
        for g in (1,2,3,4,'inf'):
            r = row(p,g)
            print(p, g, '|', *[('-' if x is None else f"{x} ({float(x):.4f})") for x in r])
