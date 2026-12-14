"""T_n for n = q^2 (q prime, gcd(q,210)=1): |T_n| is odd as well, but the good set G is empty (square wall).
So no argument that only uses the parity of T_n and the position of the swap-fixed point can prove G != {} for primes."""
from sympy import primerange, divisors
def T(n):
    pts = []
    x = 1
    while (x - 1) * (x - 1) <= n + 1:
        for y in divisors(n + x):
            if y >= x and (n + y) % x == 0 and (n + x + y) % (x * y) == 0:
                z = (n + x + y) // (x * y)
                pts.append((x, y, z))
                if x != y: pts.append((y, x, z))
        x += 1
    return pts
def good(x, y, z):
    a, b, c = x % 4, y % 4, z % 4
    return c == 0 or (a == 0 and b == 3) or (b == 0 and a == 3) or (b == 3 and c == 3) or (a == 3 and c == 3)
rows = []
for q in primerange(11, 400):
    n = q * q
    pts = T(n)
    fixed = [pt for pt in pts if pt[0] == pt[1]]
    G = [pt for pt in pts if good(*pt)]
    rows.append((q, len(pts), len(fixed), len(G)))
print("q, |T_{q^2}|, swap-fixed points, |G|  (first 12):", rows[:12])
print("squares tested:", len(rows), "; all |T| odd:", all(r[1] % 2 == 1 for r in rows), "; all with exactly one fixed point:",
      all(r[2] == 1 for r in rows), "; all G empty:", all(r[3] == 0 for r in rows))
