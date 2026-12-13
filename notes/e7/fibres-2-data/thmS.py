"""Brief 143 item 4: Theorem S (sub-product; paper, fibres-2.md §4), exact evaluation (Fractions + Bernstein).
n = A*B, G = primes of A.  phi must satisfy: phi(m) | A  <=>  m | A  (moduli dividing A are left alone).
U = a proven LOWER bound on minU(A) (CP-SAT bound or Theorem B guarantee).  Super-coordinates: {G} + primes of B.
  y_j = p_j^s_j - alpha({j})  (j in B);  T = uncovered set of the A-subsystem, |T| >= U.
  class with phi(m) = d_G d_B, d_B > 1:  P <= min(1, (A/d_G)/U) * prod_{j in supp d_B} p_j^(s_j - v_j)/y_j   (d_G>1)
                                          P <= prod p_j^(s_j-v_j)/y_j                                        (d_G=1)
  u_K = sum over classes whose index set maps to K; Z over disjoint families of K with |K| >= 2 (K = {G, j} counts).
If Z(lam u) > 0 on [0,1]: no covering with lcm | n."""
import sys, itertools
from fractions import Fraction as Fr
sys.path.insert(0, '../fibres-data')
from thm import fac_of, read_opt, zpoly, ev, bernstein_pos
def thmS(n, ch, G, U):
    fac = fac_of(n); r = len(fac); A = 1
    for i in G: A *= fac[i][0] ** fac[i][1]
    Bi = [i for i in range(r) if i not in G]; Gm = sum(1 << i for i in G)
    cls = []
    for e in itertools.product(*[range(s + 1) for _, s in fac]):
        if not any(e): continue
        se = sum(1 << i for i, x in enumerate(e) if x)
        if se & ~Gm == 0: continue                       # modulus divides A: part of the A-subsystem
        T = ch.get(e, se)
        if T & ~Gm == 0: T = se                          # would map into A: keep identity (phi(m)|A <=> m|A)
        cls.append((e, T))
    al1 = {j: 0 for j in Bi}
    for e, T in cls:
        if T & Gm == 0 and bin(T).count('1') == 1:
            j = T.bit_length() - 1; al1[j] += fac[j][0] ** (fac[j][1] - e[j])
    y = {j: fac[j][0] ** fac[j][1] - al1[j] for j in Bi}
    if min(y.values()) <= 0: return None
    # super-coordinate bits: 0 = G, 1.. = Bi
    u = {}
    for e, T in cls:
        TB = T & ~Gm
        K = (1 if T & Gm else 0) | sum(1 << (1 + Bi.index(j)) for j in Bi if TB >> j & 1)
        if bin(K).count('1') < 2: continue
        q = Fr(1)
        for j in Bi:
            if TB >> j & 1: q *= Fr(fac[j][0] ** (fac[j][1] - e[j]), y[j])
        if T & Gm:
            dG = 1
            for i in G:
                if T >> i & 1: dG *= fac[i][0] ** e[i]
            q *= min(Fr(1), Fr(A // dG, U))
        u[K] = u.get(K, 0) + q
    P = zpoly(u, 1 + len(Bi))
    return P, bernstein_pos(P), y
if __name__ == '__main__':
    n = int(sys.argv[1]); ch = read_opt(sys.argv[2]); G = list(map(int, sys.argv[3].split(','))); U = int(sys.argv[4])
    P, ok, y = thmS(n, ch, G, U)
    print('Theorem S  G', G, 'U', U, 'y_B', y, 'Z(1) =', float(ev(P, Fr(1))), 'certified' if ok else 'NOT certified')
