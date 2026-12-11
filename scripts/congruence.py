# Cover residue classes r mod M with the two congruence tests (moduli dividing M):
#   Type II: e | a+b and n ≡ -e (mod 4ab)
#   Type I : n(a+b) ≡ -c (mod 4abc)
import json, sys
EXC = {1, 121, 169, 289, 361, 529}

def divs(M): return [d for d in range(1, M + 1) if M % d == 0]

def tests(M):
    out = []                                  # (kind, a, b, c_or_e, modulus)
    D = set(divs(M))
    for a in range(1, M):
        for b in range(a, M):
            if 4 * a * b > M: break
            if (4 * a * b) in D:
                for e in range(1, a + b + 1):
                    if (a + b) % e == 0: out.append(("II", a, b, e, 4 * a * b))
            for c in range(1, M):
                m = 4 * a * b * c
                if m > M: break
                if m in D: out.append(("I", a, b, c, m))
    return out

def witness(r, T):
    for kind, a, b, x, m in T:
        if kind == "II" and (r + x) % m == 0: return (kind, a, b, x)
        if kind == "I" and (r * (a + b) + x) % m == 0: return (kind, a, b, x)
    return None

if __name__ == "__main__":
    T = tests(840)
    miss = [r for r in range(840) if r % 4 == 1 and r not in EXC and not witness(r, T)]
    print("mod 840 (r ≡ 1 mod 4) uncovered:", miss)
    for q in [11, 13, 17, 19, 23, 29, 31, 37, 41, 43]:
        M = 840 * q; T = tests(M); QR = {a * a % q for a in range(1, q)}
        tg = [r for r in range(M) if r % 840 in EXC and r % q not in QR and r % q]
        cov = {r for r in tg if witness(r, T)}
        old = {f["r"] for f in json.load(open(f"/home/claude/es/f{q}.json"))}
        print(q, "targets", len(tg), "covered", len(cov), "old", len(old), "old-not-covered", len(old - cov))
