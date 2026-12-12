"""Independent brute-force check of least_witness.c on a sample (no QR pruning, no tables).
For each sampled prime p: least ab over Type II (4ab | p+e, e | a+b) and Type I (4ab | pe+1,
e | a+b), scanning all a <= b; least e by scanning all factor pairs of (p+e)/4 and (pe+1)/4
found by plain trial division.  Usage: python3 check_least_witness.py w9.tsv step"""
import sys, csv
def divisors(m):
    small, large = [], []; d = 1
    while d * d <= m:
        if m % d == 0:
            small.append(d)
            if d * d != m: large.append(m // d)
        d += 1
    return small + large[::-1]
def least_ab(p):
    PII = PI = None; P = 0
    while PII is None or PI is None:
        P += 1; M = 4 * P
        for a in range(1, P + 1):
            if a * a > P: break
            if P % a: continue
            b = P // a; s = a + b
            e = (-p) % M
            if PII is None and e and s % e == 0: PII = P
            if PI is None:
                for e1 in range(3, s + 1, 4):
                    if s % e1 == 0 and (p * e1 + 1) % M == 0: PI = P; break
    return PII, PI
def least_e(p, typ):
    e = 3
    while True:
        m = (p + e) // 4 if typ == 2 else (p * e + 1) // 4
        D = divisors(m)
        for a in D:
            for b in D:
                if b >= a and m % (a * b) == 0 and (a + b) % e == 0: return e
        e += 4
rows = list(csv.reader(open(sys.argv[1]), delimiter="\t"))[1:]
step = int(sys.argv[2]); bad = 0; n = 0
for r in rows[::step]:
    p = int(r[0]); n += 1
    got = (int(r[4]), int(r[5]), int(r[6]), int(r[7]))
    PII, PI = least_ab(p)
    exp = (least_e(p, 2), least_e(p, 1), PII, PI)
    if exp != got: bad += 1; print("MISMATCH", p, got, exp)
print(f"checked {n} primes, mismatches {bad}")
