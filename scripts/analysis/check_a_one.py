"""check_a_one.py -- Brief 60: independent brute-force check of a_one.c.  [computed]

For a sample of primes, recompute from the definition of C(T, e, a) in
optimality/Optimality/CondFamilies.lean (a*d | N, e | a + d), with trial-division divisors
and no shortcuts:
  e0 = least e with some a > 0;  e1 = least e with a = 1;
and compare with the output of `a_one lo hi all` (columns p e0 e1II e1I).
e runs over all e >= 1 here (not only e = 3 mod 4), as a check of hypHe_mod4 too.
Usage: python3 check_a_one.py a_one_all.tsv [step]
"""
import sys


def divisors(n):
    small, large = [], []
    i = 1
    while i * i <= n:
        if n % i == 0:
            small.append(i)
            if i * i != n:
                large.append(n // i)
        i += 1
    return small + large[::-1]


def conds(p, e):
    """(any, a1) for e: some C(T,e,a), and some C(T,e,1)."""
    anyc = a1 = False
    for X in (p + e, e * p + 1):
        if X % 4:
            continue
        N = X // 4
        ds = divisors(N)
        for a in ds:
            for d in divisors(N // a):
                if (a + d) % e == 0:
                    anyc = True
                    if a == 1 or d == 1:
                        a1 = True
        if a1:
            return anyc, a1
    return anyc, a1


def least(p):
    e0 = None
    e = 1
    while True:
        anyc, a1 = conds(p, e)
        if anyc and e0 is None:
            e0 = e
        if a1:
            return e0, e
        e += 1


def main():
    rows = [l.split() for l in open(sys.argv[1]) if l[0].isdigit()]
    step = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    sample = rows[::step]
    # always include the largest e1 rows
    sample += sorted(rows, key=lambda r: -max(int(r[2]), int(r[3])))[:20]
    bad = 0
    for r in sample:
        p = int(r[0])
        e0, e1 = least(p)
        c1 = max(int(r[2]), int(r[3]))
        if (e0, e1) != (int(r[1]), c1):
            bad += 1
            print("MISMATCH", r, e0, e1)
    print(f"checked {len(sample)} primes, {bad} mismatches")


if __name__ == "__main__":
    main()
