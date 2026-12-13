"""Brief 115 (3): at e0 = least e = 3 mod 4 with n2(p) | (p+e)/4, obstruction R is broken by reciprocity.
Does a Type II condition hold there, or does the subset effect still block?  Also the least admissible e.
Usage: python3 -I burgess_e.py ../per-prime-data/extremes.tsv"""
import sys, csv
from sympy import divisors, jacobi_symbol

def typeII(p, e):
    N = (p + e) // 4
    ds = divisors(N)
    for a in ds:
        M = N // a
        for d in divisors(M):
            if (a + d) % e == 0:
                return True
    return False

rows = list(csv.DictReader(open(sys.argv[1]), delimiter='\t'))
tot = ok0 = okad = 0; e0s = []; gap = []
for r in rows:
    p, q, eII = int(r['p']), int(r['n2']), int(r['eII'])
    assert jacobi_symbol(q, p) == -1
    e0 = next(e for e in range(3, 4*q + 4, 4) if ((p + e)//4) % q == 0)
    ea = next(e for e in range(3, 10**6, 4) if jacobi_symbol(p, e) == -1)
    tot += 1; e0s.append(e0)
    ok0 += typeII(p, e0); okad += typeII(p, ea)
    gap.append(eII / e0)
print(f"primes {tot}")
print(f"e0 (n2 divides N): median {sorted(e0s)[tot//2]}, max {max(e0s)}")
print(f"Type II holds at e0: {ok0}/{tot} = {ok0/tot:.3f}")
print(f"Type II holds at least admissible e: {okad}/{tot} = {okad/tot:.3f}")
print(f"least Type II e (eII) <= e0 in {sum(g<=1 for g in gap)}/{tot}")
