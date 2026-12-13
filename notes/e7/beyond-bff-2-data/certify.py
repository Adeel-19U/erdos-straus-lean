"""Brief 130: exact re-certification of every file in cert/ (prints Z(1) and whether Bernstein positivity holds)."""
import glob, re
from fractions import Fraction as Fr
from thm import theorem, read_opt, fac_of, ev
for f in sorted(glob.glob('cert/*.txt')):
    n = int(re.findall(r'(\d+)\.txt', f)[0]); P, ok, y, _ = theorem(fac_of(n), read_opt(f))
    print(n, 'Z(1) = %s (%.6f)' % (ev(P, Fr(1)), float(ev(P, Fr(1)))), 'CERTIFIED' if ok else 'not certified', f)
