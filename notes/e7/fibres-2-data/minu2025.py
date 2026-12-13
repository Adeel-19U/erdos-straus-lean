"""Brief 143 item 4: CP-SAT on minU(A) for A = 2025 (= 3^4 5^2): best system found = an UPPER bound on minU(A),
solver bound = a LOWER bound.  Uses Brief 132's minu.py."""
import sys; sys.path.insert(0, '../thmB-audit-data')
from minu import minU
import time
for A in map(int, sys.argv[2:]):
    t = time.time(); print(A, 'minU (lower, upper, status) =', minU(A, float(sys.argv[1])), '%.0fs' % (time.time() - t), flush=True)
