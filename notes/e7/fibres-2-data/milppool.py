"""Brief 143 (guide): integer adversary over a pool: max number of bad fibres (integer multiplicities) with
sum c <= beta.  Pool-restricted, so it is a LOWER bound on the true integer adversary (Theorem F' in fibres-2.md §5)."""
import sys, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from cgfast import setup, read_opt
n = int(sys.argv[1]); ch = read_opt(sys.argv[2]); h = int(sys.argv[3]); A = np.load(sys.argv[4]); TL = float(sys.argv[5])
_, y, oth, m, Ks, base, beta = setup(n, ch, h)
A = A[:, (A <= beta[:, None]).all(0)]
r = milp(c=-np.ones(A.shape[1]), constraints=[LinearConstraint(A, -np.inf, beta)], integrality=np.ones(A.shape[1]),
         bounds=Bounds(0, np.inf), options=dict(time_limit=TL, disp=False))
print('pool', A.shape[1], 'integer adversary (pool) >=', -r.fun if r.x is not None else None, 'MILP dual bound (pool only)',
      getattr(r, 'mip_dual_bound', None), 'need y_h', y[h], r.message)
