"""Exact minimum number of uncovered residues mod N, one class per divisor d>1 of N (CP-SAT, 2 workers).
Returns (lower_bound, best_found, status). Exact only when status == OPTIMAL."""
from ortools.sat.python import cp_model
from thmB import divisors
def minU(N, tl=60.0):
    D = divisors(N)
    m = cp_model.CpModel(); x = {}
    for d in D:
        for r in range(d): x[d, r] = m.NewBoolVar('')
        m.AddExactlyOne(x[d, r] for r in range(d))
    m.Add(x[D[0], 0] == 1)                      # translate so the smallest modulus uses class 0
    c = [m.NewBoolVar('') for t in range(N)]
    for t in range(N): m.AddBoolOr([x[d, t % d] for d in D] + [c[t].Not()])
    m.Maximize(sum(c))
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = tl; s.parameters.num_workers = 2
    st = s.Solve(m)
    return N - int(s.BestObjectiveBound()), N - int(s.ObjectiveValue()), s.StatusName(st)
if __name__ == '__main__':
    import sys, time
    for N in map(int, sys.argv[1:]):
        t = time.time(); print(N, minU(N), '%.1fs' % (time.time() - t), flush=True)
