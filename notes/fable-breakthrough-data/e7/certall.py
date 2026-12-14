import subprocess, sys, os
from bplus import factor
ns = []
for fn in sys.argv[2:]:
    for line in open(fn):
        w = line.split()
        if w[1] == 'D': ns.append((int(w[0]), int(w[2])))
ns.sort()
lim = int(sys.argv[1])
done = 0; tot_leaves = 0
for n, nodes in ns:
    if nodes > lim: print('skip (large)', n, nodes); continue
    fac = factor(n)
    path = f'certD/{n}.txt'
    if not os.path.exists(path):
        args = ['./bb2', str(len(fac))] + [str(x) for ps in fac for x in ps] + ['-emit', path, '-quiet', '-maxnodes', '400000000']
        r = subprocess.run(args, capture_output=True, text=True)
        assert 'CERTIFIED' in r.stdout, (n, r.stdout)
    r = subprocess.run([sys.executable, 'checkD.py', path], capture_output=True, text=True)
    assert 'VERIFIED' in r.stdout, (n, r.stdout, r.stderr[-300:])
    done += 1
print('certificates generated and independently verified:', done, 'of', len(ns))
