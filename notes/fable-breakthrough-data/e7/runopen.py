import subprocess, sys, time
fac = {int(l.split()[0]): l.split()[1:] for l in open('range/cand_2e10_2e11.txt')}
op = sorted(int(l.split()[0]) for l in open('range/resD_2e11.txt') if l.split()[1] == 'OPEN')
part = int(sys.argv[1]); lim = sys.argv[2]; tmo = int(sys.argv[3])
for j, n in enumerate(op):
    if j % 2 != part: continue
    f = fac[n]
    t0 = time.time()
    try:
        r = subprocess.run('ulimit -s unlimited; ./bb3 %d %s -maxnodes %s -quiet' % (len(f) // 2, ' '.join(f), lim), shell=True, capture_output=True, text=True, timeout=tmo)
        out = r.stdout.strip()
    except subprocess.TimeoutExpired:
        out = 'result TIMEOUT'
    print(n, ' '.join(f"{f[i]}^{f[i+1]}" for i in range(0, len(f), 2)), '|', out, '| %.0fs' % (time.time() - t0), flush=True)
