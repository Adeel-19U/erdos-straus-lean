import subprocess, sys, os, time
fac = {int(l.split()[0]): l.split()[1:] for l in open('range/cand_2e10_2e11.txt')}
ns = [22915517625, 35137127025, 41247931725, 44303334075, 45176306175, 50414138775, 56961429525, 68746552875,
      83219511375, 94935715875, 96245174025, 101483006625, 75293843625]
for n in ns:
    f = fac[n]; path = f'certD/E_{n}.txt'; t0 = time.time()
    r = subprocess.run('ulimit -s unlimited; ./bb3 %d %s -maxnodes 5000000 -quiet -emit %s' % (len(f) // 2, ' '.join(f), path), shell=True, capture_output=True, text=True)
    assert 'CERTIFIED' in r.stdout and 'NOT' not in r.stdout, (n, r.stdout)
    r2 = subprocess.run([sys.executable, 'checkE.py', path], capture_output=True, text=True)
    assert 'VERIFIED' in r2.stdout, (n, r2.stdout, r2.stderr[-400:])
    print(n, r.stdout.strip(), '|', r2.stdout.strip().split(': ')[1], '| %.0fs' % (time.time() - t0), flush=True)
    if os.path.getsize(path) > 3e6: os.remove(path)
print('all', len(ns), 'enlarged certificates generated and independently verified')
