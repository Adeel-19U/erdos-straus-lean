import subprocess, sys
base = "./search 7 3 4 5 2 7 2 11 1 13 1 17 1 19 1  0 0 0 0 0 0 0".split()
def run(m, init=None):
    cmd = base + ["-m1"] + [repr(x) for x in m]
    if init: cmd += ["-init", init]
    return float(subprocess.run(cmd, capture_output=True, text=True).stdout.strip())
u = [27/41, 9/41, 3/41, 1/41]
z0 = run(u)
print("uniform", z0)
for t in range(4):
    for h in (0.01, -0.01):
        m = list(u); m[t] += h
        z = run(m)
        print("dm_%d = %+.2f : Z = %.6f  dZ/dm = %.4f" % (t+1, h, z, (z - z0)/h))
