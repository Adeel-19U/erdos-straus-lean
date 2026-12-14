from bplus import *
base = '../../e7/beyond-bff-2-data/cert/'
for name in ['best_notcertified_4583103525', 'best_notcertified_13749310575',
             'best_notcertified_15058768725', 'best_notcertified_16643902275']:
    n = int(name.split('_')[-1]); fac = factor(n); k = len(fac)
    ch = read_cert(base + name + '.txt', k)
    for th in ([0]*k, [1]+[0]*(k-1), [1,1]+[0]*(k-2), [1,1,1]+[0]*(k-3), [Fr(1,2)]+[0]*(k-1), [Fr(3,4)]+[0]*(k-1)):
        r = theorem(fac, ch, th)
        P = r['P']
        mn = min(ev(P, Fr(j,200)) for j in range(201))
        print(n, [str(t) for t in th[:3]], 'Z(1)=%.6f' % float(r['Z1']), 'min grid=%.6f' % float(mn),
              'm3=', [float(x) for x in r['W'][0][0][1:]])
    print()
