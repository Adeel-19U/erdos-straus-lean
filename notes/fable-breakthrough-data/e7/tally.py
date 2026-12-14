import sys, collections
B = 105411381075
rows = {}
for fn in ['range/res_N0_2e9.txt', 'range/res_2e9_2e10.txt', 'range/resB_2e11_00.txt', 'range/resB_2e11_01.txt']:
    for line in open(fn):
        w = line.split()
        rows[int(w[0])] = w[1:]
for line in open('range/resD_2e11.txt'):
    w = line.split(); rows[int(w[0])] = w[1:]
E = {}
for fn in ['open_a.log', 'open_b.log']:
    for line in open(fn):
        n = int(line.split()[0]); E[n] = line.split('|')[1].split()[1]
print('candidates total', len(rows), 'min', min(rows), 'max', max(rows))
c = collections.Counter(); om = collections.Counter()
for n, w in rows.items():
    if n < B:
        v = w[0]
        if v in ('OPEN', 'NEEDD'): v = 'Dplus' if E.get(n) == 'CERTIFIED' else 'UNSETTLED'
        c[v] += 1
print('below', B, ':', sum(c.values()), dict(c))
above = collections.Counter(); openabove = []
for n, w in sorted(rows.items()):
    if n >= B:
        v = w[0]
        if v in ('OPEN', 'NEEDD'):
            v = 'Dplus' if E.get(n) == 'CERTIFIED' else ('TIMEOUT' if E.get(n) == 'TIMEOUT' else 'NOTRUN')
            if v != 'Dplus': openabove.append((n, v))
        above[v] += 1
print('in [B, 2e11]:', sum(above.values()), dict(above))
print('unsettled above:', len(openabove)); print(openabove)
# sizes of D trees
dn = sorted((int(w[1]), n) for n, w in rows.items() if w[0] == 'D' and n < B)
print('D trees below B: count', len(dn), 'median nodes', dn[len(dn)//2][0], 'max', dn[-1], 'total nodes', sum(x for x, _ in dn))
print('D with nodes==1:', sum(1 for x, _ in dn if x == 1))
