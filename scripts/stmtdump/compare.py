"""Compare two statement dumps from make_dump.sh (Brief 50).
usage: python3 compare.py before.txt after.txt
A theorem counts as identical only if its type hash is equal and every project constant its
type depends on (transitively through definition bodies) has the same type and body hash."""
import sys

def parse(path):
    d = {}; cur = None
    for line in open(path):
        if line.startswith('THM '):
            cur = line.split()[1]; d[cur] = {'type': '', 'hash': '', 'deps': {}}
        elif line.startswith('MISSING '):
            d[line.split()[1]] = None; cur = None
        elif cur and line.startswith('  TYPE '):
            d[cur]['type'] = line[7:].strip()
        elif cur and line.startswith('  TYPEHASH '):
            d[cur]['hash'] = line.split()[1]
        elif cur and line.startswith('  DEP '):
            p = line.split(); d[cur]['deps'][p[1]] = tuple(p[2:5])
    return d

b, a = parse(sys.argv[1]), parse(sys.argv[2])
same, changed, missing, alldeps = [], [], [], {}
for n in sorted(set(a) | set(b)):
    x, y = b.get(n), a.get(n)
    if x is None or y is None:
        missing.append((n, 'before' if x is None else 'after')); continue
    dd = sorted(k for k in set(x['deps']) | set(y['deps'])
                if k in x['deps'] and k in y['deps'] and x['deps'][k] != y['deps'][k]
                or (k in x['deps']) != (k in y['deps']))
    for k in dd: alldeps[k] = (x['deps'].get(k), y['deps'].get(k))
    if x['hash'] != y['hash'] or dd:
        changed.append((n, x['type'] != y['type'], x['hash'] != y['hash'], dd))
    else:
        same.append(n)
print(f"identical: {len(same)}   changed: {len(changed)}   missing on one side: {len(missing)}")
for n, side in missing: print(f"  MISSING {side}: {n}")
for n, t, h, dd in changed:
    print(f"  CHANGED {n}: text {'differs' if t else 'same'}, type hash {'differs' if h else 'same'}"
          + (f"; deps reached only on one side or with new hashes: {len(dd)}" if dd else ""))
print("dependencies whose type/body hash differ (present on both sides):")
for k, (u, v) in sorted(alldeps.items()):
    if u and v: print(f"  {k}: {u} -> {v}")
