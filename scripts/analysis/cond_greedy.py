"""cond_greedy.py -- Brief 31: coverage of the conditions C(T,e,a) and a greedy cover.  [computed]

Reads the binary records of cond_families.c (one or more files), prints
  * per-condition coverage (top conditions),
  * a greedy cover of all records (cumulative coverage),
  * the primes satisfying the fewest conditions, and the primes covered last by the greedy order.
Optional: --lw file.tsv  compares least e (Type II, Type I) with least_witness.c output.
Usage: python3 cond_greedy.py out.txt c0.bin [c1.bin ...] [--lw lw.tsv] [--NE 25] [--A 64]
"""
import sys, numpy as np

def load(paths):
    P, K, E2, E1, IDS = [], [], [], [], []
    for path in paths:
        raw = np.fromfile(path, dtype=np.uint8)
        pos, n = 0, len(raw)
        # records are variable length: walk the headers with a view of u16
        u16 = raw.view(np.uint16) if n % 2 == 0 else raw[:-1].view(np.uint16)
        # header: u32 p (2 u16), u16 k, u16 eII, u16 eI  => 5 u16, then k u16
        w = 0; L = len(u16)
        starts = []
        while w < L:
            k = int(u16[w + 2]); starts.append(w); w += 5 + k
        starts = np.array(starts, dtype=np.int64)
        p = u16[starts].astype(np.uint64) | (u16[starts + 1].astype(np.uint64) << 16)
        k = u16[starts + 2].astype(np.int64)
        P.append(p); K.append(k); E2.append(u16[starts + 3]); E1.append(u16[starts + 4])
        # ids: gather
        tot = int(k.sum()); off = np.repeat(starts + 5 - np.concatenate([[0], np.cumsum(k)[:-1]]), k)
        IDS.append(u16[off + np.arange(tot)])
    return (np.concatenate(P), np.concatenate(K), np.concatenate(E2), np.concatenate(E1),
            np.concatenate(IDS).astype(np.int64))

def name(i, NE, A):
    T, r = divmod(i, NE * A); ei, a1 = divmod(r, A)
    return ("II" if T == 0 else "I", 3 + 4 * ei, a1 + 1)

def main():
    args = sys.argv[1:]; outp = args.pop(0)
    NE, A, lw = 25, 64, None
    files = []
    while args:
        x = args.pop(0)
        if x == "--lw": lw = args.pop(0)
        elif x == "--NE": NE = int(args.pop(0))
        elif x == "--A": A = int(args.pop(0))
        else: files.append(x)
    p, k, e2, e1, ids = load(files)
    n = len(p); nid = 2 * NE * A
    rec = np.repeat(np.arange(n), k)
    out = open(outp, "w")
    def pr(*s): print(*s, file=out); print(*s)
    pr(f"records: {n} hard-class primes, p < {int(p.max()) + 1}; catalogue: T in {{II,I}}, e = 3..{3 + 4 * (NE - 1)}, a <= {A}")
    pr(f"primes satisfying no condition of the catalogue: {int((k == 0).sum())}")
    pr(f"conditions satisfied per prime: min {k.min()}, median {int(np.median(k))}, mean {k.mean():.1f}")
    cnt = np.bincount(ids, minlength=nid)
    order = np.argsort(-cnt)
    pr("\n## Coverage of single conditions (top 40)")
    pr("T\te\ta\tprimes\tshare")
    for i in order[:40]:
        T, e, a = name(i, NE, A); pr(f"{T}\t{e}\t{a}\t{cnt[i]}\t{cnt[i] / n:.4f}")
    pr("\n## Coverage of the a = 1 conditions, Type II and I, by e")
    pr("e\tII(a=1)\tI(a=1)")
    for ei in range(NE):
        pr(f"{3 + 4 * ei}\t{cnt[(0 * NE + ei) * A]}\t{cnt[(1 * NE + ei) * A]}")
    # greedy
    start = np.concatenate([[0], np.cumsum(k)])
    byid_order = np.argsort(ids, kind="stable"); byid_rec = rec[byid_order]
    idstart = np.concatenate([[0], np.cumsum(cnt)])
    covered = np.zeros(n, bool); first = np.full(n, -1); live = cnt.copy(); step = 0; tot = 0
    pr("\n## Greedy cover")
    pr("step\tT\te\ta\tnew\tcovered\tuncovered")
    chosen = []
    while live.max() > 0:
        c = int(np.argmax(live)); prs = byid_rec[idstart[c]:idstart[c + 1]]
        new = prs[~covered[prs]]
        covered[new] = True; first[new] = step; tot += len(new)
        # decrement live counts of every condition of the newly covered primes
        lens = k[new]; offs = np.repeat(start[new] - np.concatenate([[0], np.cumsum(lens)[:-1]]), lens)
        sub = ids[offs + np.arange(int(lens.sum()))]
        live -= np.bincount(sub, minlength=nid)
        T, e, a = name(c, NE, A); chosen.append((T, e, a))
        pr(f"{step + 1}\t{T}\t{e}\t{a}\t{len(new)}\t{tot}\t{n - tot}"); step += 1
    pr(f"\ngreedy uses {step} conditions; uncovered: {n - tot}")
    # hardest primes
    pr("\n## Primes satisfying the fewest conditions")
    pr("p\t#conds\tleast e (II)\tleast e (I)\tconditions")
    for j in np.argsort(k, kind="stable")[:25]:
        cs = ",".join("%s/%d/%d" % name(int(i), NE, A) for i in ids[start[j]:start[j + 1]])
        pr(f"{p[j]}\t{k[j]}\t{e2[j]}\t{e1[j]}\t{cs}")
    pr("\n## Primes covered only by the last greedy conditions (first covering step >= step-5)")
    late = np.where(first >= step - 5)[0]
    for j in late[:40]:
        pr(f"{p[j]}\tstep {first[j] + 1}\t#conds {k[j]}")
    # how many conditions are needed: distribution of 'first step'
    pr("\n## Number of primes first covered at greedy step s (s = 1..)")
    pr(" ".join(str(int(x)) for x in np.bincount(first[first >= 0])))
    # a = 1 only, Type II only: union coverage by e
    if lw:
        import csv
        d = {}
        with open(lw) as f:
            r = csv.reader(f, delimiter="\t"); next(r)
            for row in r: d[int(row[0])] = (int(row[4]), int(row[5]))
        mism = 0; m = 0
        for j in range(n):
            q = int(p[j])
            if q in d:
                m += 1
                emax = 3 + 4 * (NE - 1)
                for ref, ours in zip(d[q], (int(e2[j]), int(e1[j]))):
                    if not (ref == ours or (ours == 0 and ref > emax)): mism += 1
        pr(f"\ncross-check with least_witness.c: {m} primes compared, {mism} mismatches in (least e II, least e I)"
           f" (0 here means least e > {3 + 4 * (NE - 1)})")
    np.save(outp + ".k.npy", k); np.save(outp + ".p.npy", p); np.save(outp + ".first.npy", first)

main()
