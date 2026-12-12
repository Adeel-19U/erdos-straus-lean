"""Summaries and plot for notes/per-prime.md (Brief 15).  [computed]

Inputs: full least_witness.c output for p < 1e9 (TSV) and the histogram files written by
aggregate_witness.awk for 1e9 <= p < 1e11.  Output: per-decade table (TSV), record table,
and a PNG plot of the least ab, least e and n2 against log p.
Usage: python3 summarize_least_witness.py w9.tsv h0.tsv,h1.tsv x0.tsv,x1.tsv outdir
"""
import sys, csv, math, collections
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt

w9, hfiles, xfiles, out = sys.argv[1], sys.argv[2].split(","), sys.argv[3].split(","), sys.argv[4]
H = {k: collections.Counter() for k in "PENM"}   # (decade, value) -> count
cnt = collections.Counter()
recP, recE = [], []                              # running records (p, value)
mP = mE = -1
with open(w9) as f:
    rd = csv.reader(f, delimiter="\t"); next(rd)
    for r in rd:
        p = int(r[0]); n2 = int(r[1]); e = min(int(r[4]), int(r[5])); P = min(int(r[6]), int(r[7])); M = int(r[8])
        d = int(math.log10(p) + 1e-9)
        cnt[d] += 1; H["P"][d, P] += 1; H["E"][d, e] += 1; H["N"][d, n2] += 1; H["M"][d, int(math.log2(M))] += 1
        if P > mP: mP = P; recP.append((p, P, n2))
        if e > mE: mE = e; recE.append((p, e, n2))
for hf in hfiles:
    for line in open(hf):
        t, k, c = line.rstrip("\n").split("\t"); d, v = map(int, k.split(",")) if t != "C" else (int(k), 0)
        c = int(c)
        if t == "C": cnt[d] += c
        else: H[{"P": "P", "E": "E", "N": "N", "M2": "M"}[t]][d, v] += c
xs = []
for xf in xfiles:
    for line in open(xf):
        v = line.rstrip("\n").split("\t")[1:]
        xs.append(tuple(map(int, v[:9])))
xs.sort()
for p, n2, q2, Q1, eII, eI, PII, PI, M in xs:
    P = min(PII, PI); e = min(eII, eI)
    if P > mP: mP = P; recP.append((p, P, n2))
    if e > mE: mE = e; recE.append((p, e, n2))

def stats(key, d):
    items = sorted((v, c) for (dd, v), c in H[key].items() if dd == d)
    n = sum(c for _, c in items); s = sum(v * c for v, c in items); acc = 0; med = None; q99 = None
    for v, c in items:
        acc += c
        if med is None and acc >= n / 2: med = v
        if q99 is None and acc >= 0.99 * n: q99 = v
    return n, s / n, med, q99, items[-1][0]

with open(f"{out}/decades.tsv", "w") as f:
    f.write("decade\tprimes\tmeanP\tmedP\tP99\tmaxP\tmeanE\tmaxE\tshare_e3\tmean_n2\tmax_n2\n")
    for d in sorted(cnt):
        n, mp, medp, p99, maxp = stats("P", d); _, me, _, _, maxe = stats("E", d); _, mn, _, _, maxn = stats("N", d)
        e3 = H["E"][d, 3] / n
        f.write(f"{d}\t{n}\t{mp:.2f}\t{medp}\t{p99}\t{maxp}\t{me:.3f}\t{maxe}\t{e3:.4f}\t{mn:.2f}\t{maxn}\n")
with open(f"{out}/records.tsv", "w") as f:
    f.write("kind\tp\tvalue\tn2\n")
    for p, v, n2 in recP: f.write(f"least_ab\t{p}\t{v}\t{n2}\n")
    for p, v, n2 in recE: f.write(f"least_e\t{p}\t{v}\t{n2}\n")

fig, ax = plt.subplots(1, 2, figsize=(11, 4.2))
L = [math.log(p) for p, _, _ in recP]; ax[0].plot(L, [v for _, v, _ in recP], "o-", ms=3, label="record of least ab (min over Type I, II)")
ds = sorted(cnt); lg = [math.log(10 ** (d + 0.5)) for d in ds]
ax[0].plot(lg, [stats("P", d)[3] for d in ds], "s--", ms=3, label="99th percentile of least ab, per decade")
ax[0].plot(lg, [stats("P", d)[1] for d in ds], "^:", ms=3, label="mean least ab, per decade")
ax[0].plot(lg, [stats("N", d)[4] for d in ds], "d-.", ms=3, label="max least non-residue n2, per decade")
ax[0].set_yscale("log"); ax[0].set_xlabel("log p"); ax[0].set_ylabel("ab"); ax[0].legend(fontsize=7); ax[0].set_title("least 4ab / 4, hard-class primes")
ax[1].plot([math.log(p) for p, _, _ in recE], [v for _, v, _ in recE], "o-", ms=3, label="record of least e")
ax[1].plot(lg, [stats("E", d)[4] for d in ds], "s--", ms=3, label="max least e, per decade")
ax[1].plot(lg, [stats("E", d)[1] for d in ds], "^:", ms=3, label="mean least e, per decade")
ax[1].set_xlabel("log p"); ax[1].set_ylabel("e"); ax[1].legend(fontsize=7); ax[1].set_title("least e, hard-class primes")
fig.tight_layout(); fig.savefig(f"{out}/least-witness.png", dpi=110)
print(open(f"{out}/decades.tsv").read()); print("records:", recP[-6:], recE[-4:])
