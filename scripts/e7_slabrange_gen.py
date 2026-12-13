#!/usr/bin/env python3
"""Brief 140 (E7): data for `go3` / `slabRange` (erdos7/Erdos7/SlabRange*.lean). A guide, not a proof: the kernel
re-checks everything.

1. Runs the mirror of `go2` (scripts/e7_bff2range.py) to N = 4,583,103,525 and collects the leaves that neither
   BFF I (psi < 1) nor BFF II (gCheck) closes: 120 of them.
2. For each, takes the rule set recorded by Brief 127 (`notes/e7/beyond-bff-data/pass_2e9.txt`, `pass_2e10.txt` on
   research-notes; tags II / T / S), mirrors `slabCheck` (divisor enumeration, `phiR`, alpha table, y, u-bar, the
   least-prime recursion for Z) in exact arithmetic and finds the least Bernstein degree K that `posL (hom zs K)`
   accepts.
3. Writes the Lean leaf files `erdos7/Erdos7/SlabLeaves<k>.lean` (chunks) and `SlabLeafList.lean`.

    python3 scripts/e7_slabrange_gen.py <path to beyond-bff-data> [N] [chunk size]

Brief 140 measured: a 6- or 7-prime leaf costs about 9 s of kernel time with `slabCheck`; an 8-prime leaf (7 of the
120, the first at 1,673,196,525) runs out of memory (> 5.7 GB resident, killed at 8 GB). So the committed range is
N = 1,673,196,525 (31 leaves); leaves with 8 primes are put one per file.
"""
import ast
import itertools
import os
import sys
from fractions import Fraction as Fr
from math import comb

sys.path.insert(0, os.path.dirname(__file__))
import e7_bff2range as E  # noqa: E402

N = 4583103525


def factor(n):
    out, p = [], 3
    while n > 1:
        if n % p == 0:
            s = 0
            while n % p == 0:
                n //= p
                s += 1
            out.append((p, s))
        p += 2
    return out


def divs(l):
    ds = [1]
    for p, s in l:
        ds = [d * p ** e for d in ds for e in range(s + 1)]
    return ds


def supp(pl, d):
    return tuple(p for p in pl if d % p == 0)


def phi(drop, pl, m):
    a = drop(supp(pl, m))
    if a and m % a == 0 and (m // a) % a != 0 and m // a > 1:
        return m // a
    return m


def ubar(l, drop):
    pl = [p for p, _ in l]
    alpha = {}
    for m in divs(l):
        if m <= 1:
            continue
        d = phi(drop, pl, m)
        k = supp(pl, d)
        Q = 1
        for p, s in l:
            if d % p == 0:
                Q *= p ** s
        alpha[k] = alpha.get(k, 0) + Q // d
    y = {p: p ** s - alpha.get((p,), 0) for p, s in l}
    u = {}
    for k, a in alpha.items():
        den = 1
        for p in k:
            den *= y[p]
        u[k] = Fr(a, den)
    return y, u


def zpoly(u, pl):
    """Z(U) by the least-prime recursion, memoised on the sub-tuple."""
    memo = {}

    def Z(U):
        if U in memo:
            return memo[U]
        if not U:
            return [Fr(1)]
        p, t = U[0], U[1:]
        res = list(Z(t))
        for r in range(1, len(t) + 1):
            for J in itertools.combinations(t, r):
                rest = tuple(x for x in t if x not in J)
                c = u.get((p,) + J, Fr(0))
                if c == 0:
                    continue
                zz = Z(rest)
                while len(res) < len(zz) + 1:
                    res.append(Fr(0))
                for i, a in enumerate(zz):
                    res[i + 1] -= c * a
        memo[U] = res
        return res

    z = Z(tuple(pl))
    while len(z) > 1 and z[-1] == 0:
        z.pop()
    return z


def bern_ok(zs, K):
    if len(zs) > K + 1:
        return False
    co = [0] * (K + 1)
    for i, c in enumerate(zs):
        for j in range(K - i + 1):
            co[i + j] += c * comb(K - i, j)
    return co[0] > 0 and all(c >= 0 for c in co) and sum(zs) > 0


def drop_fn(tag, l, R):
    pl = [p for p, _ in l]
    if tag == 'II':
        p1 = pl[0]
        return lambda S: p1 if len(S) == 2 and S[0] == p1 else 0
    if tag == 'T':
        return lambda S: 3 if (3 in S and 5 not in S and len(S) >= 2) else (5 if (len(S) == 2 and 5 in S and 3 not in S) else 0)
    rules = {tuple(sorted(pl[i] for i in Sx)): pl[a] for a, Sx in R}
    return lambda S: rules.get(tuple(S), 0)


def main():
    global N
    data = sys.argv[1]
    N = int(sys.argv[2]) if len(sys.argv) > 2 else N
    chunk = int(sys.argv[3]) if len(sys.argv) > 3 else 10
    rec = {}
    for f in ('pass_2e9.txt', 'pass_2e10.txt'):
        for line in open(os.path.join(data, f)):
            t = line.split(maxsplit=2)
            rec[int(t[0])] = (t[1], ast.literal_eval(t[2]) if len(t) > 2 else None)
    ok, calls, gl, fails = E.run(N)
    print(f"go2 mirror to {N}: calls={calls}, g-leaves={len(gl)}, slab leaves={len(fails)}")
    leaves = []
    for n in sorted(fails):
        l = factor(n)
        tag, R = rec[n]
        drop = drop_fn(tag, l, R)
        y, u = ubar(l, drop)
        assert all(v > 0 for v in y.values()), n
        z = zpoly(u, [p for p, _ in l])
        from math import lcm
        D = 1
        for c in z:
            D = lcm(D, c.denominator)
        zs = [int(c * D) for c in z]
        K = len(zs) - 1
        while not bern_ok(zs, K):
            K += 1
            assert K < 200, n
        leaves.append((n, l, tag, R, K, float(sum(z))))
    print("tags:", {t: sum(1 for x in leaves if x[2] == t) for t in ('II', 'T', 'S')},
          "max K:", max(x[4] for x in leaves), "min Z(1): %.6f" % min(x[5] for x in leaves))
    out = os.path.join(os.path.dirname(__file__), '..', 'erdos7', 'Erdos7')

    def lean_drop(tag, l, R):
        pl = [p for p, _ in l]
        if tag == 'II':
            return f"(dropBFF {pl[0]})"
        if tag == 'T':
            return "dropT"
        rs = ", ".join(f"([{', '.join(str(pl[i]) for i in sorted(Sx))}], {pl[a]})" for a, Sx in R)
        return f"(dropL [{rs}])"

    small = [x for x in leaves if len(x[1]) < 8]
    big = [x for x in leaves if len(x[1]) >= 8]
    chunks = [small[i:i + chunk] for i in range(0, len(small), chunk)] + [[x] for x in big]
    for f in os.listdir(out):
        if f.startswith('SlabLeaves') and f.endswith('.lean'):
            os.remove(os.path.join(out, f))
    for ci, ch in enumerate(chunks, 1):
        lines = [f"import Erdos7.SlabRange\n",
                 f"/-! Brief 140: Theorem B leaf certificates, chunk {ci} of {len(chunks)} "
                 f"(generated by `scripts/e7_slabrange_gen.py`). -/\n",
                 "namespace Erdos7\n"]
        for n, l, tag, R, K, _ in ch:
            ls = "[" + ", ".join(f"({p}, {s})" for p, s in l) + "]"
            lines.append(f"theorem slabGood_{n} : SlabGood {n} :=\n  slabGood_of_check (n := {n}) "
                         f"(l := {ls}) (drop := {lean_drop(tag, l, R)}) (K := {K}) (by decide +kernel)\n")
        lines.append("end Erdos7\n")
        open(os.path.join(out, f"SlabLeaves{ci}.lean"), 'w').write("\n".join(lines))
    imports = "\n".join(f"import Erdos7.SlabLeaves{ci}" for ci in range(1, len(chunks) + 1))
    body = [imports + "\n",
            "/-! Brief 140: the list of the leaves of `go3` closed by Theorem B, and the proof that every one is "
            "`SlabGood` (generated by `scripts/e7_slabrange_gen.py`). -/\n",
            "namespace Erdos7\n",
            f"/-- The leaves of `go3` below {N:,} that BFF I and II do not close. -/",
            "def slabLeaves : List ℕ := [" + ", ".join(str(x[0]) for x in leaves) + "]\n",
            "theorem slabGood_slabLeaves : ∀ n ∈ slabLeaves, SlabGood n := by",
            "  intro n hn",
            "  simp only [slabLeaves, List.mem_cons, List.not_mem_nil, or_false] at hn",
            "  rcases hn with " + " | ".join("rfl" for _ in leaves),
            ]
    body += [f"  · exact slabGood_{x[0]}" for x in leaves]
    body.append("\nend Erdos7\n")
    open(os.path.join(out, "SlabLeafList.lean"), 'w').write("\n".join(body))
    print(f"wrote {len(chunks)} chunk files")


if __name__ == '__main__':
    main()
