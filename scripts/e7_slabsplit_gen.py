#!/usr/bin/env python3
"""Brief 150 (E7): split the range search `slabRange slabLeaves N` (erdos7/Erdos7/SlabRange.lean) into subtrees that
are checked by separate `decide +kernel` theorems. A guide, not a proof: the kernel checks every piece and the glue.

The mirror of `go3` (as in scripts/e7_bff2range.py) gives each subtree's cost (calls of `go3`, and leaves that run
`gCheck`). A node whose cost exceeds the budget is expanded along its chain over powers of its prime `p`: each power
gives a child subtree (cut recursively) and the chain ends either at a cheap enough remainder (a piece) or, when
`m · p^s ≥ N`, by `go3_skip` at the node for `p + 2` (cut recursively). The nodes above the cut become lemmas proved
by `go3_step` / `go3_skip` (erdos7/Erdos7/SlabRangeSplit.lean).

Writes erdos7/Erdos7/SlabRangeP<k>.lean (pieces, chained imports) and the glue block that goes into
SlabRangeCert.lean (printed to SlabRangeGlue.lean.part).

    python3 scripts/e7_slabsplit_gen.py [N] [budget] [file budget]
"""
import os
import sys

sys.path.insert(0, os.path.dirname(__file__))
import e7_bff2range as E  # noqa: E402

sys.setrecursionlimit(100000)

N = int(sys.argv[1]) if len(sys.argv) > 1 else 4583103525
BUDGET = int(sys.argv[2]) if len(sys.argv) > 2 else 8000
FILE_BUDGET = int(sys.argv[3]) if len(sys.argv) > 3 else BUDGET
GW = 3  # weight of a gCheck leaf against a plain call (rough)
OUT = os.path.join(os.path.dirname(__file__), "..", "erdos7", "Erdos7")


def tcnt(m, p):
    t, x = 0, m
    while x * p < N:
        x *= p
        t += 1
    return t


def gok(B, C, D, m, p):
    t, d = tcnt(m, p), p - 2
    return C * (d + 1) ** t * d < (2 * B + D) * d ** (t + 1) + t * B * d ** t


memo = {}


def cost(node):
    """(calls, gCheck leaves) of go3 at node = (fs, B, C, D, m, p, s, pk); also checks that the search passes."""
    key = (tuple(node[0]),) + tuple(node[1:])
    if key in memo:
        return memo[key]
    fs, B, C, D, m, p, s, pk = node
    if gok(B, C, D, m, p) or N <= m * p:
        r = (1, 0)
    elif not E.prime(p) or N <= m * pk:
        c, g = cost((fs, B, C, D, m, p + 2, 1, p + 2))
        r = (c + 1, g)
    else:
        a, b = pk - 1, (p - 2) * pk + 1
        B2, C2, D2 = B * b, C * (a + b), D * b + a * B
        fs2 = [(p, s)] + fs
        g0 = 0
        if not (C2 < 2 * B2 + D2):
            assert E.gcheck(fs2[::-1]) or m * pk in LEAVES, m * pk
            g0 = 1
        c1, g1 = cost((fs2, B2, C2, D2, m * pk, p + 2, 1, p + 2))
        c2, g2 = cost((fs, B, C, D, m, p, s + 1, pk * p))
        r = (1 + c1 + c2, g0 + g1 + g2)
    memo[key] = r
    return r


def w(node):
    c, g = cost(node)
    return c + GW * g


def lean_node(fuel, node):
    fs, B, C, D, m, p, s, pk = node
    fl = "[" + ", ".join(f"({a}, {b})" for a, b in fs) + "]"
    return f"go3 slabLeaves {fuel} {N} {fl} {B} {C} {D} {m} {p} {s} {pk} = true"


pieces = []  # (name, fuel, node, weight)
glue = []    # lemma texts, emitted deepest first


def emit(fuel, node):
    """Returns the name of a theorem proving go3 at (fuel, node)."""
    fs, B, C, D, m, p, s, pk = node
    if w(node) <= BUDGET or gok(B, C, D, m, p) or N <= m * p or not E.prime(p):
        assert w(node) <= BUDGET, ("cannot split", node, w(node))
        name = f"slabPiece_{len(pieces) + 1}"
        pieces.append((name, fuel, node, w(node)))
        return name
    name = f"slabGlue_{len(glue) + 1}"
    glue.append(None)
    idx = len(glue) - 1
    if N <= m * pk:
        nxt = emit(fuel - 1, (fs, B, C, D, m, p + 2, 1, p + 2))
        proof = f"go3_skip (f := {fuel - 1}) (by decide) (by decide) {nxt}"
    else:
        a, b = pk - 1, (p - 2) * pk + 1
        B2, C2, D2 = B * b, C * (a + b), D * b + a * B
        child = emit(fuel - 1, ([(p, s)] + fs, B2, C2, D2, m * pk, p + 2, 1, p + 2))
        nxt = emit(fuel - 1, (fs, B, C, D, m, p, s + 1, pk * p))
        proof = f"go3_step (f := {fuel - 1}) (by decide) (by decide) (by decide +kernel) {child} {nxt}"
    glue[idx] = (name, f"theorem {name} : {lean_node(fuel, node)} :=\n  {proof}\n")
    return name


def main():
    global LEAVES
    import re
    txt = open(os.path.join(OUT, "SlabLeafDefs.lean")).read()
    LEAVES = set(int(x) for x in re.search(r"def slabLeaves : List ℕ := \[([0-9, ]*)\]", txt).group(1).split(", "))
    root = ([], 1, 1, 0, 1, 3, 1, 3)
    c, g = cost(root)
    print(f"N={N}: {c} calls, {g} leaves past BFF I", file=sys.stderr)
    top = emit(N, root)
    # files: consecutive pieces up to FILE_BUDGET
    files, cur, cw = [], [], 0
    for pc in pieces:
        if cur and cw + pc[3] > FILE_BUDGET:
            files.append(cur)
            cur, cw = [], 0
        cur.append(pc)
        cw += pc[3]
    files.append(cur)
    for old in os.listdir(OUT):
        if re.fullmatch(r"SlabRangeP\d+\.lean", old):
            os.remove(os.path.join(OUT, old))
    for k, fl in enumerate(files, 1):
        prev = f"Erdos7.SlabRangeP{k - 1}"
        lines = ["import Erdos7.SlabRangeSplit"] + (["import Erdos7.SlabLeafDefs",
                 "import Erdos7.SlabLeafList  -- chained after the leaf certificates so no two heavy files build at once "
                 "(memory)"] if k == 1 else [f"import {prev}  -- chained so the pieces build one at a time (memory)"]) + [
                 "",
                 f"/-! Brief 150: subtrees of `slabRange slabLeaves {N}`, file {k} of {len(files)} (generated by "
                 "`scripts/e7_slabsplit_gen.py`). -/", "", "namespace Erdos7", ""]
        for name, fuel, node, wt in fl:
            c, g = cost(node)
            lines.append(f"/-- {c} calls of `go3`, {g} leaves past BFF I. -/")
            lines.append(f"theorem {name} : {lean_node(fuel, node)} := by decide +kernel")
            lines.append("")
        lines.append("end Erdos7")
        open(os.path.join(OUT, f"SlabRangeP{k}.lean"), "w").write("\n".join(lines) + "\n")
        print(f"SlabRangeP{k}: " + ", ".join(f"{n} ({cost(nd)[0]} calls, {cost(nd)[1]} g)" for n, _, nd, _ in fl),
              file=sys.stderr)
    with open(os.path.join(OUT, "..", "SlabRangeGlue.lean.part"), "w") as f:  # pasted into SlabRangeCert.lean
        for name, text in reversed(glue):
            f.write(text + "\n")
        f.write(f"-- top: {top}; last piece file: SlabRangeP{len(files)}\n")
    print(f"{len(pieces)} pieces in {len(files)} files, {len(glue)} glue lemmas, top = {top}", file=sys.stderr)


if __name__ == "__main__":
    main()
