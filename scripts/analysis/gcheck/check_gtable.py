# Compare gsets output with the Finsets of the Lean theorems gSet_eq_ℓ (GTable.lean on main).
import re, sys
src = open(sys.argv[1]).read()
lean = {int(l): sorted(int(x) for x in s.split(',')) for l, s in re.findall(r'theorem gSet_eq_(\d+) : gSet \d+ = \{([^}]*)\}', src)}
mine = {int(t[0]): [int(x) for x in t[1:]] for t in (ln.split() for ln in open(sys.argv[2]))}
bad = [l for l in lean if lean[l] != mine[l]]
print(len(lean), "Lean tables;", "mismatches:", bad)
