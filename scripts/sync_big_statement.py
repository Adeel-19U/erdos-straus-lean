# Copy the current list of excluded non-square classes mod 2,762,760 (bigExtra in Big/Base.lean)
# into the statements of ErdosStraus.lean, Challenge.lean and Solution.lean, and update counts.
import re, os
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
base = open(os.path.join(ROOT, "ErdosStraus/Big/Base.lean")).read()
extra = [int(x) for x in re.search(r"def bigExtra : List Nat := \[(.*?)\]", base, re.S).group(1).replace("\n", " ").split(",")]
SQ = 1980
def wrap(xs, per=10, ind="      "):
    return (",\n" + ind).join(", ".join(map(str, xs[i:i + per])) for i in range(0, len(xs), per))
new_list = "[" + wrap(extra) + "]"
for name in ["ErdosStraus.lean", "Challenge.lean", "Solution.lean"]:
    p = os.path.join(ROOT, name); s = open(p).read()
    s = re.sub(r"(\(h : n % 2762760 ∉\n      )\[.*?\]\)", lambda m: m.group(1) + new_list + ")", s, flags=re.S)
    s = re.sub(r"\b(\d{3}) listed classes", f"{len(extra)} listed classes", s)
    s = re.sub(r"the \d{3} listed ones", f"the {len(extra)} listed ones", s)
    s = re.sub(r"excludes 2,\d{3} classes", f"excludes {SQ + len(extra):,} classes", s)
    open(p, "w").write(s)
print(len(extra), "listed;", SQ + len(extra), "excluded in all")
