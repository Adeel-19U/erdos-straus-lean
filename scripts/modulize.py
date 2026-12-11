# Put every Lean source in the module format Palomar requires:
#   module / public import ... / @[expose] public section
# Idempotent: files that already start with `module` are left alone.
# usage: modulize.py [repo root]   (default: parent of this script's folder)
import pathlib, sys

root = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parents[1])
files = [root / "ErdosStraus.lean", root / "Challenge.lean", root / "Solution.lean"]
files += sorted((root / "ErdosStraus").rglob("*.lean"))
for f in files:
    if not f.exists():
        continue
    text = f.read_text()
    if text.lstrip().startswith("module"):
        continue
    lines = text.splitlines()
    imports = [l for l in lines if l.startswith("import ")]
    rest = [l for l in lines if not l.startswith("import ")]
    while rest and not rest[0].strip():
        rest.pop(0)
    # Challenge holds only theorem statements, so nothing in it needs exposing.
    section = "public section" if f.name == "Challenge.lean" else "@[expose] public section"
    head = ["module", ""] + ["public " + l for l in imports] + ([""] if imports else []) + [section, ""]
    f.write_text("\n".join(head + rest) + "\n")
    print("converted", f.relative_to(root))
