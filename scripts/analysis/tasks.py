# The research task list for the frontier workflow: shard g of 80 -> survivors.py arguments.
import sys
G7 = ("ErdosStraus/Salez7/Base.lean", "892371480")
TASKS = [("13", "29,31,37", k, 16) for k in range(16)] + \
        [(p, "29,31", k, 16) for p in ("11", "17", "19", "23") for k in range(16)]
g = int(sys.argv[1])
p, qs, k, n = TASKS[g]
print(" ".join([*G7, p, qs, f"{k}/{n}", f"out/p{p}_s{k}.json"]))
