# Research notes

Search data and mathematics about the limits of the covering method. Nothing here is part of
the compared theorems. Labels in each note: Lean, paper, computed, heuristic.

| note | brief | what it is about |
|---|---|---|
| `hard-cores.md`, `hard-cores.json` | 6 | the hard cores H_p mod 840·p, p = 11..61 (computed) |
| `frontier-theory.md` | 3 | near-squares; the points ξ(u); ξ₅ at 17 in no family class with v₁₇(m) ≤ 5 (computed; now proved in Lean on `delegate/xi5-lean`) |
| `xi5-all-levels.md` | 9 | type ab excluded at every level (paper + computed); B and ad excluded to v₁₇ ≤ 13 and v₁₇(4a²d) ≤ 18 (computed) |
| `prime-powers.md`, `prime-powers-data/` | 2 | refining the p = 13 survivors by prime powers (computed, bounded) |

The scripts are in `scripts/analysis/`. The parity rules of `frontier-theory.md` §3 are proved
in Lean on main (`optimality/Optimality/Parity.lean`).
