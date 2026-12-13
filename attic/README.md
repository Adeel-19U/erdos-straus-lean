# Attic

Retired files, kept for history (Brief 122's stale-file list, archived 14 Dec 2026). Nothing in the build, CI,
`scripts/regenerate.sh` or any README depends on them, and they are not maintained: paths inside them still refer to
their old locations, so a script may need its paths adjusted before it runs from here.

| File (old location = path without `attic/`) | Why retired |
|---|---|
| `Gemfile`, `Gemfile.lock` | Only the `licensee` gem; used by no workflow or script. |
| `scripts/palomar/` | Palomar registry pre-checks; no submission is planned, and no workflow ran them. |
| `scripts/statement_types.sh`, `scripts/xi5/statement_dump.py` | Duplicates of `scripts/stmtdump/`, which is kept (it covers both packages and the dependencies of each statement). |
| `scripts/xi5/proto.py` | Python prototype of the Xi5 cores; superseded by `scripts/xi5/gen.py` and the Lean library. |
| `notes/xi5-lean.md` | Identical copy of `notes/xi5-lean.md` on the `research-notes` branch, which is the maintained one. |
| `scripts/analysis/big_families.py`, `big_modulus.py`, `compat.py`, `typeii_cover.py` | One-off searches; no document cites them by name. |
| `scripts/analysis/referee_family_check.py`, `star_coprime_check.c` | One-off checks from Briefs 16 and 79 (the second is now the Lean theorem `Xi5.star_coprime`). |
