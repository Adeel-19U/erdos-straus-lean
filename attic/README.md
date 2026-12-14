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
| `ErdosStraus/Range.lean`, `ErdosStraus/RangeCert7.lean`, `scripts/gen_range.py` | Brief 128's first range (n < 10⁷, lib `ErdosStrausRange7`, now removed). Superseded by `ES_lt_2e10`; `ES_lt_1e7` and `erdos_242_lt_1e7` are kept, same statements, as corollaries in `ErdosStrausRange/Final.lean` (Brief 149). |
| `ErdosStrausRange/C0.lean` … `C42.lean`, `ErdosStrausRange/Final.lean` | Brief 128's second range (n < 10¹⁰, 43 chunks, about 25 min to build). Superseded by `ES_lt_2e10` (Brief 142, `ErdosStrausRange/E11/`); `ES_lt_1e10`, `ES_lt_10010080080`, `erdos_242_lt_1e10` are kept, same statements, as corollaries in the new `ErdosStrausRange/Final.lean` (Brief 149). `Basic`, `R1`, `Masks`, `Complete` stay in the library because E11 imports them; `scripts/es_range_gen.py` stays because it writes `Masks`/`R1` and `scripts/es_range3_gen.py` imports it (its chunk mode now writes only retired files). |
