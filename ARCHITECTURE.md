# Architecture

How this repository is laid out, what is trusted where, and what CI checks. Both problems are open; nothing here proves
either. Overview of results: [README.md](README.md).

## Packages

| package | where | depends on | what it holds |
|---|---|---|---|
| root (`erdos-straus-lean`) | `ErdosStraus.lean`, `ErdosStraus/`, `Challenge.lean`, `Solution.lean` | Lean core only | Mordell, Ionascu–Wilson, the Salez-type sieves; the eight compared theorems (`Challenge.lean` states them with `sorry` by design, `Solution.lean` proves them) |
| root, library `ErdosStrausRange` | `ErdosStrausRange/` (`E11/` holds the chain) | the root package | the kernel-checked range n < 2·10¹⁰ (`ES_lt_2e10`) and its corollaries (`ES_lt_1e10`, `ES_lt_1e7`, `Final.lean`); not a default target (about 27 min to build) |
| `optimality/` | `Optimality/`, `Density/`, `Xi5/` | Mathlib, the root package (`path = ".."`), ErdosTrackA (`xapqrt/erdos-tracka`) | limits of the covering method, τ theory, density, the conditional bridges |
| `optimality/` library `Xi5` | `optimality/Xi5/` | as `optimality/` | ξ-point certificates (about 2,600 generated chunks); not a default target, but `Optimality.lean` imports 19 of its modules (none of the chunks) |
| `external/trybushnyi/` | `Bridge.lean`, `PrimesDensity.lean` | Trybushnyi's third-party Lean package (pinned archive, Lean 4.22) | our bridge files only; nothing of his is copied here |
| `erdos7/` | `Erdos7.lean`, `Erdos7/` | Mathlib only (same pin as `optimality/`) | Erdős Problem 7 (odd coverings) |

```mermaid
graph LR
  core[Lean core] --> root[root package]
  mathlib[Mathlib] --> opt[optimality: Optimality, Density]
  root --> opt
  tracka[ErdosTrackA] --> opt
  opt --> xi5[optimality: Xi5]
  xi5 -. 19 modules imported .-> opt
  tryb[Trybushnyi package, pinned] --> bridge[external/trybushnyi bridge]
  mathlib --> e7[erdos7]
```

## Trust boundaries

- **Proved here (Lean, standard axioms):** everything in the packages' axiom audits (root 8/8 in `build`,
  `optimality/Audit.lean`, `erdos7/Audit.lean`, `RangeAudit.lean`, the in-file `#print axioms` lines of
  `optimality/Xi5/`). A theorem not in an audit is built by CI but its axioms are not checked; `scripts/audit_coverage.py` checks that every headline
  theorem (named in a README or marked `-- AUDIT`) is audited.
- **Third-party theorem built in CI:** Trybushnyi's E₄(N) bound (arXiv:2611.14167, unrefereed). The `trybushnyi`
  workflow builds his pinned package with our bridge files (`main_bound_8689`, `primes_not_ES_density_zero`); results
  that use it rest on his formalisation, not on this repository.
- **Taken only as hypotheses (a `Prop` argument, never assumed as an axiom):** Schinzel's Hypothesis H as `HypH`
  (in `prop3`); `HypN2Log` (and `HypN2GR`, `HypN2Mont`); `PaleyManySquaresThirdParty`; the sieve-count Props
  `SieveKind1`, `SieveKind2`, `SieveHe`; the (H_e)-type hypotheses `HypHe`, `HypHe3`, `HypEQ`, `HypED`; and, in
  `erdos7/Erdos7/Density.lean`, the literature statements `HoughNielsenStatement`, `BBMSTSquarefreeStatement`,
  `BBMSTLcmStatement`, `DaiLiLiYi45Statement`, `DaiLiLiYiMinModulusStatement`, `MianSiddiqueStatement`. A theorem
  with such a hypothesis says nothing unconditional.
- **Computed, not proved:** e.g. every hard prime < 10¹² has a solution; Erdős #7's lcm ≥ 218,243,025. These live on
  the branch `research-notes` with a label on every claim (Lean, paper, computed, computed-bounded, heuristic; index
  `notes/README.md` there). Search scripts in `scripts/` are guides, not proofs, except where their output is
  regenerated into a Lean file that the kernel checks.

## CI map

| workflow (file) | trigger | builds | audits / checks |
|---|---|---|---|
| `build` (`build.yml`), job `build` | every push except `research-notes`; pull requests; by hand | root package | `#print axioms` of `ErdosStraus.lean` (shown); the eight `Solution.lean` theorems: exactly standard axioms, no sorryAx (8/8) |
| `build` (`build.yml`), job `optimality` | as above | `optimality/` default targets (cached) | `scripts/audit_optimality.sh` (323 lines of `optimality/Audit.lean`) |
| `xi5` (`xi5.yml`) | pushes touching `optimality/Xi5/**`, `scripts/xi5/**`; by hand | `lake build Xi5` | ≥ 5 standard-axiom lines, no sorryAx; certificates regenerate identically (`scripts/xi5/gen.py`, `gen_limit_cert.py` with inputs from `research-notes`) |
| `independent-kernels` (`replay.yml`) | pushes touching the root package; by hand | root package | the eight theorems replayed by `lake comparator` (Lean kernel + nanoda, statement match) and con-ron |
| `trybushnyi` (`trybushnyi.yml`) | pushes touching `external/trybushnyi/**`; by hand | Trybushnyi's pinned archive (SHA-256 checked) + our bridge files | his `compile.sh --lean4checker` |
| `reproducible` (`reproducible.yml`) | weekly; by hand | — | `scripts/check_reproducible.sh`: every generated file regenerates identically |
| `erdos7` (`erdos7.yml`) | pushes touching `erdos7/**`; by hand | `erdos7/` (cached) | `scripts/audit_erdos7.sh` (260 lines of `erdos7/Audit.lean`) |
| `range` (`range.yml`) | pushes touching the range files; by hand | `lake build ErdosStrausRange` | `scripts/audit_range.sh` (every line of `RangeAudit.lean`: standard axioms only) |

Branch protection on `main`: required checks `build` and `optimality` (from push-triggered runs); no force push, no
deletion. The other workflows are path-triggered and not required. `scripts/audit_coverage.py` (stdlib Python, about
2 s) is not yet wired into CI.

## Branches

- `main`: everything CI checks (the Lean packages, scripts, READMEs). Merged by the coordinating chat only.
- `research-notes`: notes and data with labelled claims (Lean / paper / computed / heuristic); **not checked by CI**
  (`build` ignores it). Index: `notes/README.md` there.
- `attic/` (on `main`): retired files, in no build or workflow; `attic/README.md` says why each was retired.
- `delegate/*`: one per brief, branched from `main` (or `research-notes`), merged after review.
