# Erdős Problem 7: odd covering systems

A separate Lean package inside this repository (own `lakefile.toml`, same Lean and Mathlib pin as `optimality/`).
It does not depend on the Erdős–Straus code and the root build does not depend on it.

## The problem (open)

Is there a covering system all of whose moduli are distinct odd integers greater than 1?
That is: finitely many congruences `x ≡ a_i (mod m_i)` with the `m_i` distinct, odd and `> 1`, such that every
integer satisfies at least one of them. Stated as `OddCoveringExists` in `Erdos7/Basic.lean`; **not proved either
way.**

## Headline results (Lean, standard axioms only)

* **`odd_covering_lcm_ge_3797428635`: every odd covering has lcm `≥ 3,797,428,635`** (Briefs 140, 144). The range search `go3` (`SlabRange.lean`) is Brief 123's `go2` with one more leaf
  test: the 120 leaves below that bound that BFF I and II leave open are each excluded by Theorem B (Brief 127's rule
  sets; generated files `SlabLeaves1..20.lean`, `SlabLeafList.lean`, by `scripts/e7_slabrange_gen.py`). 113 leaves
  (6–7 primes) use `slabCheck`; the 7 with 8 primes use `slabCheck2` (`SlabCert2.lean`), which tabulates `ū` once
  per sub-list of the primes (about 45 s of kernel time per leaf, where `slabCheck` ran out of memory).
  All 120 are certified, but the search itself fits one kernel call (5.7 GB) only to 3,797,428,635; 4,583,103,525
  needs it split into subtrees. `odd_covering_lcm_ge_1673196525` (Brief 140) is kept as a corollary.
* **`odd_covering_omega_ge_six`: the lcm of every odd covering has at least six distinct prime factors** (BFF 1987),
  and **`no_odd_covering_smooth13`**: no covering with distinct moduli `> 1` has all moduli `{3,5,7,11,13}`-smooth
  (any exponents). One certificate for a whole family (Brief 133's Theorem C, Brief 141): Theorem B with BFF's
  enlargement and exponent-free weights (Lemma 1: `alphaN_le_bff`, `ratio_hub`, `ratio_other`, `ratio_pair`),
  `Z^∞(λ) = 1 − (65/64)λ + (103/1920)λ²` on `{3,…,13}` (`ZG_base`), transported to any five odd primes
  `p_i ≥ (3,5,7,11,13)_i` by relabelling (`not_covers_five`, `not_covers_of_card_primeFactors_le_five`).
* **`odd_covering_lcm_ge_218243027`: every odd covering has lcm `≥ 218243027`**, one odd step past BFF's frontier:
  **`not_covers_dvd_218243025`** excludes every covering with distinct moduli `> 1` dividing `N₀ = 218,243,025` by
  **Theorem B** (`CongSys.not_covers_slabB`: BFF slab removal + Shearer, Brief 127's `notes/e7/beyond-bff.md`), which
  BFF I and II cannot do. Per-`n` certificate `slabCheck` (`not_covers_of_slabCheck`): enlargement rules as data,
  `α_φ`, `y`, `ū` and the coefficients of `Z(λū)` computed in `ℚ` by the kernel, Bernstein positivity. The range up
  to 3,797,428,635 is certified by Briefs 140 and 144 (above).
* **`odd_covering_lcm_ge_218243025`: every odd covering (distinct moduli `> 1`) has lcm `≥ 218243025`** (BFF 1987
  condition II's computed frontier, certified per n with `gCheck`; supersedes `odd_covering_lcm_ge_6891885`, BFF 1986
  condition I's frontier, and `odd_covering_lcm_gt_100000`).
* `bff2`: Berger–Felzenbaum–Fraenkel's 1987 condition II, `g(w̄, z̄) ≥ 2` for the lcm of any odd covering (labels with
  `3 ∉ {p₂..p₅}`, gap G1 as filled in `notes/e7/bff.md`), with per-n certificates (`gCheck`, `not_covers_lcm_11486475`).
* `Z_divisorsGtOne`: Simpson–Zeilberger's closed form for Z over divisor sets (Touchard form); `not_MSLemma410_n2`.
* `bff1`: Berger–Felzenbaum–Fraenkel's 1986 condition I, `ψ(lcm) ≥ 1` for every covering with distinct moduli
  `> 1` (oddness not needed), with per-`n` certificates.
* `not_MSLemma410`: McNew–Setty's Lemma 4.10 (arXiv:2507.23041), stated for arbitrary finite sets of moduli, is
  false.

This is far below the literature (BFF 1987 condition II excludes every odd lcm below 218,243,025; Mian–Siddique have
lcm > 10000 in Lean); its value is that it is kernel-checked here. Methods and credits: Simpson–Zeilberger 1991,
Hough–Nielsen 2019, Berger–Felzenbaum–Fraenkel 1986 and 1987, Churchhouse. The mathematics is written out in
`notes/e7/` on the branch `research-notes` (overview: `notes/e7/summary.md`).

## Files

All under `Erdos7/`; `Erdos7.lean` imports them all, and `Audit.lean` lists the 207 audited theorems.

| File | What it proves (main names) |
|---|---|
| `Basic.lean` | Definitions: `CongSys`, `Covers`, `Admissible` (distinct moduli, all `> 1`), `OddModuli`, `lcmModuli`, and the open problem `OddCoveringExists`. `covers_of_covers_range` (covering ℤ ⟺ covering `[0, lcm)`); `classical_covers`, `classical_admissible` (Erdős's covering `0(2) 0(3) 1(4) 5(6) 7(12)`, a sanity check with even moduli). |
| `Density.lean` | Density lemma `lcm_le_sum_div` (`L ≤ ∑ L/mᵢ`) and `one_le_sum_inv`; `two_mul_lcm_le_sigma` (`2L ≤ σ(L)` for any covering with distinct moduli `> 1`); `ge_945_of_odd_of_two_mul_le_sigma`; **`odd_covering_lcm_ge_945`**. Literature results stated as `Prop`s with references (`HoughNielsenStatement`, `BBMSTSquarefreeStatement`, `BBMSTLcmStatement`, `DaiLiLiYi45Statement`, `DaiLiLiYiMinModulusStatement`, `MianSiddiqueStatement`), **not proved and not axioms**, and two corollaries taking one as a hypothesis (`three_dvd_lcm_of_houghNielsen`, `exists_not_squarefree_of_BBMST`). |
| `Fibre.lean` | Fibre lemma `fibre_lemma`, `fibre_lemma_sigma` (`p ∤ M`, moduli dividing `pM`: `p·|U| ≤ ∑_{e∣M} c_e(U) ≤ σ(M)`); kernel-checked searches `minU_945_ge_175`, `minU_1575_ge_294`; no covering with all moduli dividing 10395, 12285 or 17325 (`no_covering_dvd_10395`, `no_covering_dvd_12285`, `no_covering_dvd_17325`, `not_lcm_10395_12285_17325`), or `945p`, `1575p` for primes `p ≥ 11` (`no_covering_dvd_945_mul`, `no_covering_dvd_1575_mul`). Oddness not used. |
| `Shearer.lean` | CRT independence, the independence polynomial `Z` of the coprimality graph and its recurrence (`Z_insert`), Shearer's bound (`card_avoid_ge`), and `CongSys.not_covers_of_divisors`: excluding lcm `n` reduces to `Z_{D(n)} > 0` on `[0, 1]`. |
| `ZCert.lean` | Kernel-evaluable certificates for `Z_{D(n)} > 0`: `zpF_spec` (integer coefficients by the recurrence), `evalL_pos_of_hom` (Bernstein-type positivity on `[0, 1]`), `Z_pos_of_zcheck`, `CongSys.not_covers_of_zcheck`; `sigma_le_psig` (divisor-pairing bound on `σ`); `chkOddR_spec`, `not_covers_of_okN`; `zcheck_10395` (cross-check). |
| `ZRange1.lean`–`ZRange4.lean` | `decide +kernel` blocks `chkOddR_…`: every odd `n` in `[945, 25945)`, `[25945, 50945)`, `[50945, 75945)`, `[75945, 100001)` is deficient or has a `zcheck` certificate (5 blocks per file, each under a minute; about 10 minutes in all). |
| `ZBound.lean` | `okN_of_odd_lt` and **`odd_covering_lcm_gt_100000`**. |
| `BFF1.lean` | **`bff1`**: BFF 1986 condition I, `1 ≤ psiN lcm` for every covering with distinct moduli `> 1`; `not_covers_of_psiN_lt`. Our own write-up of BFF's argument in the CRT picture. |
| `BFF1Cert.lean` | Per-`n` certificates for condition I: `psiN_lt_one_of_psiCheck`, `CongSys.not_covers_of_psiCheck` (trial-division factorisation and `ψ(n) < 1` in `ℕ`); `psiCheck_945`, `psiCheck_4729725`, `not_covers_lcm_4729725`. |
| `BFF2Core.lean` | Core lemmas of BFF 1987 (condition II), not yet assembled: forest lemma `forest_union_card` and its Figure 1 instance `fig1_union_card` (edges checked, `fig1_edges`, `fig1_disjoint`); product sets and blocks (`card_filter_restr`, `card_image_restr`, `uI_le` = (★), `card_filter_restr_pair`); block counts `alpha_prod`; slab identities (`y_eq`, `wbar_eq`, `zbar_eq`); `multilinear_le` and `fig1_F_le` (gap G1 on Figure 1). |
| `BFF1Range.lean`, `BFF1RangeCert.lean` | Pruned DFS over factorisations run in the kernel (`go_sound`, `psiN_mul_le`); **`odd_covering_lcm_ge_6891885`**; general `odd_covering_lcm_ge_of_bffRange`. |
| `BFF2.lean` | **`bff2`**: BFF 1987 condition II assembled (CRT slabs, enlargement, block counts, forest lemma, G1). |
| `BFF2Cert.lean`, `BFF2Range.lean`, `BFF2RangeCert.lean` | `gCheck` and `exclII_of_gCheck`; `not_covers_lcm_11486475`; the range search `go2_sound`; **`odd_covering_lcm_ge_218243025`**. |
| `ShearerG.lean` | Shearer for an abstract dependency graph with `P(A) ≤ q` (counting form): `ZG_insert`, `ZG_pos_of_path`, **`shearerG`**, `exists_avoid_of_path`. |
| `SlabZ.lean` | `Z` of the index-set graph (`VS U`, disjointness): `ZG_clique`, `ZG_VS_split` (recursion on one prime), the kernel recursion `zP` over `ℚ` and `evalQ_zP`. |
| `SlabB.lean` | **Theorem B**, `CongSys.not_covers_slabB`: any enlargement `φ` (`φ m ∣ m`), `α_φ` (`alphaN`), `y_p > 0`, `ū_I ≥ α_φ(I)/∏ y`, `Z(λū) > 0` on `[0, 1]` ⇒ no covering with distinct moduli `> 1` dividing `N`. |
| `Families.lean` | Theorem C for five primes: **`not_covers_five`**, **`odd_covering_omega_ge_six`**, **`no_odd_covering_smooth13`**. |
| `SlabCert.lean`, `SlabN0.lean` | `slabCheck` and **`not_covers_of_slabCheck`**; at `N₀`: `zP_N0` (Brief 127's cubic), **`not_covers_dvd_218243025`**, **`odd_covering_lcm_ge_218243027`**. |
| `SlabCert2.lean` | `slabCheck2` (`ū` tabulated per sub-list, `uLk`, checked against `uOf`) and **`not_covers_of_slabCheck2`**, `slabGood_of_check2` (Brief 144). |
| `SlabRange.lean`, `SlabLeaves*.lean`, `SlabLeafList.lean`, `SlabRangeCert.lean` | `SlabGood`, `dropT`, `dropL`; the range search `go3` and `go3_sound`; 120 Theorem B leaf certificates (`slabGood_slabLeaves`); `slabRange_3797428635` and **`odd_covering_lcm_ge_3797428635`** (corollary `odd_covering_lcm_ge_1673196525`). |
| `SZDiv.lean`, `SZN2.lean` | **`Z_divisorsGtOne`** (SZ closed form, divisor side), `cTZ_eq_compBell_all`; `Z_Dn2` and **`not_MSLemma410_n2`** (Brief 101's original counterexample D(80) ∪ D(n₂)). |
| `SZForm.lean` | Product formula `Z_union_coprime` (`Z_{A∪B} = Z_A·Z_B` for coprime blocks); cliques `Z_clique`, `Z_clique_expand`; `MSLemma410` (McNew–Setty's Lemma 4.10 for sets), the refutation scheme `not_MSLemma410_of`, `cover80`, `Z_D80`, and **`not_MSLemma410`** (with the clique `B₃` of 136 moduli). |
| `SZClosed.lean` | The prime-set side of the Simpson–Zeilberger closed form: Touchard values `cT`, the recursion `GP_insert`, and `cTZ_eq_compBell` (complementary Bell numbers, `k ≤ 12`). The divisor side, hence the closed form itself, is **not** done. |

No `sorry`, no `native_decide`, standard axioms only (checked by the audit below).

## Checking

```
cd erdos7 && lake exe cache get && lake build   # about 10 minutes on two cores, mostly ZRange1–4
bash scripts/audit_erdos7.sh                    # from the repo root, after the build:
                                                # standard axioms only, no sorryAx, for all of Audit.lean
```

CI: `.github/workflows/erdos7.yml` (workflow `erdos7`; runs on changes to `erdos7/` or the audit script, about
8 minutes with the cache).
