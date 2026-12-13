# Erdős Problem 7: odd covering systems

A separate Lean package inside this repository (own `lakefile.toml`, same Lean and Mathlib pin as `optimality/`).
It does not depend on the Erdős–Straus code and the root build does not depend on it.

## The problem (open)

Is there a covering system all of whose moduli are distinct odd integers greater than 1?
That is: finitely many congruences `x ≡ a_i (mod m_i)` with the `m_i` distinct, odd and `> 1`, such that every
integer satisfies at least one of them.

## What is here

`Erdos7/Basic.lean`:

- `CongSys`, `Covers`, `Admissible` (distinct moduli, all `> 1`), `OddModuli`, `lcmModuli`.
- `OddCoveringExists : Prop`: the open problem, stated, **not** proved either way.
- `covers_of_covers_range`: a system covers ℤ if it covers `0 ≤ x < lcm` of its moduli.
- `classical`: Erdős's covering `0 mod 2, 0 mod 3, 1 mod 4, 5 mod 6, 7 mod 12`, with
  `classical_covers` and `classical_admissible` (a sanity check that the definitions are right; it uses even moduli).

`Erdos7/Density.lean` (own proofs, nothing ported):

- `lcm_le_sum_div`: density lemma, `L ≤ ∑ᵢ L / mᵢ` for any covering with lcm `L` (and `one_le_sum_inv`: `1 ≤ ∑ 1/mᵢ`).
- `two_mul_lcm_le_sigma`: a covering with distinct moduli `> 1` has `2 L ≤ σ(L)`.
- `ge_945_of_odd_of_two_mul_le_sigma`: no odd `L < 945` has `2 L ≤ σ(L)` (`decide +kernel`, a few seconds).
- `odd_covering_lcm_ge_945`: **every odd covering has lcm ≥ 945.** (Mian–Siddique's `centurion` already has
  lcm > 10000 in Lean; this is our own foundation for going further.)
- Literature results as `Prop`s with references (Hough–Nielsen, BBMST square-free and Thm 1.4, Dai–Li–Li–Yi
  45 ∣ lcm and min modulus ≤ 9, Mian–Siddique), **not proved and not axioms**, plus two corollaries that take a
  statement as a hypothesis.

`Erdos7/Fibre.lean` (own proofs, Brief 99; maths in `notes/e7/fibre.md` on `research-notes`):

- `fibre_lemma`: **fibre lemma.** `p` prime, `p ∤ M`, a covering with distinct moduli `> 1` all dividing `p M`,
  `U` = residues mod `M` uncovered by the moduli dividing `M`: `p·|U| ≤ ∑_{e∣M} c_e(U)`; `fibre_lemma_sigma`: `≤ σ(M)`.
- `minU_945_ge_175`, `minU_1575_ge_294`: every choice of one class per divisor `> 1` of 945 (resp. 1575) leaves
  ≥ 175 (resp. ≥ 294) residues uncovered. Kernel-checked search (`check`, `check_sound`): pruning bound
  "each remaining modulus removes at most its largest class count", counts done on one period of the classes
  fixed so far, classes normalised by translation. `check_945` ≈ 4 s, `check_1575` < 1 s; no `native_decide`.
- `no_covering_dvd_10395`, `…_12285`, `…_17325`, `not_lcm_10395_12285_17325`: **no covering with distinct moduli
  `> 1` has lcm (or all moduli dividing) 10395, 12285 or 17325.** More generally `no_covering_dvd_945_mul` /
  `no_covering_dvd_1575_mul`: the same for `945 p` and `1575 p`, every prime `p ≥ 11` (e.g. 20475, 26775).
  Oddness is not used.

`Erdos7/Shearer.lean` (Brief 102): CRT independence, the independence polynomial `Z` of the coprimality graph and its
recurrence, Shearer's bound, and `CongSys.not_covers_of_divisors`: excluding lcm `n` reduces to `Z_{D(n)} > 0` on
`[0, 1]` (`D(n)` = divisors `> 1`). Method: Simpson–Zeilberger 1991, Hough–Nielsen 2019.

`Erdos7/ZCert.lean`, `ZRange1`–`ZRange4`, `ZBound.lean` (Brief 104):

- `zpF_spec`: `Z id W t = ∑ c_k (t/n)^k` with integer `c_k` computed by the recurrence (kernel-evaluable).
- `evalL_pos_of_hom`: Bernstein-type certificate (`∑ q_i y^i (1+y)^{K-i}` has positive head and nonnegative
  coefficients, and `q(1) > 0`) ⇒ `q > 0` on `[0, 1]`.
- `Z_pos_of_zcheck`, `CongSys.not_covers_of_zcheck`: the per-`n` certificate; `zcheck_10395` (cross-check).
- `sigma_le_psig`: `σ(n) ≤ ∑_{e ≤ r, e ∣ n} (e + n/e)` for `n < (r+1)²`.
- **`odd_covering_lcm_gt_100000`: every odd covering (distinct moduli `> 1`) has lcm `> 100000`.** Each odd
  `n ∈ [945, 10⁵)` is deficient by `√`-pairing or has a `zcheck` certificate (210 such `n`); 20 `decide +kernel`
  blocks of ≤ 2500 odd numbers, each under a minute; the four range files take about 10 minutes in all.

This is far below the literature (BFF 1987 condition II excludes every odd lcm below 218,243,025; Mian–Siddique have
lcm > 10000 in Lean); its value is that it is kernel-checked here. The problem itself is not settled. Status: **open**.

## Checking

```
cd erdos7 && lake exe cache get && lake build
bash scripts/audit_erdos7.sh   # from the repo root: standard axioms only, no sorry
```

CI: `.github/workflows/erdos7.yml` (runs only on changes to `erdos7/`).
