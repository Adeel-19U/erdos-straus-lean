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

The problem itself is not settled. Status: **open**.

## Checking

```
cd erdos7 && lake exe cache get && lake build
bash scripts/audit_erdos7.sh   # from the repo root: standard axioms only, no sorry
```

CI: `.github/workflows/erdos7.yml` (runs only on changes to `erdos7/`).
