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

Nothing about the problem itself is proved yet. Status: **open**.

## Checking

```
cd erdos7 && lake exe cache get && lake build
bash scripts/audit_erdos7.sh   # from the repo root: standard axioms only, no sorry
```

CI: `.github/workflows/erdos7.yml` (runs only on changes to `erdos7/`).
