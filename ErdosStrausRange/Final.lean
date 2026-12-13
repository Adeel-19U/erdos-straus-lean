module

public import ErdosStrausRange.Complete
public import ErdosStrausRange.C42

@[expose] public section

/-!
# Erdős–Straus for every n < 10¹⁰, checked by the kernel (Brief 128)

`rangeOK42 : RangeOK R1T 258` is the end of the chain of 43 chunk files `C0`–`C42` (each `goK … = true` by
`decide +kernel`, no `native_decide`), and `ES_lt_of_range` turns it into ES n for every 2 ≤ n < 258·M1 =
10,010,080,080.
-/

/-- ES n for every 2 ≤ n < 10,010,080,080 = 258 · 38,798,760. -/
theorem ES_lt_10010080080 (n : Nat) (h2 : 2 ≤ n) (hn : n < 10010080080) : ES n :=
  ES_lt_of_range rangeOK42 n h2 (by simp only [M1]; omega)

/-- **ES n for every 2 ≤ n < 10¹⁰** (kernel-checked). -/
theorem ES_lt_1e10 (n : Nat) (h2 : 2 ≤ n) (hn : n < 10 ^ 10) : ES n :=
  ES_lt_10010080080 n h2 (by omega)

/-- **Erdős–Straus below 10¹⁰**, in the form of formal-conjectures' `erdos_242`: for every 2 < n < 10¹⁰ there are
natural numbers 1 ≤ x < y < z with 4/n = 1/x + 1/y + 1/z. -/
theorem erdos_242_lt_1e10 (n : Nat) (hn : 2 < n) (hN : n < 10 ^ 10) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z :=
  (ES_iff_distinct_rat hn).mp (ES_lt_1e10 n (by omega) hN)
