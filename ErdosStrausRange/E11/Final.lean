module

public import ErdosStrausRange.E11.U103

@[expose] public section

/-!
# Erdős–Straus for every n < 2·10¹⁰, checked by the kernel (Brief 142)

`rangeEOK103 : RangeOKU R2S 516` is the end of the chain of 104 chunk files `U0`–`U103` (each `goU … = true` by
`decide +kernel`, no `native_decide`), and `ES_lt_of_rangeU` (with `R2S_compl`, the completeness of the open
classes mod `M2`) turns it into ES n for every 2 ≤ n < 516·M1 = 20,020,160,160.
-/

/-- ES n for every 2 ≤ n < 20,020,160,160 = 516 · 38,798,760. -/
theorem ES_lt_20020160160 (n : Nat) (h2 : 2 ≤ n) (hn : n < 20020160160) : ES n :=
  ES_lt_of_rangeU R2S_compl R2S_len rangeEOK103 n h2 (by simp only [M1]; omega)

/-- **ES n for every 2 ≤ n < 2·10¹⁰** (kernel-checked). -/
theorem ES_lt_2e10 (n : Nat) (h2 : 2 ≤ n) (hn : n < 2 * 10 ^ 10) : ES n :=
  ES_lt_20020160160 n h2 (by omega)

/-- **Erdős–Straus below 2·10¹⁰**, in the form of formal-conjectures' `erdos_242`: for every 2 < n < 2·10¹⁰ there
are natural numbers 1 ≤ x < y < z with 4/n = 1/x + 1/y + 1/z. -/
theorem erdos_242_lt_2e10 (n : Nat) (hn : 2 < n) (hN : n < 2 * 10 ^ 10) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z :=
  (ES_iff_distinct_rat hn).mp (ES_lt_2e10 n (by omega) hN)
