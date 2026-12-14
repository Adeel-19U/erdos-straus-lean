module

public import ErdosStrausRange.E11.Final

@[expose] public section

/-!
# The older range headlines, as corollaries of `ES_lt_2e10` (Brief 149)

Main once had three kernel-checked ranges: n < 10⁷ (Brief 128, first run, lib `ErdosStrausRange7`), n < 10¹⁰ (Brief
128, second run, the chunk chain `C0`–`C42`) and n < 2·10¹⁰ (Brief 142, `ErdosStrausRange/E11/`). The last implies the
other two, so the first two chains are retired to `attic/` and their headline theorems are kept here, with the same
names and statements, as one-line corollaries of `ES_lt_2e10`.
-/

/-- ES n for every 2 ≤ n < 10,010,080,080 = 258 · 38,798,760. -/
theorem ES_lt_10010080080 (n : Nat) (h2 : 2 ≤ n) (hn : n < 10010080080) : ES n :=
  ES_lt_2e10 n h2 (by omega)

/-- **ES n for every 2 ≤ n < 10¹⁰** (kernel-checked). -/
theorem ES_lt_1e10 (n : Nat) (h2 : 2 ≤ n) (hn : n < 10 ^ 10) : ES n :=
  ES_lt_2e10 n h2 (by omega)

/-- **Erdős–Straus below 10¹⁰**, in the form of formal-conjectures' `erdos_242`: for every 2 < n < 10¹⁰ there are
natural numbers 1 ≤ x < y < z with 4/n = 1/x + 1/y + 1/z. -/
theorem erdos_242_lt_1e10 (n : Nat) (hn : 2 < n) (hN : n < 10 ^ 10) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z :=
  erdos_242_lt_2e10 n hn (by omega)

/-- **`ES n` for every `2 ≤ n < 10000000`**, checked by the kernel (no `native_decide`). -/
theorem ES_lt_1e7 : ∀ n, 2 ≤ n → n < 10000000 → ES n :=
  fun n h2 hn => ES_lt_2e10 n h2 (by omega)

/-- The same range in formal-conjectures' form: distinct `1 ≤ x < y < z` and rationals. -/
theorem erdos_242_lt_1e7 (n : Nat) (hn : 2 < n) (hN : n < 10000000) :
    ∃ x y z : Nat, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : Rat) = 1 / x + 1 / y + 1 / z :=
  erdos_242_lt_2e10 n hn (by omega)
