module

public import ErdosStraus.Salez6.Base

@[expose] public section

noncomputable def salez6L3C51S : List Nat := [
  nat_lit 1126897, nat_lit 1967737, nat_lit 886657, nat_lit 45817, nat_lit 692617, nat_lit 812737, nat_lit 1653577, nat_lit 572497, nat_lit 1773697, nat_lit 1533457, nat_lit 452377, nat_lit 1413337]
noncomputable def salez6L3C51P : List Nat := [
  1181569, 1301689, 1782169, 2022409, 229849, 710329, 830449, 1310929, 1551169, 1671289, 1911529, 2031649]
noncomputable def salez6L3C51G : List (List Nat) := [
  [nat_lit 256, nat_lit 2490402, nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 240, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 64, nat_lit 32375026, nat_lit 96, nat_lit 6528350421193, nat_lit 32, nat_lit 80, nat_lit 48],
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 80, nat_lit 32375026, nat_lit 48, nat_lit 137445638449, nat_lit 112, nat_lit 64, nat_lit 96, nat_lit 160, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 128, nat_lit 144, nat_lit 6684978],
  [nat_lit 224, nat_lit 42336418, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 48, nat_lit 32375026, nat_lit 80, nat_lit 6528350421193, nat_lit 16, nat_lit 64, nat_lit 32, nat_lit 240, nat_lit 2490402, nat_lit 2490418, nat_lit 96, nat_lit 307, nat_lit 14942226, nat_lit 208],
  [nat_lit 96, nat_lit 16, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 144, nat_lit 32375026, nat_lit 176, nat_lit 6528350421193, nat_lit 112, nat_lit 160, nat_lit 128, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 192, nat_lit 307, nat_lit 14942226],
  [nat_lit 112, nat_lit 1168335699985, nat_lit 32, nat_lit 137565962449, nat_lit 144, nat_lit 16, nat_lit 128, nat_lit 192, nat_lit 2490402, nat_lit 2490418, nat_lit 48, nat_lit 307, nat_lit 14942226, nat_lit 160, nat_lit 176, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129],
  [nat_lit 343612325905, nat_lit 6528350421129, nat_lit 160, nat_lit 1168335699985, nat_lit 192, nat_lit 6528350421193, nat_lit 128, nat_lit 176, nat_lit 144, nat_lit 48, nat_lit 2490402, nat_lit 2490418, nat_lit 208, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 32, nat_lit 6528350421033, nat_lit 4980754],
  [nat_lit 256, nat_lit 2490402, nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 240, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 64, nat_lit 64749842, nat_lit 96, nat_lit 137445638449, nat_lit 32, nat_lit 80, nat_lit 48],
  [nat_lit 160, nat_lit 128, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 192, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 16, nat_lit 42336418, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 144, nat_lit 1168335699985, nat_lit 176, nat_lit 6528350421193, nat_lit 112],
  [nat_lit 64, nat_lit 16, nat_lit 48, nat_lit 112, nat_lit 2490402, nat_lit 2490418, nat_lit 272, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 96, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 32, nat_lit 1168335699985, nat_lit 256, nat_lit 6528350421193],
  [nat_lit 64, nat_lit 80, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 16, nat_lit 1168335699985, nat_lit 240, nat_lit 6528350421193, nat_lit 48, nat_lit 224, nat_lit 32, nat_lit 96, nat_lit 2490402, nat_lit 2490418, nat_lit 256, nat_lit 307, nat_lit 14942226],
  [nat_lit 14942226, nat_lit 144, nat_lit 160, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 96, nat_lit 1168335699985, nat_lit 16, nat_lit 206200766625, nat_lit 128, nat_lit 80, nat_lit 112, nat_lit 176, nat_lit 2490402, nat_lit 2490418, nat_lit 32, nat_lit 307],
  [nat_lit 80, nat_lit 6528350421193, nat_lit 16, nat_lit 64, nat_lit 32, nat_lit 240, nat_lit 2490402, nat_lit 2490418, nat_lit 96, nat_lit 307, nat_lit 14942226, nat_lit 208, nat_lit 224, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 48, nat_lit 4981010]]
theorem salez6L3C51_ok : levelOK 2042040 19 salez6ListedT salez6Q true salez6L3C51P salez6L3C51S salez6L3C51G = true := by
  decide +kernel
noncomputable def salez6L3C51O : List Nat := ([] : List Nat)
theorem salez6L3C51_open : opens 2042040 salez6L3C51P salez6L3C51G = salez6L3C51O := by
  decide +kernel

theorem salez6L3C51_cov3 : Covers 2042040 38798760 salez6Side
    salez6L3C51P
    salez6L3C51O :=
  (levelOK_covers_of (by decide) (by decide) (fun _ hs _ => hs) salez6L3C51_ok salez6L3C51_open)

