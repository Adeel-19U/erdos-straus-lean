module

public import ErdosStraus.Salez4.Base

@[expose] public section

noncomputable def salez4L0C0P : List Nat := [
  1, 121, 169, 289, 361, 529]
noncomputable def salez4L0C0G : List (List Nat) := [
  [nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 45074, nat_lit 15, nat_lit 46139417, nat_lit 179, nat_lit 15, nat_lit 22546],
  [nat_lit 179, nat_lit 15, nat_lit 22546, nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 21286929, nat_lit 45074, nat_lit 15, nat_lit 25188465],
  [nat_lit 15, nat_lit 22546, nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 4329553, nat_lit 135250, nat_lit 45074, nat_lit 15, nat_lit 46139417, nat_lit 179],
  [nat_lit 15, nat_lit 25188465, nat_lit 179, nat_lit 15, nat_lit 22546, nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 4329553, nat_lit 135250, nat_lit 45074],
  [nat_lit 15, nat_lit 315410, nat_lit 15, nat_lit 45074, nat_lit 15, nat_lit 4262113, nat_lit 179, nat_lit 15, nat_lit 22546, nat_lit 15, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 315410, nat_lit 135250, nat_lit 45074, nat_lit 15, nat_lit 4262113, nat_lit 179, nat_lit 15, nat_lit 22546]]
theorem salez4L0C0_ok : levelOK 840 11 salez4ListedT salez4Q false salez4L0C0P [] salez4L0C0G = true := by
  decide +kernel
noncomputable def salez4L0C0O : List Nat := [
  nat_lit 1, nat_lit 841, nat_lit 1681, nat_lit 2521, nat_lit 3361, nat_lit 5041, nat_lit 7561, nat_lit 961, nat_lit 2641, nat_lit 3481, nat_lit 4321, nat_lit 5161,
  nat_lit 7681, nat_lit 169, nat_lit 1849, nat_lit 2689, nat_lit 3529, nat_lit 6889, nat_lit 289, nat_lit 2809, nat_lit 4489, nat_lit 5329, nat_lit 6169, nat_lit 361,
  nat_lit 2041, nat_lit 3721, nat_lit 6241, nat_lit 7921, nat_lit 8761, nat_lit 529, nat_lit 1369, nat_lit 2209, nat_lit 5569, nat_lit 8089]
theorem salez4L0C0_open : opens 840 salez4L0C0P salez4L0C0G = salez4L0C0O := by
  decide +kernel

noncomputable def salez4L1C0S : List Nat := [
  nat_lit 1, nat_lit 7561, nat_lit 5041, nat_lit 0, nat_lit 0, nat_lit 841, nat_lit 2521, nat_lit 7801, nat_lit 5281, nat_lit 3601, nat_lit 1081, nat_lit 0,
  nat_lit 6121, nat_lit 6217, nat_lit 3697, nat_lit 2017, nat_lit 8737, nat_lit 4537, nat_lit 577, nat_lit 2257, nat_lit 8977, nat_lit 7297, nat_lit 4777, nat_lit 7681,
  nat_lit 0, nat_lit 3481, nat_lit 5161, nat_lit 2641, nat_lit 961, nat_lit 6337, nat_lit 4657, nat_lit 2137, nat_lit 7177, nat_lit 8857]
noncomputable def salez4L1C0P : List Nat := [
  1, 841, 1681, 2521, 3361, 5041, 7561, 961, 2641, 3481, 4321, 5161,
  7681, 169, 1849, 2689, 3529, 6889, 289, 2809, 4489, 5329, 6169, 361,
  2041, 3721, 6241, 7921, 8761, 529, 1369, 2209, 5569, 8089]
noncomputable def salez4L1C0G : List (List Nat) := [
  [nat_lit 16, nat_lit 8415249, nat_lit 163582041, nat_lit 163581977, nat_lit 599789721, nat_lit 48, nat_lit 144, nat_lit 26642, nat_lit 112, nat_lit 211, nat_lit 128, nat_lit 599789609, nat_lit 32],
  [nat_lit 112, nat_lit 26642, nat_lit 80, nat_lit 211, nat_lit 96, nat_lit 4509905, nat_lit 48, nat_lit 64, nat_lit 8415249, nat_lit 163582041, nat_lit 163581977, nat_lit 46163991, nat_lit 16],
  [nat_lit 80, nat_lit 64, nat_lit 8415249, nat_lit 163582041, nat_lit 163581977, nat_lit 2050066, nat_lit 96, nat_lit 16, nat_lit 26642, nat_lit 48, nat_lit 211, nat_lit 32, nat_lit 0],
  [nat_lit 56602156469, nat_lit 2050098, nat_lit 26642, nat_lit 0, nat_lit 211, nat_lit 230689194, nat_lit 0, nat_lit 599787817, nat_lit 599787593, nat_lit 8415249, nat_lit 163582041, nat_lit 163581977, nat_lit 0],
  [nat_lit 0, nat_lit 0, nat_lit 599787673, nat_lit 8415249, nat_lit 163582041, nat_lit 163581977, nat_lit 46139610, nat_lit 113270197, nat_lit 15, nat_lit 26642, nat_lit 599791689, nat_lit 211, nat_lit 2928658],
  [nat_lit 32, nat_lit 133298, nat_lit 144, nat_lit 128, nat_lit 8415249, nat_lit 1464354, nat_lit 163581977, nat_lit 46163994, nat_lit 160, nat_lit 48, nat_lit 26642, nat_lit 16, nat_lit 211],
  [nat_lit 163582041, nat_lit 1464370, nat_lit 46164023, nat_lit 176, nat_lit 64, nat_lit 26642, nat_lit 32, nat_lit 211, nat_lit 48, nat_lit 15, nat_lit 160, nat_lit 16, nat_lit 8415249],
  [nat_lit 48, nat_lit 144, nat_lit 26642, nat_lit 112, nat_lit 211, nat_lit 128, nat_lit 931858, nat_lit 32, nat_lit 16, nat_lit 8415249, nat_lit 163582041, nat_lit 186418, nat_lit 46164023],
  [nat_lit 599789721, nat_lit 128, nat_lit 16, nat_lit 26642, nat_lit 80, nat_lit 211, nat_lit 64, nat_lit 931858, nat_lit 112, nat_lit 96, nat_lit 8415249, nat_lit 163582041, nat_lit 186418],
  [nat_lit 48, nat_lit 931858, nat_lit 96, nat_lit 80, nat_lit 8415249, nat_lit 163582041, nat_lit 186418, nat_lit 46163991, nat_lit 112, nat_lit 32, nat_lit 26642, nat_lit 64, nat_lit 211],
  [nat_lit 186418, nat_lit 599797785, nat_lit 192, nat_lit 80, nat_lit 26642, nat_lit 48, nat_lit 211, nat_lit 64, nat_lit 931858, nat_lit 16, nat_lit 32, nat_lit 8415249, nat_lit 163582041],
  [nat_lit 211, nat_lit 230689194, nat_lit 931858, nat_lit 599787817, nat_lit 599787593, nat_lit 8415249, nat_lit 163582041, nat_lit 186418, nat_lit 15, nat_lit 0, nat_lit 599791673, nat_lit 26642, nat_lit 292978],
  [nat_lit 8415249, nat_lit 1464354, nat_lit 186418, nat_lit 46163994, nat_lit 32, nat_lit 128, nat_lit 26642, nat_lit 96, nat_lit 211, nat_lit 112, nat_lit 931858, nat_lit 16, nat_lit 80],
  [nat_lit 211, nat_lit 64, nat_lit 25298961, nat_lit 112, nat_lit 96, nat_lit 8415249, nat_lit 53330, nat_lit 4247633, nat_lit 133138, nat_lit 128, nat_lit 16, nat_lit 26642, nat_lit 80],
  [nat_lit 64, nat_lit 211, nat_lit 80, nat_lit 25298961, nat_lit 32, nat_lit 48, nat_lit 8415249, nat_lit 53330, nat_lit 4247633, nat_lit 133138, nat_lit 16, nat_lit 96, nat_lit 26642],
  [nat_lit 8415249, nat_lit 53330, nat_lit 4247633, nat_lit 133138, nat_lit 192, nat_lit 80, nat_lit 26642, nat_lit 48, nat_lit 211, nat_lit 64, nat_lit 25298961, nat_lit 16, nat_lit 32],
  [nat_lit 26642, nat_lit 112, nat_lit 211, nat_lit 128, nat_lit 25298961, nat_lit 32, nat_lit 16, nat_lit 8415249, nat_lit 53330, nat_lit 4247633, nat_lit 133138, nat_lit 48, nat_lit 144],
  [nat_lit 112, nat_lit 32, nat_lit 26642, nat_lit 64, nat_lit 211, nat_lit 48, nat_lit 25298961, nat_lit 96, nat_lit 80, nat_lit 8415249, nat_lit 53330, nat_lit 4247633, nat_lit 133138],
  [nat_lit 64, nat_lit 211, nat_lit 80, nat_lit 25298961, nat_lit 32, nat_lit 48, nat_lit 8415249, nat_lit 53330, nat_lit 4247633, nat_lit 133138, nat_lit 16, nat_lit 96, nat_lit 26642],
  [nat_lit 64, nat_lit 8415249, nat_lit 53330, nat_lit 4247633, nat_lit 133138, nat_lit 16, nat_lit 112, nat_lit 26642, nat_lit 80, nat_lit 211, nat_lit 96, nat_lit 25298961, nat_lit 48],
  [nat_lit 64, nat_lit 48, nat_lit 8415249, nat_lit 53330, nat_lit 4247633, nat_lit 133138, nat_lit 80, nat_lit 176, nat_lit 26642, nat_lit 32, nat_lit 211, nat_lit 16, nat_lit 25298961],
  [nat_lit 64, nat_lit 160, nat_lit 26642, nat_lit 16, nat_lit 211, nat_lit 144, nat_lit 25298961, nat_lit 48, nat_lit 32, nat_lit 8415249, nat_lit 53330, nat_lit 4247633, nat_lit 133138],
  [nat_lit 25298961, nat_lit 128, nat_lit 112, nat_lit 8415249, nat_lit 53330, nat_lit 4247633, nat_lit 133138, nat_lit 144, nat_lit 32, nat_lit 26642, nat_lit 96, nat_lit 211, nat_lit 16],
  [nat_lit 112, nat_lit 599791734, nat_lit 16, nat_lit 80, nat_lit 8415249, nat_lit 186402, nat_lit 163581977, nat_lit 599797785, nat_lit 32, nat_lit 128, nat_lit 26642, nat_lit 96, nat_lit 211],
  [nat_lit 211, nat_lit 2928658, nat_lit 0, nat_lit 599788198, nat_lit 599787673, nat_lit 8415249, nat_lit 186402, nat_lit 163581977, nat_lit 1908420633, nat_lit 0, nat_lit 8681585, nat_lit 26642, nat_lit 599791689],
  [nat_lit 48, nat_lit 211, nat_lit 32, nat_lit 133298, nat_lit 80, nat_lit 64, nat_lit 8415249, nat_lit 186402, nat_lit 163581977, nat_lit 1908420633, nat_lit 96, nat_lit 16, nat_lit 26642],
  [nat_lit 80, nat_lit 8415249, nat_lit 186402, nat_lit 1464370, nat_lit 1908420633, nat_lit 112, nat_lit 32, nat_lit 26642, nat_lit 64, nat_lit 211, nat_lit 48, nat_lit 599828506, nat_lit 96],
  [nat_lit 16, nat_lit 32, nat_lit 8415249, nat_lit 186402, nat_lit 163581977, nat_lit 599789721, nat_lit 192, nat_lit 80, nat_lit 26642, nat_lit 48, nat_lit 211, nat_lit 64, nat_lit 599789609],
  [nat_lit 176, nat_lit 64, nat_lit 26642, nat_lit 32, nat_lit 211, nat_lit 48, nat_lit 599797865, nat_lit 160, nat_lit 16, nat_lit 8415249, nat_lit 186402, nat_lit 163581977, nat_lit 2928754],
  [nat_lit 32, nat_lit 26642, nat_lit 96, nat_lit 211, nat_lit 16, nat_lit 25298961, nat_lit 128, nat_lit 112, nat_lit 8415249, nat_lit 53330, nat_lit 4247633, nat_lit 133138, nat_lit 144],
  [nat_lit 112, nat_lit 96, nat_lit 8415249, nat_lit 53330, nat_lit 4247633, nat_lit 133138, nat_lit 128, nat_lit 16, nat_lit 26642, nat_lit 80, nat_lit 211, nat_lit 64, nat_lit 25298961],
  [nat_lit 16, nat_lit 96, nat_lit 26642, nat_lit 64, nat_lit 211, nat_lit 80, nat_lit 25298961, nat_lit 32, nat_lit 48, nat_lit 8415249, nat_lit 53330, nat_lit 4247633, nat_lit 133138],
  [nat_lit 4247633, nat_lit 133138, nat_lit 48, nat_lit 144, nat_lit 26642, nat_lit 112, nat_lit 211, nat_lit 128, nat_lit 25298961, nat_lit 32, nat_lit 16, nat_lit 8415249, nat_lit 53330],
  [nat_lit 16, nat_lit 211, nat_lit 144, nat_lit 25298961, nat_lit 48, nat_lit 32, nat_lit 8415249, nat_lit 53330, nat_lit 4247633, nat_lit 133138, nat_lit 64, nat_lit 160, nat_lit 26642]]
theorem salez4L1C0_ok : levelOK 9240 13 salez4ListedT salez4Q true salez4L1C0P salez4L1C0S salez4L1C0G = true := by
  decide +kernel
noncomputable def salez4L1C0O : List Nat := [
  nat_lit 77281, nat_lit 90721, nat_lit 79081]
theorem salez4L1C0_open : opens 9240 salez4L1C0P salez4L1C0G = salez4L1C0O := by
  decide +kernel

noncomputable def salez4SC0P : List Nat := [
  77281, 90721, 79081]
noncomputable def salez4SC0G : List (List Nat) := [
  [nat_lit 46139546, nat_lit 4419729, nat_lit 5398116393],
  [nat_lit 4300977, nat_lit 163581994],
  [nat_lit 26770, nat_lit 264245462, nat_lit 264294422]]
theorem salez4SC0_ok : splitOK 120120 salez4Q salez4SC0P salez4SC0G = true := by
  decide +kernel

