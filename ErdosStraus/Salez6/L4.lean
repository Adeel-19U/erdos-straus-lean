module

public import ErdosStraus.Salez6.Base

@[expose] public section

noncomputable def salez6SC12P : List Nat := [
  11788921, 23727001, 35665081]
noncomputable def salez6SC12G : List (List Nat) := [
  [nat_lit 11751030653206, nat_lit 6528351469590, nat_lit 4980882],
  [nat_lit 6528351469590, nat_lit 4980882, nat_lit 11751030653206],
  [nat_lit 4980882, nat_lit 11751030653206, nat_lit 6528351469590]]
theorem salez6SC12_ok : splitOK 38798760 salez6Q salez6SC12P salez6SC12G = true := by
  decide +kernel

noncomputable def salez6L3C40S : List Nat := [
  nat_lit 1046761, nat_lit 1166881, nat_lit 2007721, nat_lit 473881, nat_lit 1434841, nat_lit 353761, nat_lit 1675081, nat_lit 1795201, nat_lit 594001, nat_lit 1554961, nat_lit 714121, nat_lit 1360921,
  nat_lit 1481041, nat_lit 279841, nat_lit 1240801, nat_lit 399961, nat_lit 159721, nat_lit 1120681, nat_lit 39601, nat_lit 1397881, nat_lit 557041, nat_lit 316801, nat_lit 1277761, nat_lit 196681,
  nat_lit 1518001, nat_lit 1638121, nat_lit 436921, nat_lit 510841, nat_lit 1832161, nat_lit 1952281, nat_lit 751081]
noncomputable def salez6L3C40P : List Nat := [
  978121, 1458601, 1578721, 63361, 303601, 423721, 663961, 1144441, 1264561, 1745041, 1985281, 192721,
  673201, 793321, 1273801, 1514041, 1634161, 1874401, 1994521, 331321, 571561, 691681, 931921, 1052041,
  1292281, 1772761, 1892881, 109561, 349801, 830281, 950401]
noncomputable def salez6L3C40G : List (List Nat) := [
  [nat_lit 64, nat_lit 128, nat_lit 2490402, nat_lit 2490418, nat_lit 288, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 112, nat_lit 2405181817142, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 48, nat_lit 1168335699985, nat_lit 16, nat_lit 27419071873113, nat_lit 80, nat_lit 32],
  [nat_lit 64, nat_lit 112, nat_lit 80, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 144, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 32, nat_lit 2405181817142, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 96, nat_lit 1168335699985, nat_lit 128, nat_lit 27419071873113],
  [nat_lit 160, nat_lit 176, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 15, nat_lit 112, nat_lit 1168335699985, nat_lit 32, nat_lit 137445638449, nat_lit 144, nat_lit 16, nat_lit 128, nat_lit 192, nat_lit 2490402, nat_lit 2490418, nat_lit 48, nat_lit 307, nat_lit 14942226],
  [nat_lit 14942226, nat_lit 128, nat_lit 144, nat_lit 87163090, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 80, nat_lit 1168335699985, nat_lit 48, nat_lit 27419071873113, nat_lit 112, nat_lit 64, nat_lit 96, nat_lit 160, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307],
  [nat_lit 307, nat_lit 14942226, nat_lit 192, nat_lit 208, nat_lit 87163090, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189334, nat_lit 32, nat_lit 423362578, nat_lit 64, nat_lit 27419071873113, nat_lit 176, nat_lit 48, nat_lit 16, nat_lit 224, nat_lit 2490402, nat_lit 2490418, nat_lit 80],
  [nat_lit 4981010, nat_lit 144, nat_lit 27419071873113, nat_lit 80, nat_lit 128, nat_lit 96, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 160, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 87163090, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 112],
  [nat_lit 48, nat_lit 1168335699985, nat_lit 80, nat_lit 27419071873113, nat_lit 16, nat_lit 64, nat_lit 32, nat_lit 240, nat_lit 2490402, nat_lit 2490418, nat_lit 96, nat_lit 307, nat_lit 14942226, nat_lit 208, nat_lit 224, nat_lit 87163090, nat_lit 4980754, nat_lit 343612325905, nat_lit 0],
  [nat_lit 343612325905, nat_lit 288553087402025, nat_lit 16, nat_lit 1168335699985, nat_lit 240, nat_lit 27419071873113, nat_lit 48, nat_lit 224, nat_lit 32, nat_lit 96, nat_lit 2490402, nat_lit 2490418, nat_lit 256, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 80, nat_lit 87163090, nat_lit 4980754],
  [nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 176, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 64, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 15, nat_lit 128, nat_lit 1168335699985, nat_lit 160, nat_lit 137445638449, nat_lit 96, nat_lit 144, nat_lit 112],
  [nat_lit 208, nat_lit 16, nat_lit 80, nat_lit 2490402, nat_lit 2490418, nat_lit 240, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 64, nat_lit 87163090, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 192, nat_lit 1168335699985, nat_lit 224, nat_lit 27419071873113, nat_lit 32],
  [nat_lit 128, nat_lit 80, nat_lit 112, nat_lit 176, nat_lit 2490402, nat_lit 2490418, nat_lit 32, nat_lit 307, nat_lit 14942226, nat_lit 144, nat_lit 160, nat_lit 87163090, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 96, nat_lit 1168335699985, nat_lit 16, nat_lit 27419071873113],
  [nat_lit 192, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 16, nat_lit 2405181817142, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528353697818, nat_lit 144, nat_lit 1168335699985, nat_lit 176, nat_lit 137565962449, nat_lit 112, nat_lit 160, nat_lit 128, nat_lit 32, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 2490402, nat_lit 2490418, nat_lit 48, nat_lit 307, nat_lit 14942226, nat_lit 160, nat_lit 176, nat_lit 2405181817142, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528353697818, nat_lit 112, nat_lit 1168335699985, nat_lit 32, nat_lit 27419071873113, nat_lit 144, nat_lit 16, nat_lit 128, nat_lit 192],
  [nat_lit 343612325905, nat_lit 6528353697818, nat_lit 32, nat_lit 64749842, nat_lit 256, nat_lit 137445638449, nat_lit 64, nat_lit 16, nat_lit 48, nat_lit 112, nat_lit 2490402, nat_lit 2490418, nat_lit 272, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 96, nat_lit 6684978, nat_lit 4980754],
  [nat_lit 2405181817142, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 96, nat_lit 1168335699985, nat_lit 16, nat_lit 27419071873113, nat_lit 128, nat_lit 80, nat_lit 112, nat_lit 176, nat_lit 2490402, nat_lit 2490418, nat_lit 32, nat_lit 307, nat_lit 14942226, nat_lit 144, nat_lit 160],
  [nat_lit 16, nat_lit 2405181817142, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 80, nat_lit 1168335699985, nat_lit 112, nat_lit 27419071873113, nat_lit 48, nat_lit 96, nat_lit 64, nat_lit 272, nat_lit 2490402, nat_lit 2490418, nat_lit 128, nat_lit 307, nat_lit 14942226, nat_lit 32],
  [nat_lit 32, nat_lit 80, nat_lit 48, nat_lit 256, nat_lit 2490402, nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 240, nat_lit 1481769170, nat_lit 4980754, nat_lit 343612325905, nat_lit 288553086746745, nat_lit 64, nat_lit 1168335699985, nat_lit 96, nat_lit 27419071873113],
  [nat_lit 27419071873113, nat_lit 96, nat_lit 144, nat_lit 112, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 176, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 64, nat_lit 1305670189338, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189334, nat_lit 128, nat_lit 423362578, nat_lit 160],
  [nat_lit 14942226, nat_lit 64, nat_lit 80, nat_lit 2405181817142, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528353697818, nat_lit 16, nat_lit 4981010, nat_lit 240, nat_lit 27419071873113, nat_lit 48, nat_lit 224, nat_lit 32, nat_lit 96, nat_lit 2490402, nat_lit 2490418, nat_lit 256, nat_lit 307],
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 48, nat_lit 1168335699985, nat_lit 16, nat_lit 27419071873113, nat_lit 80, nat_lit 32, nat_lit 64, nat_lit 128, nat_lit 2490402, nat_lit 2490418, nat_lit 288, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 112, nat_lit 2405181817142],
  [nat_lit 2405181817142, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 32, nat_lit 1168335699985, nat_lit 64, nat_lit 27419071873113, nat_lit 176, nat_lit 48, nat_lit 16, nat_lit 224, nat_lit 2490402, nat_lit 2490418, nat_lit 80, nat_lit 307, nat_lit 14942226, nat_lit 192, nat_lit 208],
  [nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402, nat_lit 2490418, nat_lit 64, nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192, nat_lit 127008978, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 16, nat_lit 1168335699985, nat_lit 48, nat_lit 27419071873113, nat_lit 160],
  [nat_lit 48, nat_lit 96, nat_lit 64, nat_lit 272, nat_lit 2490402, nat_lit 2490418, nat_lit 128, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 16, nat_lit 1305670189338, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189334, nat_lit 80, nat_lit 423362578, nat_lit 112, nat_lit 27419071873113],
  [nat_lit 16, nat_lit 32, nat_lit 2405181817142, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 160, nat_lit 4981010, nat_lit 192, nat_lit 27419071873113, nat_lit 128, nat_lit 176, nat_lit 144, nat_lit 48, nat_lit 2490402, nat_lit 2490418, nat_lit 208, nat_lit 307, nat_lit 14942226],
  [nat_lit 14942226, nat_lit 48, nat_lit 32, nat_lit 2405181817142, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 96, nat_lit 1168335699985, nat_lit 128, nat_lit 27419071873113, nat_lit 64, nat_lit 112, nat_lit 80, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 144, nat_lit 307],
  [nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 112, nat_lit 128, nat_lit 2405181817142, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 64, nat_lit 1168335699985, nat_lit 32, nat_lit 27419071873113, nat_lit 96, nat_lit 48, nat_lit 80, nat_lit 144, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 176, nat_lit 1168335699985, nat_lit 208, nat_lit 137445638449, nat_lit 16, nat_lit 192, nat_lit 160, nat_lit 64, nat_lit 2490402, nat_lit 2490418, nat_lit 224, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 68784226577],
  [nat_lit 240, nat_lit 1068367906, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 64, nat_lit 64749586, nat_lit 96, nat_lit 137446424785, nat_lit 32, nat_lit 80, nat_lit 48, nat_lit 256, nat_lit 2490402, nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226, nat_lit 16],
  [nat_lit 160, nat_lit 176, nat_lit 1068367906, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 112, nat_lit 64749586, nat_lit 32, nat_lit 137446424785, nat_lit 144, nat_lit 16, nat_lit 128, nat_lit 192, nat_lit 2490402, nat_lit 2490418, nat_lit 48, nat_lit 307, nat_lit 14942226],
  [nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 32, nat_lit 1068367906, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 160, nat_lit 64749586, nat_lit 192, nat_lit 137446424785, nat_lit 128, nat_lit 176, nat_lit 144, nat_lit 48, nat_lit 2490402, nat_lit 2490418, nat_lit 208],
  [nat_lit 64749586, nat_lit 112, nat_lit 137446424785, nat_lit 48, nat_lit 96, nat_lit 64, nat_lit 272, nat_lit 2490402, nat_lit 2490418, nat_lit 128, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 16, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 15, nat_lit 80]]
theorem salez6L3C40_ok : levelOK 2042040 19 salez6ListedT salez6Q true salez6L3C40P salez6L3C40S salez6L3C40G = true := by
  decide +kernel
noncomputable def salez6L3C40O : List Nat := salez6SC12P
theorem salez6L3C40_open : opens 2042040 salez6L3C40P salez6L3C40G = salez6L3C40O := by
  decide +kernel

theorem salez6L3C40_cov3 : Covers 2042040 38798760 salez6Side
    salez6L3C40P
    salez6L3C40O :=
  (levelOK_covers_of (by decide) (by decide) (fun _ hs _ => hs) salez6L3C40_ok salez6L3C40_open)
theorem salez6L3C40_cov4 : Covers 38798760 38798760 (fun _ => True)
    salez6SC12P
    ([] : List Nat) :=
  (splitOK_covers (by decide) salez6SC12_ok)

noncomputable def salez6SC13P : List Nat := [
  9618361]
noncomputable def salez6SC13G : List (List Nat) := [
  [nat_lit 4980882, nat_lit 11751030653206, nat_lit 6528351469590]]
theorem salez6SC13_ok : splitOK 38798760 salez6Q salez6SC13P salez6SC13G = true := by
  decide +kernel

noncomputable def salez6L3C41S : List Nat := [
  nat_lit 1712041, nat_lit 871201, nat_lit 630961, nat_lit 1591921, nat_lit 342841, nat_lit 102601, nat_lit 1063561, nat_lit 2024521, nat_lit 1303801, nat_lit 1423921, nat_lit 222721, nat_lit 1183681,
  nat_lit 749401, nat_lit 1710361, nat_lit 989641, nat_lit 1109761, nat_lit 1950601, nat_lit 869521, nat_lit 28681, nat_lit 1830481, nat_lit 65641, nat_lit 1026601, nat_lit 185761, nat_lit 1987561,
  nat_lit 906481, nat_lit 1867441, nat_lit 1146721, nat_lit 1266841, nat_lit 1220641, nat_lit 139561, nat_lit 1460881]
noncomputable def salez6L3C41P : List Nat := [
  1430881, 1671121, 1791241, 2031481, 128881, 249001, 489241, 609361, 849601, 1330081, 1450201, 1930681,
  18001, 138121, 378361, 858841, 978961, 1459441, 1699681, 1819801, 36481, 516961, 757201, 877321,
  1117561, 1237681, 1477921, 1958401, 175081, 295201, 535441]
noncomputable def salez6L3C41G : List (List Nat) := [
  [nat_lit 22196391117241, nat_lit 144, nat_lit 64749586, nat_lit 176, nat_lit 137446424785, nat_lit 112, nat_lit 160, nat_lit 128, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 192, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 16, nat_lit 1068367906, nat_lit 4980754, nat_lit 343612325905],
  [nat_lit 343612325905, nat_lit 68724457745, nat_lit 48, nat_lit 64749586, nat_lit 16, nat_lit 137446424785, nat_lit 80, nat_lit 32, nat_lit 64, nat_lit 128, nat_lit 2490402, nat_lit 2490418, nat_lit 288, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 112, nat_lit 1068367906, nat_lit 4980754],
  [nat_lit 112, nat_lit 2490402, nat_lit 2490418, nat_lit 272, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 96, nat_lit 1068367906, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 32, nat_lit 64749586, nat_lit 256, nat_lit 137446424785, nat_lit 64, nat_lit 16, nat_lit 48],
  [nat_lit 112, nat_lit 176, nat_lit 2490402, nat_lit 2490418, nat_lit 32, nat_lit 307, nat_lit 14942226, nat_lit 144, nat_lit 160, nat_lit 1068367906, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189334, nat_lit 96, nat_lit 64749586, nat_lit 16, nat_lit 137446424785, nat_lit 128, nat_lit 80],
  [nat_lit 256, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 80, nat_lit 87163090, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 16, nat_lit 1168335699985, nat_lit 240, nat_lit 412344254481, nat_lit 48, nat_lit 224, nat_lit 32, nat_lit 96, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 192, nat_lit 1168335699985, nat_lit 224, nat_lit 412344254481, nat_lit 32, nat_lit 208, nat_lit 16, nat_lit 80, nat_lit 2490402, nat_lit 2490418, nat_lit 240, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 64, nat_lit 87163090, nat_lit 4980754, nat_lit 343612325905, nat_lit 296354850],
  [nat_lit 1305670189334, nat_lit 64, nat_lit 423362578, nat_lit 32, nat_lit 412344254481, nat_lit 96, nat_lit 48, nat_lit 80, nat_lit 144, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 112, nat_lit 128, nat_lit 87163090, nat_lit 4980754, nat_lit 343612325905],
  [nat_lit 2490402, nat_lit 2490418, nat_lit 64, nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192, nat_lit 87163090, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 16, nat_lit 4981010, nat_lit 48, nat_lit 412344254481, nat_lit 160, nat_lit 32, nat_lit 144, nat_lit 208],
  [nat_lit 160, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 128, nat_lit 144, nat_lit 87163090, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 80, nat_lit 1168335699985, nat_lit 48, nat_lit 412344254481, nat_lit 112, nat_lit 64, nat_lit 96],
  [nat_lit 144, nat_lit 112, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 176, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 64, nat_lit 87163090, nat_lit 4980754, nat_lit 343612325905, nat_lit 288553087402025, nat_lit 128, nat_lit 1168335699985, nat_lit 160, nat_lit 412344254481, nat_lit 96],
  [nat_lit 224, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 15, nat_lit 48, nat_lit 1168335699985, nat_lit 80, nat_lit 412344254481, nat_lit 16, nat_lit 64, nat_lit 32, nat_lit 240, nat_lit 2490402, nat_lit 2490418, nat_lit 96, nat_lit 307, nat_lit 14942226, nat_lit 208],
  [nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 87163090, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 112, nat_lit 1168335699985, nat_lit 144, nat_lit 412344254481, nat_lit 80, nat_lit 128, nat_lit 96, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 160, nat_lit 307],
  [nat_lit 2490418, nat_lit 96, nat_lit 307, nat_lit 14942226, nat_lit 208, nat_lit 224, nat_lit 1305670189338, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189334, nat_lit 48, nat_lit 423362578, nat_lit 80, nat_lit 412344254481, nat_lit 16, nat_lit 64, nat_lit 32, nat_lit 240, nat_lit 2490402],
  [nat_lit 6528353697818, nat_lit 112, nat_lit 4981010, nat_lit 144, nat_lit 412344254481, nat_lit 80, nat_lit 128, nat_lit 96, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 160, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 2405181817142, nat_lit 4980754, nat_lit 343612325905],
  [nat_lit 343612325905, nat_lit 6528353697818, nat_lit 64, nat_lit 1168335699985, nat_lit 96, nat_lit 412344254481, nat_lit 32, nat_lit 80, nat_lit 48, nat_lit 256, nat_lit 2490402, nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 240, nat_lit 2405181817142, nat_lit 4980754],
  [nat_lit 2405181817142, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528353697818, nat_lit 32, nat_lit 1168335699985, nat_lit 256, nat_lit 412344254481, nat_lit 64, nat_lit 16, nat_lit 48, nat_lit 112, nat_lit 2490402, nat_lit 2490418, nat_lit 272, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 96],
  [nat_lit 144, nat_lit 112, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 176, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 64, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528353697818, nat_lit 128, nat_lit 64749842, nat_lit 160, nat_lit 412344254481, nat_lit 96],
  [nat_lit 412344254481, nat_lit 48, nat_lit 224, nat_lit 32, nat_lit 96, nat_lit 2490402, nat_lit 2490418, nat_lit 256, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 80, nat_lit 2405181817142, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 16, nat_lit 1168335699985, nat_lit 240],
  [nat_lit 32, nat_lit 412344254481, nat_lit 144, nat_lit 16, nat_lit 128, nat_lit 192, nat_lit 2490402, nat_lit 2490418, nat_lit 48, nat_lit 307, nat_lit 14942226, nat_lit 160, nat_lit 176, nat_lit 2405181817142, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 112, nat_lit 1168335699985],
  [nat_lit 307, nat_lit 14942226, nat_lit 128, nat_lit 144, nat_lit 1481769170, nat_lit 4980754, nat_lit 343612325905, nat_lit 296354850, nat_lit 80, nat_lit 1168335699985, nat_lit 48, nat_lit 412344254481, nat_lit 112, nat_lit 64, nat_lit 96, nat_lit 160, nat_lit 2490402, nat_lit 2490418, nat_lit 16],
  [nat_lit 80, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 144, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 32, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 68784226577, nat_lit 96, nat_lit 1168335699985, nat_lit 128, nat_lit 412344254481, nat_lit 64, nat_lit 112],
  [nat_lit 128, nat_lit 176, nat_lit 144, nat_lit 48, nat_lit 2490402, nat_lit 2490418, nat_lit 208, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 32, nat_lit 2405181817142, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 160, nat_lit 1168335699985, nat_lit 192, nat_lit 412344254481],
  [nat_lit 412344254481, nat_lit 96, nat_lit 48, nat_lit 80, nat_lit 144, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 112, nat_lit 128, nat_lit 2405181817142, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 64, nat_lit 1168335699985, nat_lit 32],
  [nat_lit 14942226, nat_lit 80, nat_lit 96, nat_lit 127008978, nat_lit 4980754, nat_lit 343612325905, nat_lit 296354850, nat_lit 32, nat_lit 1168335699985, nat_lit 256, nat_lit 412344254481, nat_lit 64, nat_lit 16, nat_lit 48, nat_lit 112, nat_lit 2490402, nat_lit 2490418, nat_lit 272, nat_lit 307],
  [nat_lit 307, nat_lit 14942226, nat_lit 160, nat_lit 176, nat_lit 1305670189338, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189334, nat_lit 112, nat_lit 423362578, nat_lit 32, nat_lit 412344254481, nat_lit 144, nat_lit 16, nat_lit 128, nat_lit 192, nat_lit 2490402, nat_lit 2490418, nat_lit 48],
  [nat_lit 4981010, nat_lit 96, nat_lit 412344254481, nat_lit 32, nat_lit 80, nat_lit 48, nat_lit 256, nat_lit 2490402, nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 240, nat_lit 2405181817142, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 64],
  [nat_lit 16, nat_lit 1168335699985, nat_lit 48, nat_lit 412344254481, nat_lit 160, nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402, nat_lit 2490418, nat_lit 64, nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192, nat_lit 2405181817142, nat_lit 4980754, nat_lit 343612325905, nat_lit 0],
  [nat_lit 343612325905, nat_lit 0, nat_lit 176, nat_lit 1168335699985, nat_lit 208, nat_lit 412344254481, nat_lit 16, nat_lit 192, nat_lit 160, nat_lit 64, nat_lit 2490402, nat_lit 2490418, nat_lit 224, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48, nat_lit 2405181817142, nat_lit 4980754],
  [nat_lit 14942226, nat_lit 64, nat_lit 80, nat_lit 16973710884905, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189334, nat_lit 16, nat_lit 64749586, nat_lit 240, nat_lit 412344254481, nat_lit 48, nat_lit 224, nat_lit 32, nat_lit 96, nat_lit 2490402, nat_lit 2490418, nat_lit 256, nat_lit 307],
  [nat_lit 16, nat_lit 412344254481, nat_lit 128, nat_lit 80, nat_lit 112, nat_lit 176, nat_lit 2490402, nat_lit 2490418, nat_lit 32, nat_lit 307, nat_lit 14942226, nat_lit 144, nat_lit 160, nat_lit 16973710884905, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 96, nat_lit 64749586],
  [nat_lit 64749586, nat_lit 256, nat_lit 412344254481, nat_lit 64, nat_lit 16, nat_lit 48, nat_lit 112, nat_lit 2490402, nat_lit 2490418, nat_lit 272, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 96, nat_lit 16973710884905, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 32]]
theorem salez6L3C41_ok : levelOK 2042040 19 salez6ListedT salez6Q true salez6L3C41P salez6L3C41S salez6L3C41G = true := by
  decide +kernel
noncomputable def salez6L3C41O : List Nat := salez6SC13P
theorem salez6L3C41_open : opens 2042040 salez6L3C41P salez6L3C41G = salez6L3C41O := by
  decide +kernel

theorem salez6L3C41_cov3 : Covers 2042040 38798760 salez6Side
    salez6L3C41P
    salez6L3C41O :=
  (levelOK_covers_of (by decide) (by decide) (fun _ hs _ => hs) salez6L3C41_ok salez6L3C41_open)
theorem salez6L3C41_cov4 : Covers 38798760 38798760 (fun _ => True)
    salez6SC13P
    ([] : List Nat) :=
  (splitOK_covers (by decide) salez6SC13_ok)

noncomputable def salez6SC14P : List Nat := [
  21556441, 36479041]
noncomputable def salez6SC14G : List (List Nat) := [
  [nat_lit 11751030653206, nat_lit 6528351469590, nat_lit 4980882],
  [nat_lit 4980882, nat_lit 11751030653206, nat_lit 6528351469590]]
theorem salez6SC14_ok : splitOK 38798760 salez6Q salez6SC14P salez6SC14G = true := by
  decide +kernel

noncomputable def salez6L3C42S : List Nat := [
  nat_lit 1581001, nat_lit 379801, nat_lit 1340761, nat_lit 499921, nat_lit 259681, nat_lit 952681, nat_lit 1793521, nat_lit 712441, nat_lit 1913641, nat_lit 1673401, nat_lit 592321, nat_lit 1553281,
  nat_lit 832561, nat_lit 555361, nat_lit 1756561, nat_lit 1516321, nat_lit 435241, nat_lit 1396201, nat_lit 675481, nat_lit 795601, nat_lit 1636441, nat_lit 976537, nat_lit 1937497, nat_lit 856417,
  nat_lit 135697, nat_lit 255817, nat_lit 1096657, nat_lit 15577, nat_lit 1216777, nat_lit 412897, nat_lit 1253737]
noncomputable def salez6L3C42P : List Nat := [
  1015921, 1136041, 1616521, 1856761, 1976881, 73441, 193561, 674041, 914281, 1034401, 1274641, 1394761,
  1635001, 202801, 443041, 563161, 803401, 923521, 1163761, 1644241, 1764361, 529, 240769, 360889,
  601129, 1081609, 1201729, 1682209, 1922449, 139129, 259249]
noncomputable def salez6L3C42G : List (List Nat) := [
  [nat_lit 0, nat_lit 80, nat_lit 64749586, nat_lit 112, nat_lit 412344254481, nat_lit 48, nat_lit 96, nat_lit 64, nat_lit 272, nat_lit 2490402, nat_lit 2490418, nat_lit 128, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 16, nat_lit 16973710884905, nat_lit 4980754, nat_lit 343612325905],
  [nat_lit 2490402, nat_lit 2490418, nat_lit 48, nat_lit 307, nat_lit 14942226, nat_lit 160, nat_lit 176, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 15, nat_lit 112, nat_lit 64749586, nat_lit 32, nat_lit 412344254481, nat_lit 144, nat_lit 16, nat_lit 128, nat_lit 192],
  [nat_lit 48, nat_lit 256, nat_lit 2490402, nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 240, nat_lit 16973710884905, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 64, nat_lit 64749586, nat_lit 96, nat_lit 412344254481, nat_lit 32, nat_lit 80],
  [nat_lit 176, nat_lit 144, nat_lit 48, nat_lit 2490402, nat_lit 2490418, nat_lit 208, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 32, nat_lit 16973710884905, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 160, nat_lit 64749586, nat_lit 192, nat_lit 412344254481, nat_lit 128],
  [nat_lit 16, nat_lit 16973710884905, nat_lit 4980754, nat_lit 343612325905, nat_lit 296354850, nat_lit 144, nat_lit 64749586, nat_lit 176, nat_lit 412344254481, nat_lit 112, nat_lit 160, nat_lit 128, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 192, nat_lit 307, nat_lit 14942226, nat_lit 96],
  [nat_lit 80, nat_lit 1168335699985, nat_lit 48, nat_lit 412344254481, nat_lit 112, nat_lit 64, nat_lit 96, nat_lit 160, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 128, nat_lit 144, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 3779635970072],
  [nat_lit 2490418, nat_lit 224, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 3779635970072, nat_lit 176, nat_lit 1168335699985, nat_lit 208, nat_lit 412344254481, nat_lit 16, nat_lit 192, nat_lit 160, nat_lit 64, nat_lit 2490402],
  [nat_lit 144, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 112, nat_lit 128, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 64, nat_lit 1168335699985, nat_lit 32, nat_lit 412344254481, nat_lit 96, nat_lit 48, nat_lit 80],
  [nat_lit 16, nat_lit 224, nat_lit 2490402, nat_lit 2490418, nat_lit 80, nat_lit 307, nat_lit 14942226, nat_lit 192, nat_lit 208, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 32, nat_lit 1168335699985, nat_lit 64, nat_lit 412344254481, nat_lit 176, nat_lit 48],
  [nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 296354850, nat_lit 16, nat_lit 1168335699985, nat_lit 48, nat_lit 412344254481, nat_lit 160, nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402, nat_lit 2490418, nat_lit 64, nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192],
  [nat_lit 32, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189334, nat_lit 96, nat_lit 423362578, nat_lit 128, nat_lit 412344254481, nat_lit 64, nat_lit 112, nat_lit 80, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 144, nat_lit 307, nat_lit 14942226, nat_lit 48],
  [nat_lit 128, nat_lit 176, nat_lit 144, nat_lit 48, nat_lit 2490402, nat_lit 2490418, nat_lit 208, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 32, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 3779635970072, nat_lit 160, nat_lit 4981010, nat_lit 192, nat_lit 412344254481],
  [nat_lit 412344254481, nat_lit 80, nat_lit 128, nat_lit 96, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 160, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 3779635970072, nat_lit 112, nat_lit 1168335699985, nat_lit 144],
  [nat_lit 343612325905, nat_lit 22196391117241, nat_lit 112, nat_lit 1168335699985, nat_lit 32, nat_lit 412344254481, nat_lit 144, nat_lit 16, nat_lit 128, nat_lit 192, nat_lit 2490402, nat_lit 2490418, nat_lit 48, nat_lit 307, nat_lit 14942226, nat_lit 160, nat_lit 176, nat_lit 2405181817142, nat_lit 4980754],
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 80, nat_lit 1168335699985, nat_lit 112, nat_lit 412344254481, nat_lit 48, nat_lit 96, nat_lit 64, nat_lit 272, nat_lit 2490402, nat_lit 2490418, nat_lit 128, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 16, nat_lit 2405181817142],
  [nat_lit 48, nat_lit 256, nat_lit 2490402, nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 240, nat_lit 2405181817142, nat_lit 4980754, nat_lit 343612325905, nat_lit 296354850, nat_lit 64, nat_lit 1168335699985, nat_lit 96, nat_lit 412344254481, nat_lit 32, nat_lit 80],
  [nat_lit 160, nat_lit 128, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 192, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 16, nat_lit 137532675121, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189334, nat_lit 144, nat_lit 423362578, nat_lit 176, nat_lit 412344254481, nat_lit 112],
  [nat_lit 80, nat_lit 2405181817142, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 16, nat_lit 4981010, nat_lit 240, nat_lit 412344254481, nat_lit 48, nat_lit 224, nat_lit 32, nat_lit 96, nat_lit 2490402, nat_lit 2490418, nat_lit 256, nat_lit 307, nat_lit 14942226, nat_lit 64],
  [nat_lit 16, nat_lit 32, nat_lit 2405181817142, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 160, nat_lit 1168335699985, nat_lit 192, nat_lit 412344254481, nat_lit 128, nat_lit 176, nat_lit 144, nat_lit 48, nat_lit 2490402, nat_lit 2490418, nat_lit 208, nat_lit 307, nat_lit 14942226],
  [nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192, nat_lit 2405181817142, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 16, nat_lit 1168335699985, nat_lit 48, nat_lit 412344254481, nat_lit 160, nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402, nat_lit 2490418, nat_lit 64],
  [nat_lit 1168335699985, nat_lit 256, nat_lit 412344254481, nat_lit 64, nat_lit 16, nat_lit 48, nat_lit 112, nat_lit 2490402, nat_lit 2490418, nat_lit 272, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 96, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 15, nat_lit 32],
  [nat_lit 128, nat_lit 2490402, nat_lit 2490418, nat_lit 288, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 112, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 48, nat_lit 136970290, nat_lit 16, nat_lit 6528350421193, nat_lit 80, nat_lit 32, nat_lit 64],
  [nat_lit 128, nat_lit 192, nat_lit 2490402, nat_lit 2490418, nat_lit 48, nat_lit 307, nat_lit 14942226, nat_lit 160, nat_lit 176, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 112, nat_lit 136970290, nat_lit 32, nat_lit 206200766625, nat_lit 144, nat_lit 16],
  [nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 80, nat_lit 4981010, nat_lit 112, nat_lit 6528350421193, nat_lit 48, nat_lit 96, nat_lit 64, nat_lit 272, nat_lit 2490402, nat_lit 2490418, nat_lit 128, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 16],
  [nat_lit 208, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 32, nat_lit 136970290, nat_lit 64, nat_lit 137565962449, nat_lit 176, nat_lit 48, nat_lit 16, nat_lit 224, nat_lit 2490402, nat_lit 2490418, nat_lit 80, nat_lit 307, nat_lit 14942226, nat_lit 192],
  [nat_lit 14942226, nat_lit 48, nat_lit 64, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 192, nat_lit 136970290, nat_lit 224, nat_lit 6528350421193, nat_lit 32, nat_lit 208, nat_lit 16, nat_lit 80, nat_lit 2490402, nat_lit 2490418, nat_lit 240, nat_lit 307],
  [nat_lit 128, nat_lit 137445638449, nat_lit 64, nat_lit 112, nat_lit 80, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 144, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 32, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 96, nat_lit 136970290],
  [nat_lit 176, nat_lit 136970290, nat_lit 208, nat_lit 6528350421193, nat_lit 16, nat_lit 192, nat_lit 160, nat_lit 64, nat_lit 2490402, nat_lit 2490418, nat_lit 224, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48, nat_lit 42336418, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129],
  [nat_lit 68724457745, nat_lit 64, nat_lit 136970290, nat_lit 32, nat_lit 6528350421193, nat_lit 96, nat_lit 48, nat_lit 80, nat_lit 144, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 112, nat_lit 128, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905],
  [nat_lit 96, nat_lit 16, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 144, nat_lit 136970290, nat_lit 176, nat_lit 6528350421193, nat_lit 112, nat_lit 160, nat_lit 128, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 192, nat_lit 307, nat_lit 14942226],
  [nat_lit 137445638449, nat_lit 16, nat_lit 64, nat_lit 32, nat_lit 240, nat_lit 2490402, nat_lit 2490418, nat_lit 96, nat_lit 307, nat_lit 14942226, nat_lit 208, nat_lit 224, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 68784226577, nat_lit 48, nat_lit 136970290, nat_lit 80]]
theorem salez6L3C42_ok : levelOK 2042040 19 salez6ListedT salez6Q true salez6L3C42P salez6L3C42S salez6L3C42G = true := by
  decide +kernel
noncomputable def salez6L3C42O : List Nat := salez6SC14P
theorem salez6L3C42_open : opens 2042040 salez6L3C42P salez6L3C42G = salez6L3C42O := by
  decide +kernel

theorem salez6L3C42_cov3 : Covers 2042040 38798760 salez6Side
    salez6L3C42P
    salez6L3C42O :=
  (levelOK_covers_of (by decide) (by decide) (fun _ hs _ => hs) salez6L3C42_ok salez6L3C42_open)
theorem salez6L3C42_cov4 : Covers 38798760 38798760 (fun _ => True)
    salez6SC14P
    ([] : List Nat) :=
  (splitOK_covers (by decide) salez6SC14_ok)

noncomputable def salez6L3C43S : List Nat := [
  nat_lit 172657, nat_lit 1373857, nat_lit 1133617, nat_lit 52537, nat_lit 1013497, nat_lit 292777, nat_lit 1688017, nat_lit 1447777, nat_lit 366697, nat_lit 1327657, nat_lit 606937, nat_lit 727057,
  nat_lit 1567897, nat_lit 486817, nat_lit 98737, nat_lit 939577, nat_lit 1900537, nat_lit 1059697, nat_lit 819457, nat_lit 1780417, nat_lit 699337, nat_lit 2020657, nat_lit 1743457, nat_lit 902617,
  nat_lit 662377, nat_lit 1623337, nat_lit 542257, nat_lit 1863577, nat_lit 1983697, nat_lit 782497, nat_lit 329737]
noncomputable def salez6L3C43P : List Nat := [
  739729, 979969, 1100089, 1340329, 1460449, 1700689, 37489, 157609, 397849, 517969, 758209, 1238689,
  1358809, 1839289, 296209, 416329, 896809, 1137049, 1257169, 1497409, 1617529, 1857769, 425569, 665809,
  785929, 1026169, 1146289, 1386529, 1867009, 1987129, 111409]
noncomputable def salez6L3C43G : List (List Nat) := [
  [nat_lit 136970290, nat_lit 160, nat_lit 6528350421193, nat_lit 96, nat_lit 144, nat_lit 112, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 176, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 64, nat_lit 42336418, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 128],
  [nat_lit 16, nat_lit 136970290, nat_lit 240, nat_lit 6528350421193, nat_lit 48, nat_lit 224, nat_lit 32, nat_lit 96, nat_lit 2490402, nat_lit 2490418, nat_lit 256, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 80, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745],
  [nat_lit 2490418, nat_lit 240, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 64, nat_lit 127008978, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 192, nat_lit 136970290, nat_lit 224, nat_lit 6528350421193, nat_lit 32, nat_lit 208, nat_lit 16, nat_lit 80, nat_lit 2490402],
  [nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 128, nat_lit 144, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 80, nat_lit 136970290, nat_lit 48, nat_lit 206200766625, nat_lit 112, nat_lit 64, nat_lit 96, nat_lit 160],
  [nat_lit 343612325905, nat_lit 6528350421129, nat_lit 32, nat_lit 4981010, nat_lit 64, nat_lit 6528350421193, nat_lit 176, nat_lit 48, nat_lit 16, nat_lit 224, nat_lit 2490402, nat_lit 2490418, nat_lit 80, nat_lit 307, nat_lit 14942226, nat_lit 192, nat_lit 208, nat_lit 6528350421033, nat_lit 4980754],
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 96, nat_lit 136970290, nat_lit 16, nat_lit 6528350421193, nat_lit 128, nat_lit 80, nat_lit 112, nat_lit 176, nat_lit 2490402, nat_lit 2490418, nat_lit 32, nat_lit 307, nat_lit 14942226, nat_lit 144, nat_lit 160, nat_lit 6528350421033],
  [nat_lit 64749586, nat_lit 144, nat_lit 137446424785, nat_lit 80, nat_lit 128, nat_lit 96, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 160, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 1068367906, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 112],
  [nat_lit 144, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 32, nat_lit 1068367906, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 96, nat_lit 64749586, nat_lit 128, nat_lit 137446424785, nat_lit 64, nat_lit 112, nat_lit 80, nat_lit 16, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 2490418, nat_lit 224, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48, nat_lit 1068367906, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 176, nat_lit 64749586, nat_lit 208, nat_lit 137446424785, nat_lit 16, nat_lit 192, nat_lit 160, nat_lit 64, nat_lit 2490402],
  [nat_lit 6528350421129, nat_lit 48, nat_lit 64749586, nat_lit 16, nat_lit 137446424785, nat_lit 80, nat_lit 32, nat_lit 64, nat_lit 128, nat_lit 2490402, nat_lit 2490418, nat_lit 288, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 112, nat_lit 1068367906, nat_lit 4980754, nat_lit 343612325905],
  [nat_lit 343612325905, nat_lit 6528350421129, nat_lit 192, nat_lit 64749586, nat_lit 224, nat_lit 137446424785, nat_lit 32, nat_lit 208, nat_lit 16, nat_lit 80, nat_lit 2490402, nat_lit 2490418, nat_lit 240, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 64, nat_lit 1068367906, nat_lit 4980754],
  [nat_lit 1068367906, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 48, nat_lit 64749586, nat_lit 80, nat_lit 137446424785, nat_lit 16, nat_lit 64, nat_lit 32, nat_lit 240, nat_lit 2490402, nat_lit 2490418, nat_lit 96, nat_lit 307, nat_lit 14942226, nat_lit 208, nat_lit 224],
  [nat_lit 48, nat_lit 80, nat_lit 144, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 112, nat_lit 128, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 64, nat_lit 64749586, nat_lit 32, nat_lit 137446424785, nat_lit 96],
  [nat_lit 137446424785, nat_lit 176, nat_lit 48, nat_lit 16, nat_lit 224, nat_lit 2490402, nat_lit 2490418, nat_lit 80, nat_lit 307, nat_lit 14942226, nat_lit 192, nat_lit 208, nat_lit 42336418, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 32, nat_lit 64749586, nat_lit 64],
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 48, nat_lit 136970290, nat_lit 16, nat_lit 6528350421193, nat_lit 80, nat_lit 32, nat_lit 64, nat_lit 128, nat_lit 2490402, nat_lit 2490418, nat_lit 288, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 112, nat_lit 7471314],
  [nat_lit 128, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 192, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 16, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 144, nat_lit 136970290, nat_lit 176, nat_lit 137445638449, nat_lit 112, nat_lit 160],
  [nat_lit 48, nat_lit 224, nat_lit 32, nat_lit 96, nat_lit 2490402, nat_lit 2490418, nat_lit 256, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 80, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 16, nat_lit 136970290, nat_lit 240, nat_lit 6528350421193],
  [nat_lit 6528350421193, nat_lit 144, nat_lit 16, nat_lit 128, nat_lit 192, nat_lit 2490402, nat_lit 2490418, nat_lit 48, nat_lit 307, nat_lit 14942226, nat_lit 160, nat_lit 176, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 112, nat_lit 136970290, nat_lit 32],
  [nat_lit 14942226, nat_lit 144, nat_lit 160, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 96, nat_lit 136970290, nat_lit 16, nat_lit 206243105009, nat_lit 128, nat_lit 80, nat_lit 112, nat_lit 176, nat_lit 2490402, nat_lit 2490418, nat_lit 32, nat_lit 307],
  [nat_lit 307, nat_lit 14942226, nat_lit 208, nat_lit 224, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 48, nat_lit 136970290, nat_lit 80, nat_lit 206200766625, nat_lit 16, nat_lit 64, nat_lit 32, nat_lit 240, nat_lit 2490402, nat_lit 2490418, nat_lit 96],
  [nat_lit 4981010, nat_lit 160, nat_lit 6528350421193, nat_lit 96, nat_lit 144, nat_lit 112, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 176, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 64, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 128],
  [nat_lit 64, nat_lit 136970290, nat_lit 96, nat_lit 6528350421193, nat_lit 32, nat_lit 80, nat_lit 48, nat_lit 256, nat_lit 2490402, nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 240, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129],
  [nat_lit 128, nat_lit 42336418, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 64, nat_lit 136970290, nat_lit 32, nat_lit 6528350421193, nat_lit 96, nat_lit 48, nat_lit 80, nat_lit 144, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 112],
  [nat_lit 208, nat_lit 224, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 48, nat_lit 136970290, nat_lit 80, nat_lit 6528350421193, nat_lit 16, nat_lit 64, nat_lit 32, nat_lit 240, nat_lit 2490402, nat_lit 2490418, nat_lit 96, nat_lit 307, nat_lit 14942226],
  [nat_lit 6528350421193, nat_lit 176, nat_lit 48, nat_lit 16, nat_lit 224, nat_lit 2490402, nat_lit 2490418, nat_lit 80, nat_lit 307, nat_lit 14942226, nat_lit 192, nat_lit 208, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 32, nat_lit 136970290, nat_lit 64],
  [nat_lit 128, nat_lit 206200766625, nat_lit 64, nat_lit 112, nat_lit 80, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 144, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 32, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 96, nat_lit 136970290],
  [nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 176, nat_lit 4981010, nat_lit 208, nat_lit 6528350421193, nat_lit 16, nat_lit 192, nat_lit 160, nat_lit 64, nat_lit 2490402, nat_lit 2490418, nat_lit 224],
  [nat_lit 160, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 112, nat_lit 136970290, nat_lit 144, nat_lit 6528350421193, nat_lit 80, nat_lit 128, nat_lit 96, nat_lit 32, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 128, nat_lit 144, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 80, nat_lit 136970290, nat_lit 48, nat_lit 6528350421193, nat_lit 112, nat_lit 64, nat_lit 96, nat_lit 160],
  [nat_lit 343612325905, nat_lit 6528350421129, nat_lit 192, nat_lit 136970290, nat_lit 224, nat_lit 137445638449, nat_lit 32, nat_lit 208, nat_lit 16, nat_lit 80, nat_lit 2490402, nat_lit 2490418, nat_lit 240, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 64, nat_lit 6684978, nat_lit 4980754],
  [nat_lit 2490402, nat_lit 2490418, nat_lit 128, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 16, nat_lit 42336418, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 80, nat_lit 136970290, nat_lit 112, nat_lit 6528350421193, nat_lit 48, nat_lit 96, nat_lit 64, nat_lit 272]]
theorem salez6L3C43_ok : levelOK 2042040 19 salez6ListedT salez6Q true salez6L3C43P salez6L3C43S salez6L3C43G = true := by
  decide +kernel
noncomputable def salez6L3C43O : List Nat := ([] : List Nat)
theorem salez6L3C43_open : opens 2042040 salez6L3C43P salez6L3C43G = salez6L3C43O := by
  decide +kernel

theorem salez6L3C43_cov3 : Covers 2042040 38798760 salez6Side
    salez6L3C43P
    salez6L3C43O :=
  (levelOK_covers_of (by decide) (by decide) (fun _ hs _ => hs) salez6L3C43_ok salez6L3C43_open)

noncomputable def salez6L3C44S : List Nat := [
  nat_lit 1530937, nat_lit 1290697, nat_lit 209617, nat_lit 1170577, nat_lit 449857, nat_lit 569977, nat_lit 1410817, nat_lit 1649377, nat_lit 1769497, nat_lit 568297, nat_lit 1529257, nat_lit 688417,
  nat_lit 448177, nat_lit 1409137, nat_lit 328057, nat_lit 1612417, nat_lit 411217, nat_lit 1372177, nat_lit 531337, nat_lit 291097, nat_lit 1252057, nat_lit 170977, nat_lit 1492297, nat_lit 2000497,
  nat_lit 1159657, nat_lit 919417, nat_lit 1880377, nat_lit 799297, nat_lit 78577, nat_lit 198697, nat_lit 1039537]
noncomputable def salez6L3C44P : List Nat := [
  351649, 471769, 712009, 832129, 1072369, 1552849, 1672969, 1369, 481849, 601969, 1082449, 1322689,
  1442809, 1683049, 1803169, 10609, 130729, 611209, 851449, 971569, 1211809, 1331929, 1572169, 297049,
  537289, 657409, 897649, 1017769, 1258009, 1738489, 1858609]
noncomputable def salez6L3C44G : List (List Nat) := [
  [nat_lit 48, nat_lit 2490402, nat_lit 2490418, nat_lit 208, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 32, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 160, nat_lit 136970290, nat_lit 192, nat_lit 6528350421193, nat_lit 128, nat_lit 176, nat_lit 144],
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 144, nat_lit 136970290, nat_lit 176, nat_lit 6528350421193, nat_lit 112, nat_lit 160, nat_lit 128, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 192, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 16, nat_lit 6528350421033],
  [nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 32, nat_lit 136970290, nat_lit 256, nat_lit 206200766625, nat_lit 64, nat_lit 16, nat_lit 48, nat_lit 112, nat_lit 2490402, nat_lit 2490418, nat_lit 272, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 96],
  [nat_lit 80, nat_lit 112, nat_lit 176, nat_lit 2490402, nat_lit 2490418, nat_lit 32, nat_lit 307, nat_lit 14942226, nat_lit 144, nat_lit 160, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 96, nat_lit 4981010, nat_lit 16, nat_lit 6528350421193, nat_lit 128],
  [nat_lit 80, nat_lit 32, nat_lit 64, nat_lit 128, nat_lit 2490402, nat_lit 2490418, nat_lit 288, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 112, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 48, nat_lit 136970290, nat_lit 16, nat_lit 6528350421193],
  [nat_lit 128, nat_lit 6528350421193, nat_lit 64, nat_lit 112, nat_lit 80, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 144, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 32, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 96, nat_lit 136970290],
  [nat_lit 307, nat_lit 14942226, nat_lit 160, nat_lit 176, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 112, nat_lit 136970290, nat_lit 32, nat_lit 137445638449, nat_lit 144, nat_lit 16, nat_lit 128, nat_lit 192, nat_lit 2490402, nat_lit 2490418, nat_lit 48],
  [nat_lit 112, nat_lit 176, nat_lit 2490402, nat_lit 2490418, nat_lit 32, nat_lit 307, nat_lit 14942226, nat_lit 144, nat_lit 160, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 96, nat_lit 1168335699985, nat_lit 16, nat_lit 412344254481, nat_lit 128, nat_lit 80],
  [nat_lit 112, nat_lit 160, nat_lit 128, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 192, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 16, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 144, nat_lit 1168335699985, nat_lit 176, nat_lit 412344254481],
  [nat_lit 16, nat_lit 240, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 64, nat_lit 1168335699985, nat_lit 96, nat_lit 412344254481, nat_lit 32, nat_lit 80, nat_lit 48, nat_lit 256, nat_lit 2490402, nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226],
  [nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 64, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 128, nat_lit 1168335699985, nat_lit 160, nat_lit 412344254481, nat_lit 96, nat_lit 144, nat_lit 112, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 176],
  [nat_lit 272, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 96, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 32, nat_lit 1168335699985, nat_lit 256, nat_lit 412344254481, nat_lit 64, nat_lit 16, nat_lit 48, nat_lit 112, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 16, nat_lit 1168335699985, nat_lit 240, nat_lit 412344254481, nat_lit 48, nat_lit 224, nat_lit 32, nat_lit 96, nat_lit 2490402, nat_lit 2490418, nat_lit 256, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 80, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 296354850],
  [nat_lit 6528350421129, nat_lit 80, nat_lit 1168335699985, nat_lit 48, nat_lit 412344254481, nat_lit 112, nat_lit 64, nat_lit 96, nat_lit 160, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 128, nat_lit 144, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905],
  [nat_lit 2490402, nat_lit 2490418, nat_lit 96, nat_lit 307, nat_lit 14942226, nat_lit 208, nat_lit 224, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 48, nat_lit 4981010, nat_lit 80, nat_lit 412344254481, nat_lit 16, nat_lit 64, nat_lit 32, nat_lit 240],
  [nat_lit 64, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 192, nat_lit 1168335699985, nat_lit 224, nat_lit 412344254481, nat_lit 32, nat_lit 208, nat_lit 16, nat_lit 80, nat_lit 2490402, nat_lit 2490418, nat_lit 240, nat_lit 307, nat_lit 14942226, nat_lit 48],
  [nat_lit 80, nat_lit 128, nat_lit 96, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 160, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 112, nat_lit 1168335699985, nat_lit 144, nat_lit 412344254481],
  [nat_lit 208, nat_lit 412344254481, nat_lit 16, nat_lit 192, nat_lit 160, nat_lit 64, nat_lit 2490402, nat_lit 2490418, nat_lit 224, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48, nat_lit 42336418, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 176, nat_lit 1168335699985],
  [nat_lit 1168335699985, nat_lit 48, nat_lit 412344254481, nat_lit 112, nat_lit 64, nat_lit 96, nat_lit 160, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 128, nat_lit 144, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 80],
  [nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 112, nat_lit 128, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 296354850, nat_lit 64, nat_lit 1168335699985, nat_lit 32, nat_lit 412344254481, nat_lit 96, nat_lit 48, nat_lit 80, nat_lit 144, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 2490418, nat_lit 64, nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 16, nat_lit 1168335699985, nat_lit 48, nat_lit 412344254481, nat_lit 160, nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402],
  [nat_lit 6528350421129, nat_lit 96, nat_lit 4981010, nat_lit 128, nat_lit 412344254481, nat_lit 64, nat_lit 112, nat_lit 80, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 144, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 32, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905],
  [nat_lit 343612325905, nat_lit 6528350421129, nat_lit 32, nat_lit 1168335699985, nat_lit 64, nat_lit 412344254481, nat_lit 176, nat_lit 48, nat_lit 16, nat_lit 224, nat_lit 2490402, nat_lit 2490418, nat_lit 80, nat_lit 307, nat_lit 14942226, nat_lit 192, nat_lit 208, nat_lit 6528350421033, nat_lit 4980754],
  [nat_lit 42336418, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 96, nat_lit 32375026, nat_lit 16, nat_lit 412344254481, nat_lit 128, nat_lit 80, nat_lit 112, nat_lit 176, nat_lit 2490402, nat_lit 2490418, nat_lit 32, nat_lit 307, nat_lit 14942226, nat_lit 144, nat_lit 160],
  [nat_lit 16, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 80, nat_lit 32375026, nat_lit 112, nat_lit 412344254481, nat_lit 48, nat_lit 96, nat_lit 64, nat_lit 272, nat_lit 2490402, nat_lit 2490418, nat_lit 128, nat_lit 307, nat_lit 14942226, nat_lit 32],
  [nat_lit 32, nat_lit 80, nat_lit 48, nat_lit 256, nat_lit 2490402, nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 240, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 64, nat_lit 32375026, nat_lit 96, nat_lit 412344254481],
  [nat_lit 412344254481, nat_lit 96, nat_lit 144, nat_lit 112, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 176, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 64, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 128, nat_lit 32375026, nat_lit 160],
  [nat_lit 14942226, nat_lit 64, nat_lit 80, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 16, nat_lit 4981010, nat_lit 240, nat_lit 412344254481, nat_lit 48, nat_lit 224, nat_lit 32, nat_lit 96, nat_lit 2490402, nat_lit 2490418, nat_lit 256, nat_lit 307],
  [nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 32, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 160, nat_lit 32375026, nat_lit 192, nat_lit 412344254481, nat_lit 128, nat_lit 176, nat_lit 144, nat_lit 48, nat_lit 2490402, nat_lit 2490418, nat_lit 208],
  [nat_lit 2490418, nat_lit 64, nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 16, nat_lit 32375026, nat_lit 48, nat_lit 412344254481, nat_lit 160, nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402],
  [nat_lit 137471328497, nat_lit 32, nat_lit 32375026, nat_lit 256, nat_lit 412344254481, nat_lit 64, nat_lit 16, nat_lit 48, nat_lit 112, nat_lit 2490402, nat_lit 2490418, nat_lit 272, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 96, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905]]
theorem salez6L3C44_ok : levelOK 2042040 19 salez6ListedT salez6Q true salez6L3C44P salez6L3C44S salez6L3C44G = true := by
  decide +kernel
noncomputable def salez6L3C44O : List Nat := ([] : List Nat)
theorem salez6L3C44_open : opens 2042040 salez6L3C44P salez6L3C44G = salez6L3C44O := by
  decide +kernel

theorem salez6L3C44_cov3 : Covers 2042040 38798760 salez6Side
    salez6L3C44P
    salez6L3C44O :=
  (levelOK_covers_of (by decide) (by decide) (fun _ hs _ => hs) salez6L3C44_ok salez6L3C44_open)

noncomputable def salez6L3C45S : List Nat := [
  nat_lit 845497, nat_lit 605257, nat_lit 1566217, nat_lit 485137, nat_lit 1806457, nat_lit 1926577, nat_lit 725377, nat_lit 1686337, nat_lit 41617, nat_lit 882457, nat_lit 1843417, nat_lit 1002577,
  nat_lit 762337, nat_lit 1723297, nat_lit 642217, nat_lit 1963537, nat_lit 1316737, nat_lit 1076497, nat_lit 2037457, nat_lit 956377, nat_lit 235657, nat_lit 355777, nat_lit 1196617, nat_lit 115537,
  nat_lit 482617, nat_lit 1443577, nat_lit 602737, nat_lit 362497, nat_lit 1323457, nat_lit 242377, nat_lit 1563697]
noncomputable def salez6L3C45P : List Nat := [
  66049, 186169, 426409, 546529, 786769, 1267249, 1387369, 1867849, 324769, 444889, 925369, 1165609,
  1285729, 1525969, 1646089, 1886329, 223129, 343249, 583489, 703609, 943849, 1424329, 1544449, 2024929,
  2209, 482689, 722929, 843049, 1083289, 1203409, 1443649]
noncomputable def salez6L3C45G : List (List Nat) := [
  [nat_lit 192, nat_lit 160, nat_lit 64, nat_lit 2490402, nat_lit 2490418, nat_lit 224, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 176, nat_lit 1168335699985, nat_lit 208, nat_lit 412344254481, nat_lit 16],
  [nat_lit 32, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 296354850, nat_lit 160, nat_lit 1168335699985, nat_lit 192, nat_lit 412344254481, nat_lit 128, nat_lit 176, nat_lit 144, nat_lit 48, nat_lit 2490402, nat_lit 2490418, nat_lit 208, nat_lit 307, nat_lit 14942226, nat_lit 16],
  [nat_lit 80, nat_lit 96, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 32, nat_lit 1168335699985, nat_lit 256, nat_lit 412344254481, nat_lit 64, nat_lit 16, nat_lit 48, nat_lit 112, nat_lit 2490402, nat_lit 2490418, nat_lit 272, nat_lit 307, nat_lit 14942226],
  [nat_lit 412344254481, nat_lit 144, nat_lit 16, nat_lit 128, nat_lit 192, nat_lit 2490402, nat_lit 2490418, nat_lit 48, nat_lit 307, nat_lit 14942226, nat_lit 160, nat_lit 176, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 112, nat_lit 4981010, nat_lit 32],
  [nat_lit 16, nat_lit 412344254481, nat_lit 80, nat_lit 32, nat_lit 64, nat_lit 128, nat_lit 2490402, nat_lit 2490418, nat_lit 288, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 112, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 48, nat_lit 1168335699985],
  [nat_lit 96, nat_lit 1168335699985, nat_lit 128, nat_lit 412344254481, nat_lit 64, nat_lit 112, nat_lit 80, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 144, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 32, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129],
  [nat_lit 2490418, nat_lit 64, nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 16, nat_lit 64749842, nat_lit 48, nat_lit 412344254481, nat_lit 160, nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402],
  [nat_lit 272, nat_lit 2490402, nat_lit 2490418, nat_lit 128, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 16, nat_lit 42336418, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 80, nat_lit 1168335699985, nat_lit 112, nat_lit 412344254481, nat_lit 48, nat_lit 96, nat_lit 64],
  [nat_lit 1168335699985, nat_lit 96, nat_lit 412344254481, nat_lit 32, nat_lit 80, nat_lit 48, nat_lit 256, nat_lit 2490402, nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 240, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 64],
  [nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 128, nat_lit 144, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 68784226577, nat_lit 80, nat_lit 1168335699985, nat_lit 48, nat_lit 412344254481, nat_lit 112, nat_lit 64, nat_lit 96, nat_lit 160, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 2490402, nat_lit 2490418, nat_lit 80, nat_lit 307, nat_lit 14942226, nat_lit 192, nat_lit 208, nat_lit 42336418, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 32, nat_lit 1168335699985, nat_lit 64, nat_lit 412344254481, nat_lit 176, nat_lit 48, nat_lit 16, nat_lit 224],
  [nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 176, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 64, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 128, nat_lit 1168335699985, nat_lit 160, nat_lit 412344254481, nat_lit 96, nat_lit 144, nat_lit 112],
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 296354850, nat_lit 112, nat_lit 1168335699985, nat_lit 144, nat_lit 412344254481, nat_lit 80, nat_lit 128, nat_lit 96, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 160, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 127008978],
  [nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 176, nat_lit 1168335699985, nat_lit 208, nat_lit 412344254481, nat_lit 16, nat_lit 192, nat_lit 160, nat_lit 64, nat_lit 2490402, nat_lit 2490418, nat_lit 224, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48],
  [nat_lit 48, nat_lit 80, nat_lit 144, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 112, nat_lit 128, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 64, nat_lit 4981010, nat_lit 32, nat_lit 412344254481, nat_lit 96],
  [nat_lit 32, nat_lit 208, nat_lit 16, nat_lit 80, nat_lit 2490402, nat_lit 2490418, nat_lit 240, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 64, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 192, nat_lit 1168335699985, nat_lit 224, nat_lit 412344254481],
  [nat_lit 2490402, nat_lit 2490418, nat_lit 80, nat_lit 307, nat_lit 14942226, nat_lit 192, nat_lit 208, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 32, nat_lit 64749586, nat_lit 64, nat_lit 412344254481, nat_lit 176, nat_lit 48, nat_lit 16, nat_lit 224],
  [nat_lit 343612325905, nat_lit 296354850, nat_lit 16, nat_lit 64749586, nat_lit 48, nat_lit 412344254481, nat_lit 160, nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402, nat_lit 2490418, nat_lit 64, nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192, nat_lit 6528350421033, nat_lit 4980754],
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 80, nat_lit 64749586, nat_lit 112, nat_lit 412344254481, nat_lit 48, nat_lit 96, nat_lit 64, nat_lit 272, nat_lit 2490402, nat_lit 2490418, nat_lit 128, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 16, nat_lit 6528350421033],
  [nat_lit 144, nat_lit 48, nat_lit 2490402, nat_lit 2490418, nat_lit 208, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 32, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 160, nat_lit 64749586, nat_lit 192, nat_lit 412344254481, nat_lit 128, nat_lit 176],
  [nat_lit 128, nat_lit 96, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 160, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 112, nat_lit 64749586, nat_lit 144, nat_lit 412344254481, nat_lit 80],
  [nat_lit 412344254481, nat_lit 112, nat_lit 64, nat_lit 96, nat_lit 160, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 128, nat_lit 144, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 80, nat_lit 64749586, nat_lit 48],
  [nat_lit 14942226, nat_lit 32, nat_lit 48, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 176, nat_lit 64749586, nat_lit 208, nat_lit 412344254481, nat_lit 16, nat_lit 192, nat_lit 160, nat_lit 64, nat_lit 2490402, nat_lit 2490418, nat_lit 224, nat_lit 307],
  [nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 112, nat_lit 128, nat_lit 42336418, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 64, nat_lit 64749586, nat_lit 32, nat_lit 412344254481, nat_lit 96, nat_lit 48, nat_lit 80, nat_lit 144, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 48, nat_lit 80, nat_lit 144, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 112, nat_lit 128, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 64, nat_lit 32375026, nat_lit 32, nat_lit 137445638449, nat_lit 96],
  [nat_lit 6528350421193, nat_lit 160, nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402, nat_lit 2490418, nat_lit 64, nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 16, nat_lit 32375026, nat_lit 48],
  [nat_lit 144, nat_lit 6528350421193, nat_lit 80, nat_lit 128, nat_lit 96, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 160, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 112, nat_lit 32375026],
  [nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 32, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 96, nat_lit 32375026, nat_lit 128, nat_lit 6528350421193, nat_lit 64, nat_lit 112, nat_lit 80, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 144],
  [nat_lit 208, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 32, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 160, nat_lit 32375026, nat_lit 192, nat_lit 206200766625, nat_lit 128, nat_lit 176, nat_lit 144, nat_lit 48, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 48, nat_lit 4981010, nat_lit 16, nat_lit 6528350421193, nat_lit 80, nat_lit 32, nat_lit 64, nat_lit 128, nat_lit 2490402, nat_lit 2490418, nat_lit 288, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 112, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497],
  [nat_lit 137471328497, nat_lit 176, nat_lit 32375026, nat_lit 208, nat_lit 6528350421193, nat_lit 16, nat_lit 192, nat_lit 160, nat_lit 64, nat_lit 2490402, nat_lit 2490418, nat_lit 224, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905]]
theorem salez6L3C45_ok : levelOK 2042040 19 salez6ListedT salez6Q true salez6L3C45P salez6L3C45S salez6L3C45G = true := by
  decide +kernel
noncomputable def salez6L3C45O : List Nat := ([] : List Nat)
theorem salez6L3C45_open : opens 2042040 salez6L3C45P salez6L3C45G = salez6L3C45O := by
  decide +kernel

theorem salez6L3C45_cov3 : Covers 2042040 38798760 salez6Side
    salez6L3C45P
    salez6L3C45O :=
  (levelOK_covers_of (by decide) (by decide) (fun _ hs _ => hs) salez6L3C45_ok salez6L3C45_open)

noncomputable def salez6L3C46S : List Nat := [
  nat_lit 1683817]
noncomputable def salez6L3C46P : List Nat := [
  1924129]
noncomputable def salez6L3C46G : List (List Nat) := [
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 32, nat_lit 32375026, nat_lit 64, nat_lit 6528350421193, nat_lit 176, nat_lit 48, nat_lit 16, nat_lit 224, nat_lit 2490402, nat_lit 2490418, nat_lit 80, nat_lit 307, nat_lit 14942226, nat_lit 192, nat_lit 208, nat_lit 27394066]]
theorem salez6L3C46_ok : levelOK 2042040 19 salez6ListedT salez6Q true salez6L3C46P salez6L3C46S salez6L3C46G = true := by
  decide +kernel
noncomputable def salez6L3C46O : List Nat := ([] : List Nat)
theorem salez6L3C46_open : opens 2042040 salez6L3C46P salez6L3C46G = salez6L3C46O := by
  decide +kernel

theorem salez6L3C46_cov3 : Covers 2042040 38798760 salez6Side
    salez6L3C46P
    salez6L3C46O :=
  (levelOK_covers_of (by decide) (by decide) (fun _ hs _ => hs) salez6L3C46_ok salez6L3C46_open)

noncomputable def salez6L3C47S : List Nat := [
  nat_lit 1129417, nat_lit 288577, nat_lit 48337, nat_lit 1009297, nat_lit 1970257, nat_lit 1249537, nat_lit 1369657, nat_lit 168457, nat_lit 1406617, nat_lit 1526737, nat_lit 325537, nat_lit 1286497,
  nat_lit 445657, nat_lit 205417, nat_lit 1166377, nat_lit 85297, nat_lit 1600657, nat_lit 759817, nat_lit 519577, nat_lit 1480537, nat_lit 399457, nat_lit 1720777, nat_lit 1840897, nat_lit 639697,
  nat_lit 1092457, nat_lit 1212577, nat_lit 11377, nat_lit 972337, nat_lit 131497, nat_lit 1933297, nat_lit 852217]
noncomputable def salez6L3C47P : List Nat := [
  11449, 251689, 371809, 612049, 732169, 972409, 1452889, 1573009, 29929, 510409, 630529, 1111009,
  1351249, 1471369, 1711609, 1831729, 168529, 408769, 528889, 769129, 889249, 1129489, 1609969, 1730089,
  187009, 667489, 787609, 1268089, 1508329, 1628449, 1868689]
noncomputable def salez6L3C47G : List (List Nat) := [
  [nat_lit 64, nat_lit 48, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 112, nat_lit 1168335699985, nat_lit 144, nat_lit 6528350421193, nat_lit 80, nat_lit 128, nat_lit 96, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 160, nat_lit 307, nat_lit 14942226],
  [nat_lit 14942226, nat_lit 64, nat_lit 80, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 16, nat_lit 1168335699985, nat_lit 240, nat_lit 6528350421193, nat_lit 48, nat_lit 224, nat_lit 32, nat_lit 96, nat_lit 2490402, nat_lit 2490418, nat_lit 256, nat_lit 307],
  [nat_lit 224, nat_lit 6528350421193, nat_lit 32, nat_lit 208, nat_lit 16, nat_lit 80, nat_lit 2490402, nat_lit 2490418, nat_lit 240, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 64, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 192, nat_lit 1168335699985],
  [nat_lit 1168335699985, nat_lit 32, nat_lit 206200766625, nat_lit 96, nat_lit 48, nat_lit 80, nat_lit 144, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 112, nat_lit 128, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 64],
  [nat_lit 64, nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 68883841297, nat_lit 16, nat_lit 4981010, nat_lit 48, nat_lit 6528350421193, nat_lit 160, nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 128, nat_lit 144, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 80, nat_lit 1168335699985, nat_lit 48, nat_lit 137565962449, nat_lit 112, nat_lit 64, nat_lit 96, nat_lit 160, nat_lit 2490402],
  [nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 176, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 64, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 128, nat_lit 1168335699985, nat_lit 160, nat_lit 6528350421193, nat_lit 96, nat_lit 144, nat_lit 112],
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 48, nat_lit 64749842, nat_lit 80, nat_lit 137445638449, nat_lit 16, nat_lit 64, nat_lit 32, nat_lit 240, nat_lit 2490402, nat_lit 2490418, nat_lit 96, nat_lit 307, nat_lit 14942226, nat_lit 208, nat_lit 224, nat_lit 27394066],
  [nat_lit 272, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 96, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 2136735762, nat_lit 32, nat_lit 1168335699985, nat_lit 256, nat_lit 6528350421193, nat_lit 64, nat_lit 16, nat_lit 48, nat_lit 112, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 2490402, nat_lit 2490418, nat_lit 128, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 16, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 2136735762, nat_lit 80, nat_lit 1168335699985, nat_lit 112, nat_lit 6528350421193, nat_lit 48, nat_lit 96, nat_lit 64, nat_lit 272],
  [nat_lit 343612325905, nat_lit 68784226577, nat_lit 112, nat_lit 1168335699985, nat_lit 32, nat_lit 137445638449, nat_lit 144, nat_lit 16, nat_lit 128, nat_lit 192, nat_lit 2490402, nat_lit 2490418, nat_lit 48, nat_lit 307, nat_lit 14942226, nat_lit 160, nat_lit 176, nat_lit 27394066, nat_lit 4980754],
  [nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 2136735762, nat_lit 64, nat_lit 1168335699985, nat_lit 96, nat_lit 6528350421193, nat_lit 32, nat_lit 80, nat_lit 48, nat_lit 256, nat_lit 2490402, nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 240],
  [nat_lit 32, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 160, nat_lit 1168335699985, nat_lit 192, nat_lit 6528350421193, nat_lit 128, nat_lit 176, nat_lit 144, nat_lit 48, nat_lit 2490402, nat_lit 2490418, nat_lit 208, nat_lit 307, nat_lit 14942226, nat_lit 16],
  [nat_lit 112, nat_lit 160, nat_lit 128, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 192, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 16, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 2136735762, nat_lit 144, nat_lit 1168335699985, nat_lit 176, nat_lit 6528350421193],
  [nat_lit 206200766625, nat_lit 48, nat_lit 224, nat_lit 32, nat_lit 96, nat_lit 2490402, nat_lit 2490418, nat_lit 256, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 80, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 2136735762, nat_lit 16, nat_lit 1168335699985, nat_lit 240],
  [nat_lit 14942226, nat_lit 144, nat_lit 160, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 2136735762, nat_lit 96, nat_lit 4981010, nat_lit 16, nat_lit 6528350421193, nat_lit 128, nat_lit 80, nat_lit 112, nat_lit 176, nat_lit 2490402, nat_lit 2490418, nat_lit 32, nat_lit 307],
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 80, nat_lit 64749586, nat_lit 48, nat_lit 137446424785, nat_lit 112, nat_lit 64, nat_lit 96, nat_lit 160, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 128, nat_lit 144, nat_lit 27394066],
  [nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 64, nat_lit 64749586, nat_lit 96, nat_lit 137446424785, nat_lit 32, nat_lit 80, nat_lit 48, nat_lit 256, nat_lit 2490402, nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 240],
  [nat_lit 64, nat_lit 32, nat_lit 240, nat_lit 2490402, nat_lit 2490418, nat_lit 96, nat_lit 307, nat_lit 14942226, nat_lit 208, nat_lit 224, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 48, nat_lit 64749586, nat_lit 80, nat_lit 137446424785, nat_lit 16],
  [nat_lit 80, nat_lit 128, nat_lit 96, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 160, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 112, nat_lit 64749586, nat_lit 144, nat_lit 137446424785],
  [nat_lit 48, nat_lit 64, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 68883841297, nat_lit 192, nat_lit 64749586, nat_lit 224, nat_lit 137446424785, nat_lit 32, nat_lit 208, nat_lit 16, nat_lit 80, nat_lit 2490402, nat_lit 2490418, nat_lit 240, nat_lit 307, nat_lit 14942226],
  [nat_lit 14942226, nat_lit 80, nat_lit 64, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 128, nat_lit 64749586, nat_lit 160, nat_lit 137446424785, nat_lit 96, nat_lit 144, nat_lit 112, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 176, nat_lit 307],
  [nat_lit 32, nat_lit 307, nat_lit 14942226, nat_lit 144, nat_lit 160, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 96, nat_lit 64749586, nat_lit 16, nat_lit 137446424785, nat_lit 128, nat_lit 80, nat_lit 112, nat_lit 176, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 16, nat_lit 64749586, nat_lit 240, nat_lit 137446424785, nat_lit 48, nat_lit 224, nat_lit 32, nat_lit 96, nat_lit 2490402, nat_lit 2490418, nat_lit 256, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 80, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129],
  [nat_lit 176, nat_lit 192, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 16, nat_lit 1168335699985, nat_lit 48, nat_lit 6528350421193, nat_lit 160, nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402, nat_lit 2490418, nat_lit 64, nat_lit 307, nat_lit 14942226],
  [nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 176, nat_lit 1168335699985, nat_lit 208, nat_lit 6528350421193, nat_lit 16, nat_lit 192, nat_lit 160, nat_lit 64, nat_lit 2490402, nat_lit 2490418, nat_lit 224],
  [nat_lit 1168335699985, nat_lit 128, nat_lit 137445638449, nat_lit 64, nat_lit 112, nat_lit 80, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 144, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 32, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 96],
  [nat_lit 6528350421129, nat_lit 160, nat_lit 1168335699985, nat_lit 192, nat_lit 6528350421193, nat_lit 128, nat_lit 176, nat_lit 144, nat_lit 48, nat_lit 2490402, nat_lit 2490418, nat_lit 208, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 32, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905],
  [nat_lit 343612325905, nat_lit 68724457745, nat_lit 64, nat_lit 1168335699985, nat_lit 32, nat_lit 6528350421193, nat_lit 96, nat_lit 48, nat_lit 80, nat_lit 144, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 112, nat_lit 128, nat_lit 27394066, nat_lit 4980754],
  [nat_lit 112, nat_lit 2490402, nat_lit 2490418, nat_lit 272, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 96, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 32, nat_lit 1168335699985, nat_lit 256, nat_lit 6528350421193, nat_lit 64, nat_lit 16, nat_lit 48],
  [nat_lit 128, nat_lit 192, nat_lit 2490402, nat_lit 2490418, nat_lit 48, nat_lit 307, nat_lit 14942226, nat_lit 160, nat_lit 176, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 112, nat_lit 1168335699985, nat_lit 32, nat_lit 206200766625, nat_lit 144, nat_lit 16]]
theorem salez6L3C47_ok : levelOK 2042040 19 salez6ListedT salez6Q true salez6L3C47P salez6L3C47S salez6L3C47G = true := by
  decide +kernel
noncomputable def salez6L3C47O : List Nat := ([] : List Nat)
theorem salez6L3C47_open : opens 2042040 salez6L3C47P salez6L3C47G = salez6L3C47O := by
  decide +kernel

theorem salez6L3C47_cov3 : Covers 2042040 38798760 salez6Side
    salez6L3C47P
    salez6L3C47O :=
  (levelOK_covers_of (by decide) (by decide) (fun _ hs _ => hs) salez6L3C47_ok salez6L3C47_open)

noncomputable def salez6L3C48S : List Nat := [
  nat_lit 1813177, nat_lit 1055497, nat_lit 1896337, nat_lit 815257, nat_lit 2016457, nat_lit 1776217, nat_lit 695137, nat_lit 1656097, nat_lit 935377, nat_lit 635497, nat_lit 755617, nat_lit 1596457,
  nat_lit 515377, nat_lit 1716577, nat_lit 1476337, nat_lit 395257, nat_lit 1356217, nat_lit 441457, nat_lit 1282297, nat_lit 201217, nat_lit 1402417, nat_lit 1162177, nat_lit 81097, nat_lit 1042057,
  nat_lit 321337, nat_lit 1559497, nat_lit 1319257, nat_lit 238177, nat_lit 1199137, nat_lit 478417, nat_lit 598537]
noncomputable def salez6L3C48P : List Nat := [
  1988809, 196249, 316369, 796849, 1037089, 1157209, 1397449, 1517569, 1757809, 144169, 624649, 744769,
  1225249, 1465489, 1585609, 1825849, 1945969, 153409, 273529, 754009, 994249, 1114369, 1354609, 1474729,
  1714969, 51769, 171889, 412129, 532249, 772489, 1252969]
noncomputable def salez6L3C48G : List (List Nat) := [
  [nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 68883841297, nat_lit 64, nat_lit 4981010, nat_lit 96, nat_lit 6528350421193, nat_lit 32, nat_lit 80, nat_lit 48, nat_lit 256, nat_lit 2490402, nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 240],
  [nat_lit 256, nat_lit 6528350421193, nat_lit 64, nat_lit 16, nat_lit 48, nat_lit 112, nat_lit 2490402, nat_lit 2490418, nat_lit 272, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 96, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 32, nat_lit 1168335699985],
  [nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 64, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 128, nat_lit 1168335699985, nat_lit 160, nat_lit 137445638449, nat_lit 96, nat_lit 144, nat_lit 112, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 176],
  [nat_lit 2490418, nat_lit 256, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 80, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 16, nat_lit 1168335699985, nat_lit 240, nat_lit 6054084642, nat_lit 48, nat_lit 224, nat_lit 32, nat_lit 96, nat_lit 2490402],
  [nat_lit 2490402, nat_lit 2490418, nat_lit 32, nat_lit 307, nat_lit 14942226, nat_lit 144, nat_lit 160, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 96, nat_lit 1168335699985, nat_lit 16, nat_lit 6528350421193, nat_lit 128, nat_lit 80, nat_lit 112, nat_lit 176],
  [nat_lit 343612325905, nat_lit 6528350421129, nat_lit 80, nat_lit 1168335699985, nat_lit 48, nat_lit 6528350421193, nat_lit 112, nat_lit 64, nat_lit 96, nat_lit 160, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 128, nat_lit 144, nat_lit 27394066, nat_lit 4980754],
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 48, nat_lit 1168335699985, nat_lit 80, nat_lit 206200766625, nat_lit 16, nat_lit 64, nat_lit 32, nat_lit 240, nat_lit 2490402, nat_lit 2490418, nat_lit 96, nat_lit 307, nat_lit 14942226, nat_lit 208, nat_lit 224, nat_lit 27394066],
  [nat_lit 96, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 160, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 68883841297, nat_lit 112, nat_lit 4981010, nat_lit 144, nat_lit 6528350421193, nat_lit 80, nat_lit 128],
  [nat_lit 80, nat_lit 48, nat_lit 256, nat_lit 2490402, nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 240, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 64, nat_lit 1168335699985, nat_lit 96, nat_lit 6528350421193, nat_lit 32],
  [nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 176, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 64, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 128, nat_lit 32375026, nat_lit 160, nat_lit 6528350421193, nat_lit 96, nat_lit 144, nat_lit 112],
  [nat_lit 80, nat_lit 112, nat_lit 176, nat_lit 2490402, nat_lit 2490418, nat_lit 32, nat_lit 307, nat_lit 14942226, nat_lit 144, nat_lit 160, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 96, nat_lit 32375026, nat_lit 16, nat_lit 6528350421193, nat_lit 128],
  [nat_lit 64, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 192, nat_lit 32375026, nat_lit 224, nat_lit 137445638449, nat_lit 32, nat_lit 208, nat_lit 16, nat_lit 80, nat_lit 2490402, nat_lit 2490418, nat_lit 240, nat_lit 307, nat_lit 14942226, nat_lit 48],
  [nat_lit 14942226, nat_lit 128, nat_lit 144, nat_lit 42336418, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 80, nat_lit 32375026, nat_lit 48, nat_lit 6528350421193, nat_lit 112, nat_lit 64, nat_lit 96, nat_lit 160, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307],
  [nat_lit 307, nat_lit 14942226, nat_lit 208, nat_lit 224, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 48, nat_lit 32375026, nat_lit 80, nat_lit 6528350421193, nat_lit 16, nat_lit 64, nat_lit 32, nat_lit 240, nat_lit 2490402, nat_lit 2490418, nat_lit 96],
  [nat_lit 32375026, nat_lit 64, nat_lit 6528350421193, nat_lit 176, nat_lit 48, nat_lit 16, nat_lit 224, nat_lit 2490402, nat_lit 2490418, nat_lit 80, nat_lit 307, nat_lit 14942226, nat_lit 192, nat_lit 208, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 32],
  [nat_lit 112, nat_lit 32375026, nat_lit 144, nat_lit 206200766625, nat_lit 80, nat_lit 128, nat_lit 96, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 160, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497],
  [nat_lit 2490418, nat_lit 224, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 176, nat_lit 4981010, nat_lit 208, nat_lit 6528350421193, nat_lit 16, nat_lit 192, nat_lit 160, nat_lit 64, nat_lit 2490402],
  [nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 80, nat_lit 1168335699985, nat_lit 112, nat_lit 6528350421193, nat_lit 48, nat_lit 96, nat_lit 64, nat_lit 272, nat_lit 2490402, nat_lit 2490418, nat_lit 128, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 16],
  [nat_lit 80, nat_lit 112, nat_lit 176, nat_lit 2490402, nat_lit 2490418, nat_lit 32, nat_lit 307, nat_lit 14942226, nat_lit 144, nat_lit 160, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 96, nat_lit 64749842, nat_lit 16, nat_lit 137445638449, nat_lit 128],
  [nat_lit 6528350421193, nat_lit 32, nat_lit 80, nat_lit 48, nat_lit 256, nat_lit 2490402, nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 240, nat_lit 42336418, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 64, nat_lit 1168335699985, nat_lit 96],
  [nat_lit 176, nat_lit 6528350421193, nat_lit 112, nat_lit 160, nat_lit 128, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 192, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 16, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 144, nat_lit 1168335699985],
  [nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 64, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 128, nat_lit 1168335699985, nat_lit 160, nat_lit 6528350421193, nat_lit 96, nat_lit 144, nat_lit 112, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 176],
  [nat_lit 256, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 80, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 16, nat_lit 1168335699985, nat_lit 240, nat_lit 206200766625, nat_lit 48, nat_lit 224, nat_lit 32, nat_lit 96, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 80, nat_lit 4981010, nat_lit 48, nat_lit 6528350421193, nat_lit 112, nat_lit 64, nat_lit 96, nat_lit 160, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 128, nat_lit 144, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129],
  [nat_lit 6528350421129, nat_lit 32, nat_lit 1168335699985, nat_lit 256, nat_lit 137565962449, nat_lit 64, nat_lit 16, nat_lit 48, nat_lit 112, nat_lit 2490402, nat_lit 2490418, nat_lit 272, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 96, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905],
  [nat_lit 6528350421193, nat_lit 64, nat_lit 112, nat_lit 80, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 144, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 32, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 96, nat_lit 1168335699985, nat_lit 128],
  [nat_lit 14942226, nat_lit 32, nat_lit 16, nat_lit 127008978, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 80, nat_lit 1168335699985, nat_lit 112, nat_lit 6528350421193, nat_lit 48, nat_lit 96, nat_lit 64, nat_lit 272, nat_lit 2490402, nat_lit 2490418, nat_lit 128, nat_lit 307],
  [nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 32, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 160, nat_lit 1168335699985, nat_lit 192, nat_lit 206200766625, nat_lit 128, nat_lit 176, nat_lit 144, nat_lit 48, nat_lit 2490402, nat_lit 2490418, nat_lit 208],
  [nat_lit 4981010, nat_lit 256, nat_lit 6528350421193, nat_lit 64, nat_lit 16, nat_lit 48, nat_lit 112, nat_lit 2490402, nat_lit 2490418, nat_lit 272, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 96, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 32],
  [nat_lit 176, nat_lit 1168335699985, nat_lit 208, nat_lit 6528350421193, nat_lit 16, nat_lit 192, nat_lit 160, nat_lit 64, nat_lit 2490402, nat_lit 2490418, nat_lit 224, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129],
  [nat_lit 343612325905, nat_lit 6528350421129, nat_lit 32, nat_lit 1168335699985, nat_lit 64, nat_lit 6528350421193, nat_lit 176, nat_lit 48, nat_lit 16, nat_lit 224, nat_lit 2490402, nat_lit 2490418, nat_lit 80, nat_lit 307, nat_lit 14942226, nat_lit 192, nat_lit 208, nat_lit 6528350421033, nat_lit 4980754]]
theorem salez6L3C48_ok : levelOK 2042040 19 salez6ListedT salez6Q true salez6L3C48P salez6L3C48S salez6L3C48G = true := by
  decide +kernel
noncomputable def salez6L3C48O : List Nat := ([] : List Nat)
theorem salez6L3C48_open : opens 2042040 salez6L3C48P salez6L3C48G = salez6L3C48O := by
  decide +kernel

theorem salez6L3C48_cov3 : Covers 2042040 38798760 salez6Side
    salez6L3C48P
    salez6L3C48O :=
  (levelOK_covers_of (by decide) (by decide) (fun _ hs _ => hs) salez6L3C48_ok salez6L3C48_open)

noncomputable def salez6L3C49S : List Nat := [
  nat_lit 1439377, nat_lit 358297, nat_lit 912697, nat_lit 1753537, nat_lit 672457, nat_lit 1873657, nat_lit 1633417, nat_lit 552337, nat_lit 1513297, nat_lit 792577, nat_lit 1245337, nat_lit 1005097,
  nat_lit 1966057, nat_lit 884977, nat_lit 164257, nat_lit 284377, nat_lit 1125217, nat_lit 44137, nat_lit 1808977, nat_lit 727897, nat_lit 7177, nat_lit 127297, nat_lit 968137, nat_lit 1929097,
  nat_lit 1088257, nat_lit 848017, nat_lit 729577, nat_lit 1930777, nat_lit 1690537, nat_lit 609457, nat_lit 1570417]
noncomputable def salez6L3C49P : List Nat := [
  1373089, 1853569, 310489, 430609, 911089, 1151329, 1271449, 1511689, 1631809, 1872049, 208849, 328969,
  569209, 689329, 929569, 1410049, 1530169, 2010649, 97969, 218089, 458329, 938809, 1058929, 1539409,
  1779649, 1899769, 368449, 608689, 728809, 969049, 1089169]
noncomputable def salez6L3C49G : List (List Nat) := [
  [nat_lit 128, nat_lit 2490402, nat_lit 2490418, nat_lit 288, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 112, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 68784226577, nat_lit 48, nat_lit 1168335699985, nat_lit 16, nat_lit 137445638449, nat_lit 80, nat_lit 32, nat_lit 64],
  [nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402, nat_lit 2490418, nat_lit 64, nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192, nat_lit 42336418, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 16, nat_lit 1168335699985, nat_lit 48, nat_lit 6528350421193, nat_lit 160],
  [nat_lit 6528350421129, nat_lit 48, nat_lit 64749586, nat_lit 16, nat_lit 137446424785, nat_lit 80, nat_lit 32, nat_lit 64, nat_lit 128, nat_lit 2490402, nat_lit 2490418, nat_lit 288, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 112, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905],
  [nat_lit 2490402, nat_lit 2490418, nat_lit 192, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 16, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 144, nat_lit 64749586, nat_lit 176, nat_lit 137446424785, nat_lit 112, nat_lit 160, nat_lit 128, nat_lit 32],
  [nat_lit 48, nat_lit 112, nat_lit 2490402, nat_lit 2490418, nat_lit 272, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 96, nat_lit 42336418, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 32, nat_lit 64749586, nat_lit 256, nat_lit 137446424785, nat_lit 64, nat_lit 16],
  [nat_lit 16, nat_lit 128, nat_lit 192, nat_lit 2490402, nat_lit 2490418, nat_lit 48, nat_lit 307, nat_lit 14942226, nat_lit 160, nat_lit 176, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 112, nat_lit 64749586, nat_lit 32, nat_lit 137446424785, nat_lit 144],
  [nat_lit 160, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 96, nat_lit 64749586, nat_lit 16, nat_lit 137446424785, nat_lit 128, nat_lit 80, nat_lit 112, nat_lit 176, nat_lit 2490402, nat_lit 2490418, nat_lit 32, nat_lit 307, nat_lit 14942226, nat_lit 144],
  [nat_lit 16, nat_lit 240, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 64, nat_lit 64749586, nat_lit 96, nat_lit 137446424785, nat_lit 32, nat_lit 80, nat_lit 48, nat_lit 256, nat_lit 2490402, nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226],
  [nat_lit 137446424785, nat_lit 96, nat_lit 144, nat_lit 112, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 176, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 64, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 128, nat_lit 64749586, nat_lit 160],
  [nat_lit 112, nat_lit 137446424785, nat_lit 48, nat_lit 96, nat_lit 64, nat_lit 272, nat_lit 2490402, nat_lit 2490418, nat_lit 128, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 16, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 80, nat_lit 64749586],
  [nat_lit 16, nat_lit 80, nat_lit 2490402, nat_lit 2490418, nat_lit 240, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 64, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 192, nat_lit 1168335699985, nat_lit 224, nat_lit 6528350421193, nat_lit 32, nat_lit 208],
  [nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 176, nat_lit 1168335699985, nat_lit 208, nat_lit 6528350421193, nat_lit 16, nat_lit 192, nat_lit 160, nat_lit 64, nat_lit 2490402, nat_lit 2490418, nat_lit 224, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48],
  [nat_lit 112, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 48, nat_lit 1168335699985, nat_lit 16, nat_lit 206200766625, nat_lit 80, nat_lit 32, nat_lit 64, nat_lit 128, nat_lit 2490402, nat_lit 2490418, nat_lit 288, nat_lit 307, nat_lit 14942226, nat_lit 96],
  [nat_lit 160, nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402, nat_lit 2490418, nat_lit 64, nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 16, nat_lit 4981010, nat_lit 48, nat_lit 6528350421193],
  [nat_lit 6528350421193, nat_lit 112, nat_lit 64, nat_lit 96, nat_lit 160, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 128, nat_lit 144, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 80, nat_lit 1168335699985, nat_lit 48],
  [nat_lit 1168335699985, nat_lit 160, nat_lit 6528350421193, nat_lit 96, nat_lit 144, nat_lit 112, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 176, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 64, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 128],
  [nat_lit 80, nat_lit 307, nat_lit 14942226, nat_lit 192, nat_lit 208, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 32, nat_lit 1168335699985, nat_lit 64, nat_lit 137445638449, nat_lit 176, nat_lit 48, nat_lit 16, nat_lit 224, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 2490402, nat_lit 2490418, nat_lit 160, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 112, nat_lit 1168335699985, nat_lit 144, nat_lit 6528350421193, nat_lit 80, nat_lit 128, nat_lit 96, nat_lit 32],
  [nat_lit 80, nat_lit 112, nat_lit 176, nat_lit 2490402, nat_lit 2490418, nat_lit 32, nat_lit 307, nat_lit 14942226, nat_lit 144, nat_lit 160, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 96, nat_lit 1168335699985, nat_lit 16, nat_lit 206200766625, nat_lit 128],
  [nat_lit 240, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 64, nat_lit 4981010, nat_lit 96, nat_lit 6528350421193, nat_lit 32, nat_lit 80, nat_lit 48, nat_lit 256, nat_lit 2490402, nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226, nat_lit 16],
  [nat_lit 176, nat_lit 192, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 16, nat_lit 1168335699985, nat_lit 48, nat_lit 6528350421193, nat_lit 160, nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402, nat_lit 2490418, nat_lit 64, nat_lit 307, nat_lit 14942226],
  [nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 176, nat_lit 1168335699985, nat_lit 208, nat_lit 6528350421193, nat_lit 16, nat_lit 192, nat_lit 160, nat_lit 64, nat_lit 2490402, nat_lit 2490418, nat_lit 224],
  [nat_lit 1168335699985, nat_lit 112, nat_lit 137445638449, nat_lit 48, nat_lit 96, nat_lit 64, nat_lit 272, nat_lit 2490402, nat_lit 2490418, nat_lit 128, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 16, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 80],
  [nat_lit 6528350421129, nat_lit 144, nat_lit 1168335699985, nat_lit 176, nat_lit 6528350421193, nat_lit 112, nat_lit 160, nat_lit 128, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 192, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 16, nat_lit 42336418, nat_lit 4980754, nat_lit 343612325905],
  [nat_lit 343612325905, nat_lit 68724457745, nat_lit 48, nat_lit 1168335699985, nat_lit 16, nat_lit 6528350421193, nat_lit 80, nat_lit 32, nat_lit 64, nat_lit 128, nat_lit 2490402, nat_lit 2490418, nat_lit 288, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 112, nat_lit 6528350421033, nat_lit 4980754],
  [nat_lit 112, nat_lit 2490402, nat_lit 2490418, nat_lit 272, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 96, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 32, nat_lit 1168335699985, nat_lit 256, nat_lit 6528350421193, nat_lit 64, nat_lit 16, nat_lit 48],
  [nat_lit 80, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 144, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 32, nat_lit 42336418, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 96, nat_lit 1168335699985, nat_lit 128, nat_lit 6528350421193, nat_lit 64, nat_lit 112],
  [nat_lit 192, nat_lit 160, nat_lit 64, nat_lit 2490402, nat_lit 2490418, nat_lit 224, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 176, nat_lit 1168335699985, nat_lit 208, nat_lit 6528350421193, nat_lit 16],
  [nat_lit 32, nat_lit 127008978, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 160, nat_lit 1168335699985, nat_lit 192, nat_lit 6528350421193, nat_lit 128, nat_lit 176, nat_lit 144, nat_lit 48, nat_lit 2490402, nat_lit 2490418, nat_lit 208, nat_lit 307, nat_lit 14942226, nat_lit 16],
  [nat_lit 96, nat_lit 112, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 48, nat_lit 1168335699985, nat_lit 16, nat_lit 206200766625, nat_lit 80, nat_lit 32, nat_lit 64, nat_lit 128, nat_lit 2490402, nat_lit 2490418, nat_lit 288, nat_lit 307, nat_lit 14942226],
  [nat_lit 6528350421193, nat_lit 144, nat_lit 16, nat_lit 128, nat_lit 192, nat_lit 2490402, nat_lit 2490418, nat_lit 48, nat_lit 307, nat_lit 14942226, nat_lit 160, nat_lit 176, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 112, nat_lit 4981010, nat_lit 32]]
theorem salez6L3C49_ok : levelOK 2042040 19 salez6ListedT salez6Q true salez6L3C49P salez6L3C49S salez6L3C49G = true := by
  decide +kernel
noncomputable def salez6L3C49O : List Nat := ([] : List Nat)
theorem salez6L3C49_open : opens 2042040 salez6L3C49P salez6L3C49G = salez6L3C49O := by
  decide +kernel

theorem salez6L3C49_cov3 : Covers 2042040 38798760 salez6Side
    salez6L3C49P
    salez6L3C49O :=
  (levelOK_covers_of (by decide) (by decide) (fun _ hs _ => hs) salez6L3C49_ok salez6L3C49_open)

noncomputable def salez6L3C50S : List Nat := [
  nat_lit 849697, nat_lit 969817, nat_lit 1810657, nat_lit 923617, nat_lit 1884577, nat_lit 1163857, nat_lit 1283977, nat_lit 82777, nat_lit 1043737, nat_lit 202897, nat_lit 2004697, nat_lit 1496497,
  nat_lit 415417, nat_lit 1616617, nat_lit 1376377, nat_lit 295297, nat_lit 1256257, nat_lit 535537, nat_lit 655657, nat_lit 258337, nat_lit 1459537, nat_lit 1219297, nat_lit 138217, nat_lit 1099177,
  nat_lit 378457, nat_lit 498577, nat_lit 1339417, nat_lit 1847617, nat_lit 766537, nat_lit 1727497, nat_lit 1006777]
noncomputable def salez6L3C50P : List Nat := [
  1329409, 1809889, 1930009, 26569, 146689, 386929, 867409, 987529, 1468009, 1708249, 1828369, 45049,
  525529, 765769, 885889, 1126129, 1246249, 1486489, 1966969, 54289, 294529, 414649, 654889, 775009,
  1015249, 1495729, 1615849, 100489, 340729, 460849, 701089]
noncomputable def salez6L3C50G : List (List Nat) := [
  [nat_lit 32, nat_lit 6528350421193, nat_lit 96, nat_lit 48, nat_lit 80, nat_lit 144, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 112, nat_lit 128, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 64, nat_lit 1168335699985],
  [nat_lit 112, nat_lit 1168335699985, nat_lit 144, nat_lit 6528350421193, nat_lit 80, nat_lit 128, nat_lit 96, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 160, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129],
  [nat_lit 2490418, nat_lit 64, nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 68784226577, nat_lit 16, nat_lit 1168335699985, nat_lit 48, nat_lit 137445638449, nat_lit 160, nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402],
  [nat_lit 16, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 144, nat_lit 64749586, nat_lit 176, nat_lit 137446424785, nat_lit 112, nat_lit 160, nat_lit 128, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 192, nat_lit 307, nat_lit 14942226, nat_lit 96],
  [nat_lit 48, nat_lit 224, nat_lit 32, nat_lit 96, nat_lit 2490402, nat_lit 2490418, nat_lit 256, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 80, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 16, nat_lit 64749586, nat_lit 240, nat_lit 137446424785],
  [nat_lit 137446424785, nat_lit 128, nat_lit 176, nat_lit 144, nat_lit 48, nat_lit 2490402, nat_lit 2490418, nat_lit 208, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 32, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 160, nat_lit 64749586, nat_lit 192],
  [nat_lit 64749586, nat_lit 48, nat_lit 137446424785, nat_lit 160, nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402, nat_lit 2490418, nat_lit 64, nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 16],
  [nat_lit 288, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 112, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 48, nat_lit 64749586, nat_lit 16, nat_lit 137446424785, nat_lit 80, nat_lit 32, nat_lit 64, nat_lit 128, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 2490402, nat_lit 2490418, nat_lit 48, nat_lit 307, nat_lit 14942226, nat_lit 160, nat_lit 176, nat_lit 42336418, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 112, nat_lit 64749586, nat_lit 32, nat_lit 137446424785, nat_lit 144, nat_lit 16, nat_lit 128, nat_lit 192],
  [nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 144, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 32, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 96, nat_lit 64749586, nat_lit 128, nat_lit 137446424785, nat_lit 64, nat_lit 112, nat_lit 80],
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 64, nat_lit 64749586, nat_lit 96, nat_lit 137446424785, nat_lit 32, nat_lit 80, nat_lit 48, nat_lit 256, nat_lit 2490402, nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 240, nat_lit 6528350421033],
  [nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 112, nat_lit 1168335699985, nat_lit 144, nat_lit 137445638449, nat_lit 80, nat_lit 128, nat_lit 96, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 160],
  [nat_lit 2490418, nat_lit 240, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 64, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 192, nat_lit 1168335699985, nat_lit 224, nat_lit 6528350421193, nat_lit 32, nat_lit 208, nat_lit 16, nat_lit 80, nat_lit 2490402],
  [nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 128, nat_lit 144, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 80, nat_lit 1168335699985, nat_lit 48, nat_lit 6528350421193, nat_lit 112, nat_lit 64, nat_lit 96, nat_lit 160],
  [nat_lit 343612325905, nat_lit 6528350421129, nat_lit 64, nat_lit 1168335699985, nat_lit 32, nat_lit 6528350421193, nat_lit 96, nat_lit 48, nat_lit 80, nat_lit 144, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 112, nat_lit 128, nat_lit 7471314, nat_lit 4980754],
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 32, nat_lit 1168335699985, nat_lit 64, nat_lit 206200766625, nat_lit 176, nat_lit 48, nat_lit 16, nat_lit 224, nat_lit 2490402, nat_lit 2490418, nat_lit 80, nat_lit 307, nat_lit 14942226, nat_lit 192, nat_lit 208, nat_lit 7471314],
  [nat_lit 80, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 144, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 32, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 96, nat_lit 4981010, nat_lit 128, nat_lit 6528350421193, nat_lit 64, nat_lit 112],
  [nat_lit 64, nat_lit 32, nat_lit 240, nat_lit 2490402, nat_lit 2490418, nat_lit 96, nat_lit 307, nat_lit 14942226, nat_lit 208, nat_lit 224, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 48, nat_lit 1168335699985, nat_lit 80, nat_lit 6528350421193, nat_lit 16],
  [nat_lit 6528350421193, nat_lit 48, nat_lit 224, nat_lit 32, nat_lit 96, nat_lit 2490402, nat_lit 2490418, nat_lit 256, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 80, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 16, nat_lit 1168335699985, nat_lit 240],
  [nat_lit 48, nat_lit 1168335699985, nat_lit 16, nat_lit 6528350421193, nat_lit 80, nat_lit 32, nat_lit 64, nat_lit 128, nat_lit 2490402, nat_lit 2490418, nat_lit 288, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 112, nat_lit 42336418, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129],
  [nat_lit 68724457745, nat_lit 16, nat_lit 1168335699985, nat_lit 48, nat_lit 6528350421193, nat_lit 160, nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402, nat_lit 2490418, nat_lit 64, nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905],
  [nat_lit 2490402, nat_lit 2490418, nat_lit 48, nat_lit 307, nat_lit 14942226, nat_lit 160, nat_lit 176, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 112, nat_lit 1168335699985, nat_lit 32, nat_lit 6528350421193, nat_lit 144, nat_lit 16, nat_lit 128, nat_lit 192],
  [nat_lit 272, nat_lit 2490402, nat_lit 2490418, nat_lit 128, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 16, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 80, nat_lit 1168335699985, nat_lit 112, nat_lit 206200766625, nat_lit 48, nat_lit 96, nat_lit 64],
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 144, nat_lit 4981010, nat_lit 176, nat_lit 6528350421193, nat_lit 112, nat_lit 160, nat_lit 128, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 192, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 16, nat_lit 6528350421033],
  [nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 96, nat_lit 1168335699985, nat_lit 128, nat_lit 6528350421193, nat_lit 64, nat_lit 112, nat_lit 80, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 144, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 32],
  [nat_lit 112, nat_lit 128, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 64, nat_lit 1168335699985, nat_lit 32, nat_lit 6528350421193, nat_lit 96, nat_lit 48, nat_lit 80, nat_lit 144, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226],
  [nat_lit 137445638449, nat_lit 128, nat_lit 176, nat_lit 144, nat_lit 48, nat_lit 2490402, nat_lit 2490418, nat_lit 208, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 32, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421129, nat_lit 160, nat_lit 1168335699985, nat_lit 192],
  [nat_lit 144, nat_lit 6528350421193, nat_lit 80, nat_lit 128, nat_lit 96, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 160, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 112, nat_lit 32375026],
  [nat_lit 32375026, nat_lit 224, nat_lit 206200766625, nat_lit 32, nat_lit 208, nat_lit 16, nat_lit 80, nat_lit 2490402, nat_lit 2490418, nat_lit 240, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 64, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 192],
  [nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 112, nat_lit 128, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 64, nat_lit 4981010, nat_lit 32, nat_lit 6528350421193, nat_lit 96, nat_lit 48, nat_lit 80, nat_lit 144, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 2490418, nat_lit 256, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 80, nat_lit 6528350421033, nat_lit 4980754, nat_lit 343612325905, nat_lit 137471328497, nat_lit 16, nat_lit 32375026, nat_lit 240, nat_lit 6528350421193, nat_lit 48, nat_lit 224, nat_lit 32, nat_lit 96, nat_lit 2490402]]
theorem salez6L3C50_ok : levelOK 2042040 19 salez6ListedT salez6Q true salez6L3C50P salez6L3C50S salez6L3C50G = true := by
  decide +kernel
noncomputable def salez6L3C50O : List Nat := ([] : List Nat)
theorem salez6L3C50_open : opens 2042040 salez6L3C50P salez6L3C50G = salez6L3C50O := by
  decide +kernel

theorem salez6L3C50_cov3 : Covers 2042040 38798760 salez6Side
    salez6L3C50P
    salez6L3C50O :=
  (levelOK_covers_of (by decide) (by decide) (fun _ hs _ => hs) salez6L3C50_ok salez6L3C50_open)

