module

public import ErdosStraus.Salez6.Base

@[expose] public section

noncomputable def salez6SC0P : List Nat := [
  6246241, 18184321, 8223601, 28764121]
noncomputable def salez6SC0G : List (List Nat) := [
  [nat_lit 4980882, nat_lit 11751030653206, nat_lit 6528351469590],
  [nat_lit 11751030653206, nat_lit 6528351469590, nat_lit 4980882],
  [nat_lit 6528351076778, nat_lit 288553087402058],
  [nat_lit 45561018056743, nat_lit 6528351076778]]
theorem salez6SC0_ok : splitOK 38798760 salez6Q salez6SC0P salez6SC0G = true := by
  decide +kernel

noncomputable def salez6L3C0S : List Nat := [
  nat_lit 1, nat_lit 840841, nat_lit 1801801, nat_lit 960961, nat_lit 720721, nat_lit 1681681, nat_lit 600601, nat_lit 1921921, nat_lit 0, nat_lit 0, nat_lit 388081, nat_lit 1589281,
  nat_lit 1349041, nat_lit 267961, nat_lit 1228921, nat_lit 508201, nat_lit 628321, nat_lit 1469161, nat_lit 1275121, nat_lit 1034881, nat_lit 1995841, nat_lit 914761, nat_lit 194041, nat_lit 314161,
  nat_lit 1155001, nat_lit 73921, nat_lit 471241, nat_lit 1312081, nat_lit 231001, nat_lit 1432201, nat_lit 1191961]
noncomputable def salez6L3C0P : List Nat := [
  1, 120121, 600601, 840841, 960961, 1201201, 1321321, 1561561, 1681681, 1801801, 286441, 526681,
  646801, 887041, 1007161, 1247401, 1727881, 1848001, 55441, 175561, 415801, 535921, 776161, 1256641,
  1376761, 1857241, 314161, 434281, 914761, 1155001, 1275121]
noncomputable def salez6L3C0G : List (List Nat) := [
  [nat_lit 16, nat_lit 80, nat_lit 2490402, nat_lit 2490418, nat_lit 240, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 64, nat_lit 0, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 192, nat_lit 0, nat_lit 224, nat_lit 0, nat_lit 32, nat_lit 208],
  [nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 15, nat_lit 96, nat_lit 0, nat_lit 128, nat_lit 137445638449, nat_lit 64, nat_lit 112, nat_lit 80, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 144, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 32],
  [nat_lit 16, nat_lit 32, nat_lit 288553087402153, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 160, nat_lit 0, nat_lit 192, nat_lit 16973712982058, nat_lit 128, nat_lit 176, nat_lit 144, nat_lit 48, nat_lit 2490402, nat_lit 2490418, nat_lit 208, nat_lit 307, nat_lit 14942226],
  [nat_lit 14942226, nat_lit 112, nat_lit 128, nat_lit 0, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 64, nat_lit 45561013207654, nat_lit 32, nat_lit 0, nat_lit 96, nat_lit 48, nat_lit 80, nat_lit 144, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307],
  [nat_lit 16, nat_lit 0, nat_lit 80, nat_lit 32, nat_lit 64, nat_lit 128, nat_lit 2490402, nat_lit 2490418, nat_lit 288, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 112, nat_lit 288553088319513, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 48, nat_lit 0],
  [nat_lit 423362578, nat_lit 32, nat_lit 288553087402041, nat_lit 144, nat_lit 16, nat_lit 128, nat_lit 192, nat_lit 2490402, nat_lit 2490418, nat_lit 48, nat_lit 307, nat_lit 14942226, nat_lit 160, nat_lit 176, nat_lit 1305670189338, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189334, nat_lit 112],
  [nat_lit 128, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 16, nat_lit 0, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 80, nat_lit 4981010, nat_lit 112, nat_lit 0, nat_lit 48, nat_lit 96, nat_lit 64, nat_lit 272, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 2490418, nat_lit 64, nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192, nat_lit 12850544640026, nat_lit 4980754, nat_lit 343612325905, nat_lit 27419073445978, nat_lit 16, nat_lit 0, nat_lit 48, nat_lit 288553088319897, nat_lit 160, nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402],
  [nat_lit 34565904269589, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 6528356974615, nat_lit 6528350421542, nat_lit 0, nat_lit 0, nat_lit 2490402, nat_lit 2490418, nat_lit 6528354746390, nat_lit 307, nat_lit 14942226, nat_lit 42336274, nat_lit 6528352518198, nat_lit 0, nat_lit 4980754, nat_lit 343612325905],
  [nat_lit 2490402, nat_lit 2490418, nat_lit 0, nat_lit 307, nat_lit 14942226, nat_lit 0, nat_lit 22196391378969, nat_lit 0, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 0, nat_lit 9002258923797, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0],
  [nat_lit 176, nat_lit 2490402, nat_lit 2490418, nat_lit 32, nat_lit 307, nat_lit 14942226, nat_lit 144, nat_lit 160, nat_lit 0, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 96, nat_lit 0, nat_lit 16, nat_lit 288553082945657, nat_lit 128, nat_lit 80, nat_lit 112],
  [nat_lit 48, nat_lit 256, nat_lit 2490402, nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 240, nat_lit 0, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 64, nat_lit 0, nat_lit 96, nat_lit 0, nat_lit 32, nat_lit 80],
  [nat_lit 0, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 48, nat_lit 0, nat_lit 80, nat_lit 0, nat_lit 16, nat_lit 64, nat_lit 32, nat_lit 240, nat_lit 2490402, nat_lit 2490418, nat_lit 96, nat_lit 307, nat_lit 14942226, nat_lit 208, nat_lit 224],
  [nat_lit 64, nat_lit 1305670189338, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189334, nat_lit 128, nat_lit 423362578, nat_lit 160, nat_lit 0, nat_lit 96, nat_lit 144, nat_lit 112, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 176, nat_lit 307, nat_lit 14942226, nat_lit 80],
  [nat_lit 32, nat_lit 208, nat_lit 16, nat_lit 80, nat_lit 2490402, nat_lit 2490418, nat_lit 240, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 64, nat_lit 0, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 192, nat_lit 4981010, nat_lit 224, nat_lit 0],
  [nat_lit 27419073445930, nat_lit 112, nat_lit 160, nat_lit 128, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 192, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 16, nat_lit 12850544640026, nat_lit 4980754, nat_lit 343612325905, nat_lit 27419073445978, nat_lit 144, nat_lit 0, nat_lit 176],
  [nat_lit 288553087402233, nat_lit 32, nat_lit 0, nat_lit 144, nat_lit 16, nat_lit 128, nat_lit 192, nat_lit 2490402, nat_lit 2490418, nat_lit 48, nat_lit 307, nat_lit 14942226, nat_lit 160, nat_lit 176, nat_lit 0, nat_lit 4980754, nat_lit 343612325905, nat_lit 288553087402025, nat_lit 112],
  [nat_lit 256, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 80, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 15, nat_lit 16, nat_lit 0, nat_lit 240, nat_lit 137445638449, nat_lit 48, nat_lit 224, nat_lit 32, nat_lit 96, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 160, nat_lit 15, nat_lit 192, nat_lit 6528350421418, nat_lit 128, nat_lit 176, nat_lit 144, nat_lit 48, nat_lit 2490402, nat_lit 2490418, nat_lit 208, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 32, nat_lit 6528351993894],
  [nat_lit 128, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 192, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 16, nat_lit 6528351993894, nat_lit 4980754, nat_lit 343612325905, nat_lit 288553086746745, nat_lit 144, nat_lit 15, nat_lit 176, nat_lit 6528350421418, nat_lit 112, nat_lit 160],
  [nat_lit 224, nat_lit 32, nat_lit 96, nat_lit 2490402, nat_lit 2490418, nat_lit 256, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 80, nat_lit 1305670189338, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189334, nat_lit 16, nat_lit 423362578, nat_lit 240, nat_lit 6528350421418, nat_lit 48],
  [nat_lit 160, nat_lit 6528351993894, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528353697818, nat_lit 96, nat_lit 4981010, nat_lit 16, nat_lit 6528350421418, nat_lit 128, nat_lit 80, nat_lit 112, nat_lit 176, nat_lit 2490402, nat_lit 2490418, nat_lit 32, nat_lit 307, nat_lit 14942226, nat_lit 144],
  [nat_lit 96, nat_lit 112, nat_lit 6528351993894, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528353697818, nat_lit 48, nat_lit 0, nat_lit 16, nat_lit 137565962449, nat_lit 80, nat_lit 32, nat_lit 64, nat_lit 128, nat_lit 2490402, nat_lit 2490418, nat_lit 288, nat_lit 307, nat_lit 14942226],
  [nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 32, nat_lit 6528351993894, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528353697818, nat_lit 96, nat_lit 0, nat_lit 128, nat_lit 6528350421418, nat_lit 64, nat_lit 112, nat_lit 80, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 144],
  [nat_lit 64749842, nat_lit 32, nat_lit 137445638449, nat_lit 144, nat_lit 16, nat_lit 128, nat_lit 192, nat_lit 2490402, nat_lit 2490418, nat_lit 48, nat_lit 307, nat_lit 14942226, nat_lit 160, nat_lit 176, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528353697818, nat_lit 112],
  [nat_lit 22196391117241, nat_lit 80, nat_lit 16973712982038, nat_lit 112, nat_lit 6528350421418, nat_lit 48, nat_lit 96, nat_lit 64, nat_lit 272, nat_lit 2490402, nat_lit 2490418, nat_lit 128, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 16, nat_lit 6528351993894, nat_lit 4980754, nat_lit 343612325905],
  [nat_lit 14942226, nat_lit 208, nat_lit 224, nat_lit 0, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 48, nat_lit 0, nat_lit 80, nat_lit 0, nat_lit 16, nat_lit 64, nat_lit 32, nat_lit 240, nat_lit 2490402, nat_lit 2490418, nat_lit 96, nat_lit 307],
  [nat_lit 32, nat_lit 137445638449, nat_lit 96, nat_lit 48, nat_lit 80, nat_lit 144, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 112, nat_lit 128, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 68784226577, nat_lit 64, nat_lit 0],
  [nat_lit 32, nat_lit 0, nat_lit 64, nat_lit 40888091148506, nat_lit 176, nat_lit 48, nat_lit 16, nat_lit 224, nat_lit 2490402, nat_lit 2490418, nat_lit 80, nat_lit 307, nat_lit 14942226, nat_lit 192, nat_lit 208, nat_lit 0, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241],
  [nat_lit 68724457745, nat_lit 112, nat_lit 0, nat_lit 144, nat_lit 0, nat_lit 80, nat_lit 128, nat_lit 96, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 160, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 0, nat_lit 4980754, nat_lit 343612325905],
  [nat_lit 2490402, nat_lit 2490418, nat_lit 144, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 32, nat_lit 127008978, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 96, nat_lit 0, nat_lit 128, nat_lit 0, nat_lit 64, nat_lit 112, nat_lit 80, nat_lit 16]]
theorem salez6L3C0_ok : levelOK 2042040 19 salez6ListedT salez6Q true salez6L3C0P salez6L3C0S salez6L3C0G = true := by
  decide +kernel
noncomputable def salez6L3C0O : List Nat := salez6SC0P
theorem salez6L3C0_open : opens 2042040 salez6L3C0P salez6L3C0G = salez6L3C0O := by
  decide +kernel

theorem salez6L3C0_cov3 : Covers 2042040 38798760 salez6Side
    salez6L3C0P
    salez6L3C0O :=
  (levelOK_covers_of (by decide) (by decide) (fun _ hs _ => hs) salez6L3C0_ok salez6L3C0_open)
theorem salez6L3C0_cov4 : Covers 38798760 38798760 (fun _ => True)
    salez6SC0P
    ([] : List Nat) :=
  (splitOK_covers (by decide) salez6SC0_ok)

noncomputable def salez6SC1P : List Nat := [
  30122401]
noncomputable def salez6SC1G : List (List Nat) := [
  [nat_lit 6528351469590, nat_lit 4980882, nat_lit 11751030653206]]
theorem salez6SC1_ok : splitOK 38798760 salez6Q salez6SC1P salez6SC1G = true := by
  decide +kernel

noncomputable def salez6L3C1S : List Nat := [
  nat_lit 110881, nat_lit 1071841, nat_lit 351121, nat_lit 1746361, nat_lit 1506121, nat_lit 425041, nat_lit 1386001, nat_lit 665281, nat_lit 0, nat_lit 785401, nat_lit 1626241, nat_lit 545161,
  nat_lit 0, nat_lit 157081, nat_lit 997921, nat_lit 1958881, nat_lit 1118041, nat_lit 877801, nat_lit 1838761, nat_lit 757681, nat_lit 36961, nat_lit 1744681, nat_lit 903841, nat_lit 663601,
  nat_lit 1624561, nat_lit 543481, nat_lit 1864801, nat_lit 1984921, nat_lit 783721, nat_lit 2021881, nat_lit 99961]
noncomputable def salez6L3C1P : List Nat := [
  1515361, 1635481, 1875721, 212521, 332641, 572881, 693001, 933241, 1053361, 1413721, 1533841, 2014321,
  231001, 471241, 591361, 1071841, 1312081, 1432201, 1672441, 1792561, 2032801, 841, 241081, 361201,
  601441, 721561, 961801, 1442281, 1562401, 19321, 499801]
noncomputable def salez6L3C1G : List (List Nat) := [
  [nat_lit 64, nat_lit 2490402, nat_lit 2490418, nat_lit 224, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48, nat_lit 1305670189338, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189334, nat_lit 176, nat_lit 423362578, nat_lit 208, nat_lit 0, nat_lit 16, nat_lit 192, nat_lit 160],
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 48, nat_lit 4981010, nat_lit 16, nat_lit 0, nat_lit 80, nat_lit 32, nat_lit 64, nat_lit 128, nat_lit 2490402, nat_lit 2490418, nat_lit 288, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 112, nat_lit 0],
  [nat_lit 12850544640026, nat_lit 4980754, nat_lit 343612325905, nat_lit 27419073445978, nat_lit 192, nat_lit 288553086746713, nat_lit 224, nat_lit 27419073445930, nat_lit 32, nat_lit 208, nat_lit 16, nat_lit 80, nat_lit 2490402, nat_lit 2490418, nat_lit 240, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 64],
  [nat_lit 16, nat_lit 64749586, nat_lit 48, nat_lit 137446424785, nat_lit 160, nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402, nat_lit 2490418, nat_lit 64, nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192, nat_lit 1068367906, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745],
  [nat_lit 2490418, nat_lit 48, nat_lit 307, nat_lit 14942226, nat_lit 160, nat_lit 176, nat_lit 1068367906, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 112, nat_lit 64749586, nat_lit 32, nat_lit 137446424785, nat_lit 144, nat_lit 16, nat_lit 128, nat_lit 192, nat_lit 2490402],
  [nat_lit 2490402, nat_lit 2490418, nat_lit 128, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 16, nat_lit 1068367906, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189334, nat_lit 80, nat_lit 64749586, nat_lit 112, nat_lit 137446424785, nat_lit 48, nat_lit 96, nat_lit 64, nat_lit 272],
  [nat_lit 343612325905, nat_lit 0, nat_lit 144, nat_lit 64749586, nat_lit 176, nat_lit 137446424785, nat_lit 112, nat_lit 160, nat_lit 128, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 192, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 16, nat_lit 1068367906, nat_lit 4980754],
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 27419073445978, nat_lit 96, nat_lit 64749586, nat_lit 128, nat_lit 137446424785, nat_lit 64, nat_lit 112, nat_lit 80, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 144, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 32, nat_lit 1068367906],
  [nat_lit 288553083207801, nat_lit 0, nat_lit 2490402, nat_lit 2490418, nat_lit 6528354746390, nat_lit 307, nat_lit 14942226, nat_lit 42336274, nat_lit 6528352518198, nat_lit 1068367906, nat_lit 4980754, nat_lit 343612325905, nat_lit 34565904269589, nat_lit 0, nat_lit 64749586, nat_lit 0, nat_lit 137446424785, nat_lit 6528356974615, nat_lit 6528350421542],
  [nat_lit 128, nat_lit 1068367906, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 64, nat_lit 64749586, nat_lit 32, nat_lit 137446424785, nat_lit 96, nat_lit 48, nat_lit 80, nat_lit 144, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 112],
  [nat_lit 128, nat_lit 176, nat_lit 144, nat_lit 48, nat_lit 2490402, nat_lit 2490418, nat_lit 208, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 32, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 15, nat_lit 160, nat_lit 64749586, nat_lit 192, nat_lit 137446424785],
  [nat_lit 16, nat_lit 137446424785, nat_lit 80, nat_lit 32, nat_lit 64, nat_lit 128, nat_lit 2490402, nat_lit 2490418, nat_lit 288, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 112, nat_lit 1068367906, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 48, nat_lit 64749586],
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 0, nat_lit 9002258923797, nat_lit 0, nat_lit 16973710885369, nat_lit 0, nat_lit 0, nat_lit 288553083208489, nat_lit 0, nat_lit 2490402, nat_lit 2490418, nat_lit 0, nat_lit 307, nat_lit 14942226, nat_lit 1135177047398437, nat_lit 22196391378969, nat_lit 7471314],
  [nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 144, nat_lit 45561018056730, nat_lit 176, nat_lit 16973710885369, nat_lit 112, nat_lit 160, nat_lit 128, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 192, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 16],
  [nat_lit 64, nat_lit 32, nat_lit 240, nat_lit 2490402, nat_lit 2490418, nat_lit 96, nat_lit 307, nat_lit 14942226, nat_lit 208, nat_lit 224, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 48, nat_lit 45561013338422, nat_lit 80, nat_lit 137445638449, nat_lit 16],
  [nat_lit 16973710885369, nat_lit 80, nat_lit 128, nat_lit 96, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 160, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 112, nat_lit 27419071873242, nat_lit 144],
  [nat_lit 240, nat_lit 16973710885369, nat_lit 48, nat_lit 224, nat_lit 32, nat_lit 96, nat_lit 2490402, nat_lit 2490418, nat_lit 256, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 80, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 16, nat_lit 27419071873242],
  [nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 64, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 192, nat_lit 27419071873242, nat_lit 224, nat_lit 206243105009, nat_lit 32, nat_lit 208, nat_lit 16, nat_lit 80, nat_lit 2490402, nat_lit 2490418, nat_lit 240],
  [nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 112, nat_lit 128, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 64, nat_lit 423362578, nat_lit 32, nat_lit 16973710885369, nat_lit 96, nat_lit 48, nat_lit 80, nat_lit 144, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 32, nat_lit 4981010, nat_lit 64, nat_lit 16973710885369, nat_lit 176, nat_lit 48, nat_lit 16, nat_lit 224, nat_lit 2490402, nat_lit 2490418, nat_lit 80, nat_lit 307, nat_lit 14942226, nat_lit 192, nat_lit 208, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329],
  [nat_lit 137450881329, nat_lit 96, nat_lit 27419071873242, nat_lit 16, nat_lit 16973710885369, nat_lit 128, nat_lit 80, nat_lit 112, nat_lit 176, nat_lit 2490402, nat_lit 2490418, nat_lit 32, nat_lit 307, nat_lit 14942226, nat_lit 144, nat_lit 160, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905],
  [nat_lit 80, nat_lit 112, nat_lit 176, nat_lit 2490402, nat_lit 2490418, nat_lit 32, nat_lit 307, nat_lit 14942226, nat_lit 144, nat_lit 160, nat_lit 6528351993894, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 96, nat_lit 1170367840273, nat_lit 16, nat_lit 412344254481, nat_lit 128],
  [nat_lit 48, nat_lit 96, nat_lit 64, nat_lit 272, nat_lit 2490402, nat_lit 2490418, nat_lit 128, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 16, nat_lit 6528351993894, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 80, nat_lit 164364562, nat_lit 112, nat_lit 412344254481],
  [nat_lit 16, nat_lit 240, nat_lit 6528351993894, nat_lit 4980754, nat_lit 343612325905, nat_lit 288553086746745, nat_lit 64, nat_lit 1170367840273, nat_lit 96, nat_lit 412344254481, nat_lit 32, nat_lit 80, nat_lit 48, nat_lit 256, nat_lit 2490402, nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226],
  [nat_lit 14942226, nat_lit 80, nat_lit 64, nat_lit 1305670189338, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189334, nat_lit 128, nat_lit 423362578, nat_lit 160, nat_lit 412344254481, nat_lit 96, nat_lit 144, nat_lit 112, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 176, nat_lit 307],
  [nat_lit 240, nat_lit 412344254481, nat_lit 48, nat_lit 224, nat_lit 32, nat_lit 96, nat_lit 2490402, nat_lit 2490418, nat_lit 256, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 80, nat_lit 6528351993894, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528353697818, nat_lit 16, nat_lit 4981010],
  [nat_lit 1170367840273, nat_lit 176, nat_lit 412344254481, nat_lit 112, nat_lit 160, nat_lit 128, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 192, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 16, nat_lit 6528351993894, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528353697818, nat_lit 144],
  [nat_lit 6528353697818, nat_lit 112, nat_lit 1170367840273, nat_lit 32, nat_lit 412344254481, nat_lit 144, nat_lit 16, nat_lit 128, nat_lit 192, nat_lit 2490402, nat_lit 2490418, nat_lit 48, nat_lit 307, nat_lit 14942226, nat_lit 160, nat_lit 176, nat_lit 6528351993894, nat_lit 4980754, nat_lit 343612325905],
  [nat_lit 2490402, nat_lit 2490418, nat_lit 272, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 96, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528353697818, nat_lit 32, nat_lit 64749842, nat_lit 256, nat_lit 412344254481, nat_lit 64, nat_lit 16, nat_lit 48, nat_lit 112],
  [nat_lit 128, nat_lit 412344254481, nat_lit 64, nat_lit 112, nat_lit 80, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 144, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 32, nat_lit 27419071873578, nat_lit 4980754, nat_lit 343612325905, nat_lit 27419073445978, nat_lit 96, nat_lit 288553086746713],
  [nat_lit 80, nat_lit 3779573710970, nat_lit 48, nat_lit 412344254481, nat_lit 112, nat_lit 64, nat_lit 96, nat_lit 160, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 128, nat_lit 144, nat_lit 0, nat_lit 4980754, nat_lit 343612325905, nat_lit 0]]
theorem salez6L3C1_ok : levelOK 2042040 19 salez6ListedT salez6Q true salez6L3C1P salez6L3C1S salez6L3C1G = true := by
  decide +kernel
noncomputable def salez6L3C1O : List Nat := salez6SC1P
theorem salez6L3C1_open : opens 2042040 salez6L3C1P salez6L3C1G = salez6L3C1O := by
  decide +kernel

theorem salez6L3C1_cov3 : Covers 2042040 38798760 salez6Side
    salez6L3C1P
    salez6L3C1O :=
  (levelOK_covers_of (by decide) (by decide) (fun _ hs _ => hs) salez6L3C1_ok salez6L3C1_open)
theorem salez6L3C1_cov4 : Covers 38798760 38798760 (fun _ => True)
    salez6SC1P
    ([] : List Nat) :=
  (splitOK_covers (by decide) salez6SC1_ok)

noncomputable def salez6SC2P : List Nat := [
  4602361, 16013761, 30936361]
noncomputable def salez6SC2G : List (List Nat) := [
  [nat_lit 159910249761989, nat_lit 253918469047365],
  [nat_lit 4980882, nat_lit 11751030653206, nat_lit 6528351469590],
  [nat_lit 6528351469590, nat_lit 4980882, nat_lit 11751030653206]]
theorem salez6SC2_ok : splitOK 38798760 salez6Q salez6SC2P salez6SC2G = true := by
  decide +kernel

noncomputable def salez6L3C2S : List Nat := [
  nat_lit 940801, nat_lit 1901761, nat_lit 1060921, nat_lit 820681, nat_lit 1781641, nat_lit 700561, nat_lit 173881, nat_lit 1375081, nat_lit 1134841, nat_lit 53761, nat_lit 1014721, nat_lit 294001,
  nat_lit 414121, nat_lit 1254961, nat_lit 1707721, nat_lit 0, nat_lit 1827841, nat_lit 626641, nat_lit 1587601, nat_lit 746761, nat_lit 506521, nat_lit 1467481, nat_lit 386401, nat_lit 1670761,
  nat_lit 469561, nat_lit 1430521, nat_lit 589681, nat_lit 349441, nat_lit 1310401, nat_lit 229321, nat_lit 1550641]
noncomputable def salez6L3C2P : List Nat := [
  619921, 1100401, 1340641, 1460761, 1701001, 1821121, 157921, 398161, 518281, 758521, 878641, 1118881,
  1599361, 1719481, 176401, 416641, 656881, 777001, 1257481, 1497721, 1617841, 1858081, 1978201, 185641,
  305761, 786241, 1026481, 1146601, 1386841, 1506961, 1747201]
noncomputable def salez6L3C2G : List (List Nat) := [
  [nat_lit 2490418, nat_lit 224, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 68784226577, nat_lit 176, nat_lit 3779573710970, nat_lit 208, nat_lit 412344254481, nat_lit 16, nat_lit 192, nat_lit 160, nat_lit 64, nat_lit 2490402],
  [nat_lit 128, nat_lit 2490402, nat_lit 2490418, nat_lit 288, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 112, nat_lit 0, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 48, nat_lit 3779573710970, nat_lit 16, nat_lit 412344254481, nat_lit 80, nat_lit 32, nat_lit 64],
  [nat_lit 16, nat_lit 224, nat_lit 2490402, nat_lit 2490418, nat_lit 80, nat_lit 307, nat_lit 14942226, nat_lit 192, nat_lit 208, nat_lit 0, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 32, nat_lit 164364562, nat_lit 64, nat_lit 412344254481, nat_lit 176, nat_lit 48],
  [nat_lit 127008978, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 16, nat_lit 3779573710970, nat_lit 48, nat_lit 412344254481, nat_lit 160, nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402, nat_lit 2490418, nat_lit 64, nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192],
  [nat_lit 16, nat_lit 1305670189338, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189334, nat_lit 80, nat_lit 423362578, nat_lit 112, nat_lit 412344254481, nat_lit 48, nat_lit 96, nat_lit 64, nat_lit 272, nat_lit 2490402, nat_lit 2490418, nat_lit 128, nat_lit 307, nat_lit 14942226, nat_lit 32],
  [nat_lit 128, nat_lit 176, nat_lit 144, nat_lit 48, nat_lit 2490402, nat_lit 2490418, nat_lit 208, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 32, nat_lit 0, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 160, nat_lit 4981010, nat_lit 192, nat_lit 412344254481],
  [nat_lit 2490402, nat_lit 2490418, nat_lit 208, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 32, nat_lit 16973710884905, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 160, nat_lit 64749586, nat_lit 192, nat_lit 412344254481, nat_lit 128, nat_lit 176, nat_lit 144, nat_lit 48],
  [nat_lit 128, nat_lit 2490402, nat_lit 2490418, nat_lit 288, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 112, nat_lit 16973710884905, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 48, nat_lit 64749586, nat_lit 16, nat_lit 412344254481, nat_lit 80, nat_lit 32, nat_lit 64],
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 15, nat_lit 32, nat_lit 64749586, nat_lit 256, nat_lit 412344254481, nat_lit 64, nat_lit 16, nat_lit 48, nat_lit 112, nat_lit 2490402, nat_lit 2490418, nat_lit 272, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 96, nat_lit 16973710884905],
  [nat_lit 16973710884905, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189334, nat_lit 112, nat_lit 64749586, nat_lit 32, nat_lit 412344254481, nat_lit 144, nat_lit 16, nat_lit 128, nat_lit 192, nat_lit 2490402, nat_lit 2490418, nat_lit 48, nat_lit 307, nat_lit 14942226, nat_lit 160, nat_lit 176],
  [nat_lit 80, nat_lit 48, nat_lit 256, nat_lit 2490402, nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 240, nat_lit 16973710884905, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 64, nat_lit 64749586, nat_lit 96, nat_lit 412344254481, nat_lit 32],
  [nat_lit 160, nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402, nat_lit 2490418, nat_lit 64, nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192, nat_lit 16973710884905, nat_lit 4980754, nat_lit 343612325905, nat_lit 27419073445978, nat_lit 16, nat_lit 64749586, nat_lit 48, nat_lit 412344254481],
  [nat_lit 208, nat_lit 412344254481, nat_lit 16, nat_lit 192, nat_lit 160, nat_lit 64, nat_lit 2490402, nat_lit 2490418, nat_lit 224, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48, nat_lit 16973710884905, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 176, nat_lit 64749586],
  [nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 16, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 15, nat_lit 80, nat_lit 64749586, nat_lit 112, nat_lit 412344254481, nat_lit 48, nat_lit 96, nat_lit 64, nat_lit 272, nat_lit 2490402, nat_lit 2490418, nat_lit 128],
  [nat_lit 208, nat_lit 16, nat_lit 80, nat_lit 2490402, nat_lit 2490418, nat_lit 240, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 64, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 192, nat_lit 3779573710970, nat_lit 224, nat_lit 412344254481, nat_lit 32],
  [nat_lit 0, nat_lit 0, nat_lit 288553083208489, nat_lit 0, nat_lit 2490402, nat_lit 2490418, nat_lit 0, nat_lit 307, nat_lit 14942226, nat_lit 1135177047398437, nat_lit 22196391378969, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 0, nat_lit 9002258923797, nat_lit 0, nat_lit 412344254481],
  [nat_lit 412344254481, nat_lit 16, nat_lit 64, nat_lit 32, nat_lit 240, nat_lit 2490402, nat_lit 2490418, nat_lit 96, nat_lit 307, nat_lit 14942226, nat_lit 208, nat_lit 224, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 48, nat_lit 3779573710970, nat_lit 80],
  [nat_lit 14942226, nat_lit 128, nat_lit 144, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 80, nat_lit 3779573710970, nat_lit 48, nat_lit 412344254481, nat_lit 112, nat_lit 64, nat_lit 96, nat_lit 160, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307],
  [nat_lit 80, nat_lit 307, nat_lit 14942226, nat_lit 192, nat_lit 208, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 32, nat_lit 3779573710970, nat_lit 64, nat_lit 412344254481, nat_lit 176, nat_lit 48, nat_lit 16, nat_lit 224, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 2490418, nat_lit 176, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 64, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 128, nat_lit 164364562, nat_lit 160, nat_lit 412344254481, nat_lit 96, nat_lit 144, nat_lit 112, nat_lit 16, nat_lit 2490402],
  [nat_lit 137450881329, nat_lit 112, nat_lit 3779573710970, nat_lit 144, nat_lit 412344254481, nat_lit 80, nat_lit 128, nat_lit 96, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 160, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905],
  [nat_lit 343612325905, nat_lit 137450881329, nat_lit 176, nat_lit 423362578, nat_lit 208, nat_lit 412344254481, nat_lit 16, nat_lit 192, nat_lit 160, nat_lit 64, nat_lit 2490402, nat_lit 2490418, nat_lit 224, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48, nat_lit 7471314, nat_lit 4980754],
  [nat_lit 144, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 112, nat_lit 128, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 64, nat_lit 4981010, nat_lit 32, nat_lit 412344254481, nat_lit 96, nat_lit 48, nat_lit 80],
  [nat_lit 48, nat_lit 32, nat_lit 0, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 96, nat_lit 3779573710970, nat_lit 128, nat_lit 412344254481, nat_lit 64, nat_lit 112, nat_lit 80, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 144, nat_lit 307, nat_lit 14942226],
  [nat_lit 412344254481, nat_lit 160, nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402, nat_lit 2490418, nat_lit 64, nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 15, nat_lit 16, nat_lit 3779573710970, nat_lit 48],
  [nat_lit 3779573710970, nat_lit 112, nat_lit 412344254481, nat_lit 48, nat_lit 96, nat_lit 64, nat_lit 272, nat_lit 2490402, nat_lit 2490418, nat_lit 128, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 16, nat_lit 288553087402153, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 80],
  [nat_lit 176, nat_lit 164364562, nat_lit 208, nat_lit 412344254481, nat_lit 16, nat_lit 192, nat_lit 160, nat_lit 64, nat_lit 2490402, nat_lit 2490418, nat_lit 224, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48, nat_lit 0, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745],
  [nat_lit 2490418, nat_lit 208, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 32, nat_lit 288553088319513, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 160, nat_lit 3779573710970, nat_lit 192, nat_lit 412344254481, nat_lit 128, nat_lit 176, nat_lit 144, nat_lit 48, nat_lit 2490402],
  [nat_lit 2490402, nat_lit 2490418, nat_lit 272, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 96, nat_lit 137532675121, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189334, nat_lit 32, nat_lit 423362578, nat_lit 256, nat_lit 412344254481, nat_lit 64, nat_lit 16, nat_lit 48, nat_lit 112],
  [nat_lit 343612325905, nat_lit 0, nat_lit 112, nat_lit 4981010, nat_lit 32, nat_lit 412344254481, nat_lit 144, nat_lit 16, nat_lit 128, nat_lit 192, nat_lit 2490402, nat_lit 2490418, nat_lit 48, nat_lit 307, nat_lit 14942226, nat_lit 160, nat_lit 176, nat_lit 0, nat_lit 4980754],
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 27419073445978, nat_lit 48, nat_lit 3779573710970, nat_lit 16, nat_lit 412344254481, nat_lit 80, nat_lit 32, nat_lit 64, nat_lit 128, nat_lit 2490402, nat_lit 2490418, nat_lit 288, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 112, nat_lit 27419071873578]]
theorem salez6L3C2_ok : levelOK 2042040 19 salez6ListedT salez6Q true salez6L3C2P salez6L3C2S salez6L3C2G = true := by
  decide +kernel
noncomputable def salez6L3C2O : List Nat := salez6SC2P
theorem salez6L3C2_open : opens 2042040 salez6L3C2P salez6L3C2G = salez6L3C2O := by
  decide +kernel

theorem salez6L3C2_cov3 : Covers 2042040 38798760 salez6Side
    salez6L3C2P
    salez6L3C2O :=
  (levelOK_covers_of (by decide) (by decide) (fun _ hs _ => hs) salez6L3C2_ok salez6L3C2_open)
theorem salez6L3C2_cov4 : Covers 38798760 38798760 (fun _ => True)
    salez6SC2P
    ([] : List Nat) :=
  (splitOK_covers (by decide) salez6SC2_ok)

noncomputable def salez6SC3P : List Nat := [
  4075681, 27148801, 6257161, 10341241, 16827721, 28765801]
noncomputable def salez6SC3G : List (List Nat) := [
  [nat_lit 6528351469590, nat_lit 4980882, nat_lit 11751030653206],
  [nat_lit 4329329262631, nat_lit 4329329262634, nat_lit 88442262913050],
  [nat_lit 88441968788682, nat_lit 4329329262631, nat_lit 4329329262634, nat_lit 17523466699462, nat_lit 4329329262631, nat_lit 4329329262634],
  [nat_lit 350130194874981, nat_lit 17523466699462],
  [nat_lit 4980882, nat_lit 11751030653206, nat_lit 6528351469590],
  [nat_lit 11751030653206, nat_lit 6528351469590, nat_lit 4980882]]
theorem salez6SC3_ok : splitOK 38798760 salez6Q salez6SC3P salez6SC3G = true := by
  decide +kernel

noncomputable def salez6L3C3S : List Nat := [
  nat_lit 0, nat_lit 16801, nat_lit 1218001, nat_lit 977761, nat_lit 1938721, nat_lit 857641, nat_lit 136921, nat_lit 257041, nat_lit 1097881, nat_lit 910561, nat_lit 1871521, nat_lit 1150801,
  nat_lit 0, nat_lit 1270921, nat_lit 69721, nat_lit 1030681, nat_lit 189841, nat_lit 1991641, nat_lit 0, nat_lit 1113841, nat_lit 1954681, nat_lit 873601, nat_lit 32761, nat_lit 1834561,
  nat_lit 753481, nat_lit 1714441, nat_lit 993721, nat_lit 1742161, nat_lit 540961, nat_lit 1501921, nat_lit 661081]
noncomputable def salez6L3C3P : List Nat := [
  1987441, 472081, 712321, 832441, 1072681, 1192801, 1433041, 1913521, 2033641, 1681, 121801, 362041,
  602281, 842521, 962641, 1443121, 1683361, 1803481, 131041, 371281, 491401, 971881, 1212121, 1332241,
  1572481, 1692601, 1932841, 57121, 177241, 657721, 897961]
noncomputable def salez6L3C3G : List (List Nat) := [
  [nat_lit 0, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 0, nat_lit 9002258923797, nat_lit 0, nat_lit 412344254481, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 2490402, nat_lit 2490418, nat_lit 0, nat_lit 307, nat_lit 14942226, nat_lit 0, nat_lit 22196391378969],
  [nat_lit 80, nat_lit 0, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 16, nat_lit 3779573710970, nat_lit 240, nat_lit 412344254481, nat_lit 48, nat_lit 224, nat_lit 32, nat_lit 96, nat_lit 2490402, nat_lit 2490418, nat_lit 256, nat_lit 307, nat_lit 14942226, nat_lit 64],
  [nat_lit 144, nat_lit 160, nat_lit 0, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 96, nat_lit 164364562, nat_lit 16, nat_lit 412344254481, nat_lit 128, nat_lit 80, nat_lit 112, nat_lit 176, nat_lit 2490402, nat_lit 2490418, nat_lit 32, nat_lit 307, nat_lit 14942226],
  [nat_lit 412344254481, nat_lit 112, nat_lit 64, nat_lit 96, nat_lit 160, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 128, nat_lit 144, nat_lit 0, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 80, nat_lit 3779573710970, nat_lit 48],
  [nat_lit 64, nat_lit 412344254481, nat_lit 176, nat_lit 48, nat_lit 16, nat_lit 224, nat_lit 2490402, nat_lit 2490418, nat_lit 80, nat_lit 307, nat_lit 14942226, nat_lit 192, nat_lit 208, nat_lit 1305670189338, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189334, nat_lit 32, nat_lit 423362578],
  [nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 0, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 112, nat_lit 4981010, nat_lit 144, nat_lit 412344254481, nat_lit 80, nat_lit 128, nat_lit 96, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 160],
  [nat_lit 112, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 240, nat_lit 27419071873578, nat_lit 4980754, nat_lit 343612325905, nat_lit 27419073445978, nat_lit 64, nat_lit 3779573710970, nat_lit 96, nat_lit 412344254481, nat_lit 32, nat_lit 80, nat_lit 48, nat_lit 256, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 2490402, nat_lit 2490418, nat_lit 272, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 96, nat_lit 0, nat_lit 4980754, nat_lit 343612325905, nat_lit 288553087402025, nat_lit 32, nat_lit 288553087402233, nat_lit 256, nat_lit 412344254481, nat_lit 64, nat_lit 16, nat_lit 48, nat_lit 112],
  [nat_lit 343612325905, nat_lit 15, nat_lit 128, nat_lit 3779573710970, nat_lit 160, nat_lit 412344254481, nat_lit 96, nat_lit 144, nat_lit 112, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 176, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 64, nat_lit 6684978, nat_lit 4980754],
  [nat_lit 48, nat_lit 224, nat_lit 32, nat_lit 96, nat_lit 2490402, nat_lit 2490418, nat_lit 256, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 80, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 16, nat_lit 423362578, nat_lit 240, nat_lit 16973710885369],
  [nat_lit 128, nat_lit 144, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 80, nat_lit 4981010, nat_lit 48, nat_lit 16973710885369, nat_lit 112, nat_lit 64, nat_lit 96, nat_lit 160, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226],
  [nat_lit 14942226, nat_lit 80, nat_lit 96, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 32, nat_lit 3779573710887, nat_lit 256, nat_lit 16973710885369, nat_lit 64, nat_lit 16, nat_lit 48, nat_lit 112, nat_lit 2490402, nat_lit 2490418, nat_lit 272, nat_lit 307],
  [nat_lit 307, nat_lit 14942226, nat_lit 17523493961770, nat_lit 22196391378969, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 0, nat_lit 9002258923797, nat_lit 0, nat_lit 16973710885369, nat_lit 0, nat_lit 15, nat_lit 288553083208489, nat_lit 0, nat_lit 2490402, nat_lit 2490418, nat_lit 0],
  [nat_lit 128, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 16, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 80, nat_lit 3779573710887, nat_lit 112, nat_lit 16973710885369, nat_lit 48, nat_lit 96, nat_lit 64, nat_lit 272, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 112, nat_lit 3779573710887, nat_lit 32, nat_lit 137445638449, nat_lit 144, nat_lit 16, nat_lit 128, nat_lit 192, nat_lit 2490402, nat_lit 2490418, nat_lit 48, nat_lit 307, nat_lit 14942226, nat_lit 160, nat_lit 176, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329],
  [nat_lit 343612325905, nat_lit 137450881329, nat_lit 64, nat_lit 3779573710887, nat_lit 96, nat_lit 16973710885369, nat_lit 32, nat_lit 80, nat_lit 48, nat_lit 256, nat_lit 2490402, nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 240, nat_lit 27394066, nat_lit 4980754],
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 160, nat_lit 3779573710887, nat_lit 192, nat_lit 16973710885369, nat_lit 128, nat_lit 176, nat_lit 144, nat_lit 48, nat_lit 2490402, nat_lit 2490418, nat_lit 208, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 32, nat_lit 27394066],
  [nat_lit 112, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 176, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 64, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 128, nat_lit 3779573710887, nat_lit 160, nat_lit 16973710885369, nat_lit 96, nat_lit 144],
  [nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 15, nat_lit 0, nat_lit 15, nat_lit 2490402, nat_lit 2490418, nat_lit 0, nat_lit 307, nat_lit 14942226, nat_lit 17523493961770, nat_lit 22196391378969, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 0, nat_lit 9002258923797],
  [nat_lit 3779573710887, nat_lit 160, nat_lit 0, nat_lit 96, nat_lit 144, nat_lit 112, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 176, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 64, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 128],
  [nat_lit 80, nat_lit 307, nat_lit 14942226, nat_lit 192, nat_lit 208, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 15, nat_lit 32, nat_lit 3779573710887, nat_lit 64, nat_lit 137445638449, nat_lit 176, nat_lit 48, nat_lit 16, nat_lit 224, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 2490402, nat_lit 2490418, nat_lit 160, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 112, nat_lit 3779573710887, nat_lit 144, nat_lit 6054084642, nat_lit 80, nat_lit 128, nat_lit 96, nat_lit 32],
  [nat_lit 96, nat_lit 2490402, nat_lit 2490418, nat_lit 256, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 80, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 16, nat_lit 3779573710887, nat_lit 240, nat_lit 0, nat_lit 48, nat_lit 224, nat_lit 32],
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 43087112044822, nat_lit 176, nat_lit 3779573710887, nat_lit 208, nat_lit 0, nat_lit 16, nat_lit 192, nat_lit 160, nat_lit 64, nat_lit 2490402, nat_lit 2490418, nat_lit 224, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48, nat_lit 27394066],
  [nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189334, nat_lit 64, nat_lit 423362578, nat_lit 32, nat_lit 288553087402041, nat_lit 96, nat_lit 48, nat_lit 80, nat_lit 144, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 112, nat_lit 128],
  [nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402, nat_lit 2490418, nat_lit 64, nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 68883841297, nat_lit 16, nat_lit 4981010, nat_lit 48, nat_lit 0, nat_lit 160],
  [nat_lit 112, nat_lit 64, nat_lit 96, nat_lit 160, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 128, nat_lit 144, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 27419073445978, nat_lit 80, nat_lit 3779573710887, nat_lit 48, nat_lit 288553088319897],
  [nat_lit 112, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 288553087402025, nat_lit 48, nat_lit 288553087402233, nat_lit 16, nat_lit 0, nat_lit 80, nat_lit 32, nat_lit 64, nat_lit 128, nat_lit 2490402, nat_lit 2490418, nat_lit 288, nat_lit 307, nat_lit 14942226, nat_lit 96],
  [nat_lit 128, nat_lit 176, nat_lit 144, nat_lit 48, nat_lit 2490402, nat_lit 2490418, nat_lit 208, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 32, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 15, nat_lit 160, nat_lit 3779573710887, nat_lit 192, nat_lit 137445638449],
  [nat_lit 256, nat_lit 288553082945657, nat_lit 64, nat_lit 16, nat_lit 48, nat_lit 112, nat_lit 2490402, nat_lit 2490418, nat_lit 272, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 96, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 32, nat_lit 3779573710887],
  [nat_lit 3779573710887, nat_lit 48, nat_lit 0, nat_lit 160, nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402, nat_lit 2490418, nat_lit 64, nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 16]]
theorem salez6L3C3_ok : levelOK 2042040 19 salez6ListedT salez6Q true salez6L3C3P salez6L3C3S salez6L3C3G = true := by
  decide +kernel
noncomputable def salez6L3C3O : List Nat := salez6SC3P
theorem salez6L3C3_open : opens 2042040 salez6L3C3P salez6L3C3G = salez6L3C3O := by
  decide +kernel

theorem salez6L3C3_cov3 : Covers 2042040 38798760 salez6Side
    salez6L3C3P
    salez6L3C3O :=
  (levelOK_covers_of (by decide) (by decide) (fun _ hs _ => hs) salez6L3C3_ok salez6L3C3_open)
theorem salez6L3C3_cov4 : Covers 38798760 38798760 (fun _ => True)
    salez6SC3P
    ([] : List Nat) :=
  (splitOK_covers (by decide) salez6SC3_ok)

noncomputable def salez6SC4P : List Nat := [
  1905121]
noncomputable def salez6SC4G : List (List Nat) := [
  [nat_lit 11751030653206, nat_lit 6528351469590, nat_lit 4980882]]
theorem salez6SC4_ok : splitOK 38798760 salez6Q salez6SC4P salez6SC4G = true := by
  decide +kernel

noncomputable def salez6L3C4S : List Nat := [
  nat_lit 420841, nat_lit 1381801, nat_lit 300721, nat_lit 1622041, nat_lit 1187761, nat_lit 346921, nat_lit 106681, nat_lit 1067641, nat_lit 2028601, nat_lit 1307881, nat_lit 1428001, nat_lit 226801,
  nat_lit 1464961, nat_lit 1585081, nat_lit 383881, nat_lit 1344841, nat_lit 504001, nat_lit 263761, nat_lit 1224721, nat_lit 143641, nat_lit 1659001, nat_lit 818161, nat_lit 577921, nat_lit 1538881,
  nat_lit 457801, nat_lit 1779121, nat_lit 1899241, nat_lit 698041, nat_lit 0, nat_lit 0, nat_lit 0]
noncomputable def salez6L3C4P : List Nat := [
  1018081, 1258321, 1378441, 1618681, 186481, 426721, 546841, 787081, 907201, 1147441, 1627921, 1748041,
  204961, 685441, 805561, 1286041, 1526281, 1646401, 1886641, 2006761, 343561, 583801, 703921, 944161,
  1064281, 1304521, 1785001, 1905121, 112561, 593041, 833281]
noncomputable def salez6L3C4G : List (List Nat) := [
  [nat_lit 48, nat_lit 307, nat_lit 14942226, nat_lit 160, nat_lit 176, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 43087112044822, nat_lit 112, nat_lit 3779573710887, nat_lit 32, nat_lit 0, nat_lit 144, nat_lit 16, nat_lit 128, nat_lit 192, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 240, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189334, nat_lit 64, nat_lit 423362578, nat_lit 96, nat_lit 0, nat_lit 32, nat_lit 80, nat_lit 48, nat_lit 256, nat_lit 2490402],
  [nat_lit 68883841297, nat_lit 144, nat_lit 4981010, nat_lit 176, nat_lit 0, nat_lit 112, nat_lit 160, nat_lit 128, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 192, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 16, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905],
  [nat_lit 343612325905, nat_lit 27419073445978, nat_lit 80, nat_lit 3779573710887, nat_lit 112, nat_lit 27419073445930, nat_lit 48, nat_lit 96, nat_lit 64, nat_lit 272, nat_lit 2490402, nat_lit 2490418, nat_lit 128, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 16, nat_lit 27394066, nat_lit 4980754],
  [nat_lit 14942226, nat_lit 176, nat_lit 192, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 16, nat_lit 3779573710887, nat_lit 48, nat_lit 6528350421418, nat_lit 160, nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402, nat_lit 2490418, nat_lit 64, nat_lit 307],
  [nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 112, nat_lit 3779573710887, nat_lit 144, nat_lit 6528350421418, nat_lit 80, nat_lit 128, nat_lit 96, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 160],
  [nat_lit 3779573710887, nat_lit 128, nat_lit 6528350421418, nat_lit 64, nat_lit 112, nat_lit 80, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 144, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 32, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 288553086746745, nat_lit 96],
  [nat_lit 160, nat_lit 423362578, nat_lit 192, nat_lit 6528350421418, nat_lit 128, nat_lit 176, nat_lit 144, nat_lit 48, nat_lit 2490402, nat_lit 2490418, nat_lit 208, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 32, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189334],
  [nat_lit 2490418, nat_lit 272, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 96, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 68883841297, nat_lit 32, nat_lit 4981010, nat_lit 256, nat_lit 6528350421418, nat_lit 64, nat_lit 16, nat_lit 48, nat_lit 112, nat_lit 2490402],
  [nat_lit 2490402, nat_lit 2490418, nat_lit 224, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528353697818, nat_lit 176, nat_lit 3779573710887, nat_lit 208, nat_lit 137565962449, nat_lit 16, nat_lit 192, nat_lit 160, nat_lit 64],
  [nat_lit 16, nat_lit 224, nat_lit 2490402, nat_lit 2490418, nat_lit 80, nat_lit 307, nat_lit 14942226, nat_lit 192, nat_lit 208, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528353697818, nat_lit 32, nat_lit 3779573710887, nat_lit 64, nat_lit 6528350421418, nat_lit 176, nat_lit 48],
  [nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528353697818, nat_lit 64, nat_lit 64749842, nat_lit 32, nat_lit 137445638449, nat_lit 96, nat_lit 48, nat_lit 80, nat_lit 144, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 112, nat_lit 128],
  [nat_lit 2490418, nat_lit 176, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 64, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 2136735762, nat_lit 128, nat_lit 288553086746713, nat_lit 160, nat_lit 27419073445930, nat_lit 96, nat_lit 144, nat_lit 112, nat_lit 16, nat_lit 2490402],
  [nat_lit 176, nat_lit 2490402, nat_lit 2490418, nat_lit 32, nat_lit 307, nat_lit 14942226, nat_lit 144, nat_lit 160, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 2136735762, nat_lit 96, nat_lit 3779573710887, nat_lit 16, nat_lit 0, nat_lit 128, nat_lit 80, nat_lit 112],
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 68784226577, nat_lit 16, nat_lit 3779573710887, nat_lit 240, nat_lit 137445638449, nat_lit 48, nat_lit 224, nat_lit 32, nat_lit 96, nat_lit 2490402, nat_lit 2490418, nat_lit 256, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 80, nat_lit 27394066],
  [nat_lit 144, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 2136735762, nat_lit 80, nat_lit 3779573710887, nat_lit 48, nat_lit 40888091148506, nat_lit 112, nat_lit 64, nat_lit 96, nat_lit 160, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 128],
  [nat_lit 16, nat_lit 240, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 64, nat_lit 3779573710887, nat_lit 96, nat_lit 0, nat_lit 32, nat_lit 80, nat_lit 48, nat_lit 256, nat_lit 2490402, nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226],
  [nat_lit 0, nat_lit 16, nat_lit 64, nat_lit 32, nat_lit 240, nat_lit 2490402, nat_lit 2490418, nat_lit 96, nat_lit 307, nat_lit 14942226, nat_lit 208, nat_lit 224, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 2136735762, nat_lit 48, nat_lit 3779573710887, nat_lit 80],
  [nat_lit 144, nat_lit 0, nat_lit 80, nat_lit 128, nat_lit 96, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 160, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 2136735762, nat_lit 112, nat_lit 423362578],
  [nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 64, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 2136735762, nat_lit 192, nat_lit 4981010, nat_lit 224, nat_lit 0, nat_lit 32, nat_lit 208, nat_lit 16, nat_lit 80, nat_lit 2490402, nat_lit 2490418, nat_lit 240],
  [nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 176, nat_lit 64749586, nat_lit 208, nat_lit 137446424785, nat_lit 16, nat_lit 192, nat_lit 160, nat_lit 64, nat_lit 2490402, nat_lit 2490418, nat_lit 224, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48],
  [nat_lit 144, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 80, nat_lit 64749586, nat_lit 48, nat_lit 137446424785, nat_lit 112, nat_lit 64, nat_lit 96, nat_lit 160, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 128],
  [nat_lit 96, nat_lit 48, nat_lit 80, nat_lit 144, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 112, nat_lit 128, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 43087112044822, nat_lit 64, nat_lit 64749586, nat_lit 32, nat_lit 137446424785],
  [nat_lit 137446424785, nat_lit 160, nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402, nat_lit 2490418, nat_lit 64, nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189334, nat_lit 16, nat_lit 64749586, nat_lit 48],
  [nat_lit 14942226, nat_lit 48, nat_lit 32, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 68883841297, nat_lit 96, nat_lit 64749586, nat_lit 128, nat_lit 137446424785, nat_lit 64, nat_lit 112, nat_lit 80, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 144, nat_lit 307],
  [nat_lit 307, nat_lit 14942226, nat_lit 192, nat_lit 208, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 27419073445978, nat_lit 32, nat_lit 64749586, nat_lit 64, nat_lit 137446424785, nat_lit 176, nat_lit 48, nat_lit 16, nat_lit 224, nat_lit 2490402, nat_lit 2490418, nat_lit 80],
  [nat_lit 2490418, nat_lit 240, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 64, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 192, nat_lit 64749586, nat_lit 224, nat_lit 137446424785, nat_lit 32, nat_lit 208, nat_lit 16, nat_lit 80, nat_lit 2490402],
  [nat_lit 15, nat_lit 112, nat_lit 64749586, nat_lit 144, nat_lit 137446424785, nat_lit 80, nat_lit 128, nat_lit 96, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 160, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905],
  [nat_lit 64749618, nat_lit 0, nat_lit 1305670189270, nat_lit 2490402, nat_lit 2490418, nat_lit 1305670713558, nat_lit 307, nat_lit 14942226, nat_lit 288553091989593, nat_lit 1305671762007, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 34865362, nat_lit 1305670713562, nat_lit 0, nat_lit 0, nat_lit 1305671761943],
  [nat_lit 0, nat_lit 1305671761943, nat_lit 64749618, nat_lit 0, nat_lit 69312184529, nat_lit 2490402, nat_lit 2490418, nat_lit 1305670713558, nat_lit 307, nat_lit 14942226, nat_lit 1305671762010, nat_lit 1305671762007, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 68883841297, nat_lit 34865362, nat_lit 4981010, nat_lit 0],
  [nat_lit 447982430716181, nat_lit 27419073445930, nat_lit 1305671761943, nat_lit 64749618, nat_lit 0, nat_lit 1305670189270, nat_lit 2490402, nat_lit 2490418, nat_lit 1305670713558, nat_lit 307, nat_lit 14942226, nat_lit 1305671762010, nat_lit 1305671762007, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305671761943, nat_lit 34865362, nat_lit 1305670713562]]
theorem salez6L3C4_ok : levelOK 2042040 19 salez6ListedT salez6Q true salez6L3C4P salez6L3C4S salez6L3C4G = true := by
  decide +kernel
noncomputable def salez6L3C4O : List Nat := salez6SC4P
theorem salez6L3C4_open : opens 2042040 salez6L3C4P salez6L3C4G = salez6L3C4O := by
  decide +kernel

theorem salez6L3C4_cov3 : Covers 2042040 38798760 salez6Side
    salez6L3C4P
    salez6L3C4O :=
  (levelOK_covers_of (by decide) (by decide) (fun _ hs _ => hs) salez6L3C4_ok salez6L3C4_open)
theorem salez6L3C4_cov4 : Covers 38798760 38798760 (fun _ => True)
    salez6SC4P
    ([] : List Nat) :=
  (splitOK_covers (by decide) salez6SC4_ok)

noncomputable def salez6SC5P : List Nat := [
  3115561, 5157601, 11283721, 2913121, 9039241, 17207401, 37627801, 17835721, 8882161, 23176441, 4327681, 28832161,
  6609961, 31114441, 12856201, 27150481, 3727081, 18021361, 6683881, 14852041, 25062241, 29146321, 37314481, 798001,
  2840041, 8966161, 17134321, 27344521, 31428601, 35512681, 9086281, 13170361, 17254441, 21338521, 23380561, 29506681,
  37674841, 3560761, 7644841, 9686881, 23981161, 38275441, 4041241, 8125321, 12209401, 20377561, 28545721, 38755921]
noncomputable def salez6SC5G : List (List Nat) := [
  [nat_lit 2680059854890, nat_lit 17523466699462],
  [nat_lit 17523466699462, nat_lit 2680059854890],
  [nat_lit 2680059854890, nat_lit 17523466699462],
  [nat_lit 885038153339717, nat_lit 3779571351626],
  [nat_lit 88441969574009, nat_lit 6528351469590, nat_lit 4980882],
  [nat_lit 4329329524774, nat_lit 14418066, nat_lit 88441969574009],
  [nat_lit 14418066, nat_lit 88441969574009, nat_lit 68746872801],
  [nat_lit 2680059854890, nat_lit 112081471537573],
  [nat_lit 885038153339717, nat_lit 3779571351626],
  [nat_lit 3779571351626, nat_lit 4329332015525],
  [nat_lit 192345827840837, nat_lit 2680059854890],
  [nat_lit 112081471537573, nat_lit 2680059854890],
  [nat_lit 2680059854890, nat_lit 192345827840837],
  [nat_lit 2680059854890, nat_lit 112081471537573],
  [nat_lit 2680059854890, nat_lit 112081471537573],
  [nat_lit 192345827840837, nat_lit 2680059854890],
  [nat_lit 2680059854890, nat_lit 112081471537573],
  [nat_lit 192345827840837, nat_lit 2680059854890],
  [nat_lit 68733894801, nat_lit 755914375322, nat_lit 88441969573929],
  [nat_lit 27396066, nat_lit 88441969573929, nat_lit 68733894801],
  [nat_lit 68733894801, nat_lit 755914375322, nat_lit 88441969573929],
  [nat_lit 88441969573929, nat_lit 68733894801, nat_lit 755914375322],
  [nat_lit 68733894801, nat_lit 755914375322, nat_lit 88441969573929],
  [nat_lit 755914375322, nat_lit 88441969573929, nat_lit 68733894801],
  [nat_lit 88441969573929, nat_lit 68733894801, nat_lit 755914375322],
  [nat_lit 88441969573929, nat_lit 68733894801, nat_lit 755914375322],
  [nat_lit 68733894801, nat_lit 27396066, nat_lit 88441969573929],
  [nat_lit 88441969573929, nat_lit 68733894801, nat_lit 755914375322],
  [nat_lit 755914375322, nat_lit 88441969573929, nat_lit 68733894801],
  [nat_lit 68733894801, nat_lit 755914375322, nat_lit 88441969573929],
  [nat_lit 755914375322, nat_lit 88441969573929, nat_lit 68733894801],
  [nat_lit 68733894801, nat_lit 755914375322, nat_lit 88441969573929],
  [nat_lit 88441969573929, nat_lit 68733894801, nat_lit 755914375322],
  [nat_lit 755914375322, nat_lit 88441969573929, nat_lit 68733894801],
  [nat_lit 88441969573929, nat_lit 68733894801, nat_lit 755914375322],
  [nat_lit 88441969573929, nat_lit 68733894801, nat_lit 755914375322],
  [nat_lit 68733894801, nat_lit 27396066, nat_lit 88441969573929],
  [nat_lit 88441969573929, nat_lit 68733894801, nat_lit 755914375322],
  [nat_lit 755914375322, nat_lit 88441969573929, nat_lit 68733894801],
  [nat_lit 88441969573929, nat_lit 68733894801, nat_lit 755914375322],
  [nat_lit 113730735442373, nat_lit 206327781393],
  [nat_lit 755914375322, nat_lit 88441969573929, nat_lit 68733894801],
  [nat_lit 755914375322, nat_lit 88441969573929, nat_lit 68733894801],
  [nat_lit 68733894801, nat_lit 755914375322, nat_lit 88441969573929],
  [nat_lit 88441969573929, nat_lit 68733894801, nat_lit 755914375322],
  [nat_lit 68733894801, nat_lit 755914375322, nat_lit 88441969573929],
  [nat_lit 27396066, nat_lit 88441969573929, nat_lit 68733894801],
  [nat_lit 68733894801, nat_lit 755914375322, nat_lit 88441969573929]]
theorem salez6SC5_ok : splitOK 38798760 salez6Q salez6SC5P salez6SC5G = true := by
  decide +kernel

noncomputable def salez6L3C5S : List Nat := [
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 850921, nat_lit 971041,
  nat_lit 1811881, nat_lit 730801, nat_lit 1932001, nat_lit 1691761, nat_lit 610681, nat_lit 1571641, nat_lit 102481]
noncomputable def salez6L3C5P : List Nat := [
  1073521, 1313761, 1433881, 1914361, 871081, 1499401, 714001, 243601, 483841, 603961, 1204561, 1685041,
  12601, 132721, 733321, 1213801, 1814401, 557761, 798001, 918121, 1518721, 1999201, 5041, 485521,
  605641, 1086121, 1326361, 1446481, 1686721, 1806841, 143641]
noncomputable def salez6L3C5G : List (List Nat) := [
  [nat_lit 9002258923797, nat_lit 15, nat_lit 15, nat_lit 1305671761943, nat_lit 64749618, nat_lit 15, nat_lit 1305670189270, nat_lit 2490402, nat_lit 2490418, nat_lit 1305670713558, nat_lit 307, nat_lit 14942226, nat_lit 1305671762010, nat_lit 22196391378969, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305671761943, nat_lit 34865362],
  [nat_lit 34865362, nat_lit 1305670713562, nat_lit 0, nat_lit 0, nat_lit 1305671761943, nat_lit 64749618, nat_lit 0, nat_lit 1305670189270, nat_lit 2490402, nat_lit 2490418, nat_lit 1305670713558, nat_lit 307, nat_lit 14942226, nat_lit 288553085567001, nat_lit 1305671762007, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305671761943],
  [nat_lit 2490418, nat_lit 1305670713558, nat_lit 307, nat_lit 14942226, nat_lit 1305671762010, nat_lit 1305671762007, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305671761943, nat_lit 34865362, nat_lit 1305670713562, nat_lit 0, nat_lit 137445638449, nat_lit 1305671761943, nat_lit 64749618, nat_lit 0, nat_lit 1305670189270, nat_lit 2490402],
  [nat_lit 1305670189270, nat_lit 2490402, nat_lit 2490418, nat_lit 1305670713558, nat_lit 307, nat_lit 14942226, nat_lit 1305671762010, nat_lit 1305671762007, nat_lit 27394066, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 34865362, nat_lit 1305670713562, nat_lit 0, nat_lit 0, nat_lit 1305671761943, nat_lit 64749618, nat_lit 0],
  [nat_lit 2130331172885, nat_lit 15, nat_lit 4980754, nat_lit 343612325905, nat_lit 15, nat_lit 485627746, nat_lit 3779573710887, nat_lit 0, nat_lit 15, nat_lit 9826885306154, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 2490402, nat_lit 2490418, nat_lit 68724458001, nat_lit 307, nat_lit 14942226, nat_lit 15],
  [nat_lit 1305670189270, nat_lit 2490402, nat_lit 2490418, nat_lit 68724458001, nat_lit 307, nat_lit 14942226, nat_lit 288553085567001, nat_lit 2130331172885, nat_lit 15, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305671761943, nat_lit 34865362, nat_lit 1305670713562, nat_lit 0, nat_lit 0, nat_lit 1305671761943, nat_lit 64749618, nat_lit 0],
  [nat_lit 307, nat_lit 14942226, nat_lit 0, nat_lit 2130331172885, nat_lit 15, nat_lit 4980754, nat_lit 343612325905, nat_lit 0, nat_lit 0, nat_lit 3779573710887, nat_lit 0, nat_lit 15, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 68754342097, nat_lit 2490402, nat_lit 2490418, nat_lit 68724458001],
  [nat_lit 1305670713562, nat_lit 0, nat_lit 15, nat_lit 1305671761943, nat_lit 4981266, nat_lit 16973711016122, nat_lit 1305670189270, nat_lit 2490402, nat_lit 2490418, nat_lit 1305670713558, nat_lit 307, nat_lit 14942226, nat_lit 27394162, nat_lit 1305671762007, nat_lit 15, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 34865362],
  [nat_lit 34865362, nat_lit 1305670713562, nat_lit 0, nat_lit 15, nat_lit 1305671761943, nat_lit 4981266, nat_lit 16973711016122, nat_lit 1305670189270, nat_lit 2490402, nat_lit 2490418, nat_lit 1305670713558, nat_lit 307, nat_lit 14942226, nat_lit 27394162, nat_lit 1305671762007, nat_lit 15, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745],
  [nat_lit 2490418, nat_lit 1305670713558, nat_lit 307, nat_lit 14942226, nat_lit 27394162, nat_lit 1305671762007, nat_lit 15, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305671761943, nat_lit 34865362, nat_lit 1305670713562, nat_lit 0, nat_lit 15, nat_lit 1305671761943, nat_lit 4981266, nat_lit 16973711016122, nat_lit 1305670189270, nat_lit 2490402],
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 1305671761943, nat_lit 34865362, nat_lit 1305670713562, nat_lit 447982430716181, nat_lit 27419073445930, nat_lit 1305671761943, nat_lit 4981266, nat_lit 16973711016122, nat_lit 1305670189270, nat_lit 2490402, nat_lit 2490418, nat_lit 1305670713558, nat_lit 307, nat_lit 14942226, nat_lit 27394162, nat_lit 1305671762007, nat_lit 27419071873578],
  [nat_lit 1305671762007, nat_lit 15, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305671761943, nat_lit 34865362, nat_lit 1305670713562, nat_lit 0, nat_lit 15, nat_lit 1305671761943, nat_lit 4981266, nat_lit 16973711016122, nat_lit 1305670189270, nat_lit 2490402, nat_lit 2490418, nat_lit 1305670713558, nat_lit 307, nat_lit 14942226, nat_lit 27394162],
  [nat_lit 0, nat_lit 307, nat_lit 14942226, nat_lit 27394162, nat_lit 0, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 0, nat_lit 3779571355818, nat_lit 1492518319594085, nat_lit 16973710885369, nat_lit 9826885305242, nat_lit 4981266, nat_lit 0, nat_lit 16973713637398, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 0, nat_lit 3779571355818, nat_lit 1492518319594085, nat_lit 16973710885369, nat_lit 9826885305242, nat_lit 4981266, nat_lit 0, nat_lit 16973713637398, nat_lit 2490402, nat_lit 2490418, nat_lit 0, nat_lit 307, nat_lit 14942226, nat_lit 27394162, nat_lit 0, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329],
  [nat_lit 16973713637398, nat_lit 2490402, nat_lit 2490418, nat_lit 340505034626645, nat_lit 307, nat_lit 14942226, nat_lit 27394162, nat_lit 0, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 186298504330389, nat_lit 3779571355818, nat_lit 1492518319594085, nat_lit 16973710885369, nat_lit 9826885305242, nat_lit 4981266, nat_lit 0],
  [nat_lit 4981266, nat_lit 0, nat_lit 16973713637398, nat_lit 2490402, nat_lit 2490418, nat_lit 0, nat_lit 307, nat_lit 14942226, nat_lit 27394162, nat_lit 0, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 0, nat_lit 3779571355818, nat_lit 1492518319594085, nat_lit 16973710885369, nat_lit 9826885305242],
  [nat_lit 14942226, nat_lit 27394162, nat_lit 0, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 0, nat_lit 3779571355818, nat_lit 1492518319594085, nat_lit 16973710885369, nat_lit 9826885305242, nat_lit 4981266, nat_lit 0, nat_lit 16973713637398, nat_lit 2490402, nat_lit 2490418, nat_lit 0, nat_lit 307],
  [nat_lit 16973710890854, nat_lit 2490402, nat_lit 2490418, nat_lit 15, nat_lit 307, nat_lit 14942226, nat_lit 27394162, nat_lit 15, nat_lit 6528351993894, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 15, nat_lit 16973712982038, nat_lit 15, nat_lit 6528350421418, nat_lit 16973713637658, nat_lit 4981266, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 2490402, nat_lit 2490418, nat_lit 15, nat_lit 307, nat_lit 14942226, nat_lit 27394162, nat_lit 15, nat_lit 6528351993894, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 15, nat_lit 3779571355818, nat_lit 15, nat_lit 6528350421418, nat_lit 15, nat_lit 4981266],
  [nat_lit 6528351993894, nat_lit 4980754, nat_lit 343612325905, nat_lit 288553086746745, nat_lit 15, nat_lit 3779571355818, nat_lit 15, nat_lit 6528350421418, nat_lit 15, nat_lit 4981266, nat_lit 15, nat_lit 15, nat_lit 2490402, nat_lit 2490418, nat_lit 15, nat_lit 307, nat_lit 14942226, nat_lit 27394162, nat_lit 15],
  [nat_lit 137565962449, nat_lit 15, nat_lit 4981266, nat_lit 15, nat_lit 15, nat_lit 2490402, nat_lit 2490418, nat_lit 340505034626645, nat_lit 307, nat_lit 14942226, nat_lit 27394162, nat_lit 15, nat_lit 6528351993894, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528353697818, nat_lit 186298504330389, nat_lit 3779571355818, nat_lit 15],
  [nat_lit 3779571355818, nat_lit 15, nat_lit 6528350421418, nat_lit 15, nat_lit 4981266, nat_lit 15, nat_lit 69205104481, nat_lit 2490402, nat_lit 2490418, nat_lit 15, nat_lit 307, nat_lit 14942226, nat_lit 27394162, nat_lit 15, nat_lit 6528351993894, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528353697818, nat_lit 15],
  [nat_lit 96, nat_lit 64749586, nat_lit 16, nat_lit 137446424785, nat_lit 128, nat_lit 80, nat_lit 112, nat_lit 176, nat_lit 2490402, nat_lit 2490418, nat_lit 32, nat_lit 307, nat_lit 14942226, nat_lit 144, nat_lit 160, nat_lit 16973710884905, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189242],
  [nat_lit 343612325905, nat_lit 1305670189242, nat_lit 144, nat_lit 64749586, nat_lit 176, nat_lit 137446424785, nat_lit 112, nat_lit 160, nat_lit 128, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 192, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 16, nat_lit 16973710884905, nat_lit 4980754],
  [nat_lit 240, nat_lit 2490402, nat_lit 2490418, nat_lit 96, nat_lit 307, nat_lit 14942226, nat_lit 208, nat_lit 224, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189242, nat_lit 48, nat_lit 64749586, nat_lit 80, nat_lit 137446424785, nat_lit 16, nat_lit 64, nat_lit 32],
  [nat_lit 144, nat_lit 112, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 176, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 64, nat_lit 16973710884905, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 128, nat_lit 64749586, nat_lit 160, nat_lit 137446424785, nat_lit 96],
  [nat_lit 48, nat_lit 224, nat_lit 32, nat_lit 96, nat_lit 2490402, nat_lit 2490418, nat_lit 256, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 80, nat_lit 16973710884905, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 16, nat_lit 64749586, nat_lit 240, nat_lit 137446424785],
  [nat_lit 48, nat_lit 64, nat_lit 16973710884905, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189242, nat_lit 192, nat_lit 64749586, nat_lit 224, nat_lit 137446424785, nat_lit 32, nat_lit 208, nat_lit 16, nat_lit 80, nat_lit 2490402, nat_lit 2490418, nat_lit 240, nat_lit 307, nat_lit 14942226],
  [nat_lit 14942226, nat_lit 128, nat_lit 144, nat_lit 16973710884905, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189242, nat_lit 80, nat_lit 64749586, nat_lit 48, nat_lit 137446424785, nat_lit 112, nat_lit 64, nat_lit 96, nat_lit 160, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307],
  [nat_lit 64, nat_lit 137446424785, nat_lit 176, nat_lit 48, nat_lit 16, nat_lit 224, nat_lit 2490402, nat_lit 2490418, nat_lit 80, nat_lit 307, nat_lit 14942226, nat_lit 192, nat_lit 208, nat_lit 16973710884905, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189242, nat_lit 32, nat_lit 64749586],
  [nat_lit 144, nat_lit 208, nat_lit 2490402, nat_lit 2490418, nat_lit 64, nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 16, nat_lit 1305671499866, nat_lit 48, nat_lit 16973710885369, nat_lit 160, nat_lit 32]]
theorem salez6L3C5_ok : levelOK 2042040 19 salez6ListedT salez6Q true salez6L3C5P salez6L3C5S salez6L3C5G = true := by
  decide +kernel
noncomputable def salez6L3C5O : List Nat := salez6SC5P
theorem salez6L3C5_open : opens 2042040 salez6L3C5P salez6L3C5G = salez6L3C5O := by
  decide +kernel

theorem salez6L3C5_cov3 : Covers 2042040 38798760 salez6Side
    salez6L3C5P
    salez6L3C5O :=
  (levelOK_covers_of (by decide) (by decide) (fun _ hs _ => hs) salez6L3C5_ok salez6L3C5_open)
theorem salez6L3C5_cov4 : Covers 38798760 38798760 (fun _ => True)
    salez6SC5P
    ([] : List Nat) :=
  (splitOK_covers (by decide) salez6SC5_ok)

noncomputable def salez6L3C6S : List Nat := [
  nat_lit 1303681, nat_lit 1063441, nat_lit 2024401, nat_lit 943321, nat_lit 222601, nat_lit 342721, nat_lit 1183561, nat_lit 906361, nat_lit 1867321, nat_lit 786241, nat_lit 65521, nat_lit 185641,
  nat_lit 1026481, nat_lit 1987441, nat_lit 1146601, nat_lit 1414561, nat_lit 693841, nat_lit 813961, nat_lit 1654801, nat_lit 573721, nat_lit 1774921, nat_lit 1534681, nat_lit 453601, nat_lit 499801,
  nat_lit 1340641, nat_lit 259561, nat_lit 1460761, nat_lit 1220521, nat_lit 139441, nat_lit 1100401, nat_lit 379681]
noncomputable def salez6L3C6P : List Nat := [
  383881, 504001, 744241, 864361, 1104601, 1585081, 1705201, 32761, 273001, 393121, 633361, 1113841,
  1233961, 1714441, 1954681, 78961, 319201, 799681, 919801, 1400281, 1640521, 1760641, 2000881, 328441,
  448561, 929041, 1169281, 1289401, 1529641, 1649761, 1890001]
noncomputable def salez6L3C6G : List (List Nat) := [
  [nat_lit 112, nat_lit 80, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 144, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 32, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 96, nat_lit 1305671499866, nat_lit 128, nat_lit 16973710885369, nat_lit 64],
  [nat_lit 16, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 80, nat_lit 1305671499866, nat_lit 112, nat_lit 16973710885369, nat_lit 48, nat_lit 96, nat_lit 64, nat_lit 272, nat_lit 2490402, nat_lit 2490418, nat_lit 128, nat_lit 307, nat_lit 14942226, nat_lit 32],
  [nat_lit 96, nat_lit 16, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 144, nat_lit 423362578, nat_lit 176, nat_lit 16973710885369, nat_lit 112, nat_lit 160, nat_lit 128, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 192, nat_lit 307, nat_lit 14942226],
  [nat_lit 16973710885369, nat_lit 64, nat_lit 16, nat_lit 48, nat_lit 112, nat_lit 2490402, nat_lit 2490418, nat_lit 272, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 96, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 32, nat_lit 4981010, nat_lit 256],
  [nat_lit 208, nat_lit 16973710885369, nat_lit 16, nat_lit 192, nat_lit 160, nat_lit 64, nat_lit 2490402, nat_lit 2490418, nat_lit 224, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 176, nat_lit 1305671499866],
  [nat_lit 32, nat_lit 1305671499866, nat_lit 64, nat_lit 16973710885369, nat_lit 176, nat_lit 48, nat_lit 16, nat_lit 224, nat_lit 2490402, nat_lit 2490418, nat_lit 80, nat_lit 307, nat_lit 14942226, nat_lit 192, nat_lit 208, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329],
  [nat_lit 2490418, nat_lit 288, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 112, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 48, nat_lit 1305671499866, nat_lit 16, nat_lit 137445638449, nat_lit 80, nat_lit 32, nat_lit 64, nat_lit 128, nat_lit 2490402],
  [nat_lit 144, nat_lit 112, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 176, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 64, nat_lit 1305670189946, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189242, nat_lit 128, nat_lit 1305671499866, nat_lit 160, nat_lit 1305671499802, nat_lit 96],
  [nat_lit 32, nat_lit 208, nat_lit 16, nat_lit 80, nat_lit 2490402, nat_lit 2490418, nat_lit 240, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 64, nat_lit 1305670189338, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189242, nat_lit 192, nat_lit 423362578, nat_lit 224, nat_lit 1305671499802],
  [nat_lit 128, nat_lit 144, nat_lit 1305670189946, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189242, nat_lit 80, nat_lit 4981010, nat_lit 48, nat_lit 1305671499802, nat_lit 112, nat_lit 64, nat_lit 96, nat_lit 160, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226],
  [nat_lit 14942226, nat_lit 80, nat_lit 96, nat_lit 1305670189946, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189242, nat_lit 32, nat_lit 1305671499866, nat_lit 256, nat_lit 1305671499802, nat_lit 64, nat_lit 16, nat_lit 48, nat_lit 112, nat_lit 2490402, nat_lit 2490418, nat_lit 272, nat_lit 307],
  [nat_lit 128, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 16, nat_lit 1305670189946, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189242, nat_lit 80, nat_lit 1305671499866, nat_lit 112, nat_lit 1305671499802, nat_lit 48, nat_lit 96, nat_lit 64, nat_lit 272, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 96, nat_lit 1305671499866, nat_lit 16, nat_lit 137445638449, nat_lit 128, nat_lit 80, nat_lit 112, nat_lit 176, nat_lit 2490402, nat_lit 2490418, nat_lit 32, nat_lit 307, nat_lit 14942226, nat_lit 144, nat_lit 160, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189242],
  [nat_lit 343612325905, nat_lit 22196391117241, nat_lit 48, nat_lit 1305671499866, nat_lit 80, nat_lit 1305671499802, nat_lit 16, nat_lit 64, nat_lit 32, nat_lit 240, nat_lit 2490402, nat_lit 2490418, nat_lit 96, nat_lit 307, nat_lit 14942226, nat_lit 208, nat_lit 224, nat_lit 1305670189946, nat_lit 4980754],
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 144, nat_lit 1305671499866, nat_lit 176, nat_lit 1305671499802, nat_lit 112, nat_lit 160, nat_lit 128, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 192, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 16, nat_lit 1305670189946],
  [nat_lit 272, nat_lit 2490402, nat_lit 2490418, nat_lit 128, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 16, nat_lit 1305670189946, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189242, nat_lit 80, nat_lit 4981010, nat_lit 112, nat_lit 1305671499802, nat_lit 48, nat_lit 96, nat_lit 64],
  [nat_lit 16, nat_lit 224, nat_lit 2490402, nat_lit 2490418, nat_lit 80, nat_lit 307, nat_lit 14942226, nat_lit 192, nat_lit 208, nat_lit 1305670189946, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189242, nat_lit 32, nat_lit 119278866, nat_lit 64, nat_lit 1305671499802, nat_lit 176, nat_lit 48],
  [nat_lit 32, nat_lit 208, nat_lit 16, nat_lit 80, nat_lit 2490402, nat_lit 2490418, nat_lit 240, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 64, nat_lit 1305670189946, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189242, nat_lit 192, nat_lit 119278866, nat_lit 224, nat_lit 1305671499802],
  [nat_lit 48, nat_lit 32, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189242, nat_lit 96, nat_lit 119278866, nat_lit 128, nat_lit 137445638449, nat_lit 64, nat_lit 112, nat_lit 80, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 144, nat_lit 307, nat_lit 14942226],
  [nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48, nat_lit 1305670189946, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 176, nat_lit 119278866, nat_lit 208, nat_lit 1305671499802, nat_lit 16, nat_lit 192, nat_lit 160, nat_lit 64, nat_lit 2490402, nat_lit 2490418, nat_lit 224],
  [nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 112, nat_lit 128, nat_lit 1305670189946, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 64, nat_lit 119278866, nat_lit 32, nat_lit 1305671499802, nat_lit 96, nat_lit 48, nat_lit 80, nat_lit 144, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 48, nat_lit 119278866, nat_lit 16, nat_lit 1305671499802, nat_lit 80, nat_lit 32, nat_lit 64, nat_lit 128, nat_lit 2490402, nat_lit 2490418, nat_lit 288, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 112, nat_lit 1305670189946, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189242],
  [nat_lit 1305670189242, nat_lit 16, nat_lit 423362578, nat_lit 48, nat_lit 1305671499802, nat_lit 160, nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402, nat_lit 2490418, nat_lit 64, nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192, nat_lit 1305670189338, nat_lit 4980754, nat_lit 343612325905],
  [nat_lit 160, nat_lit 1305670189946, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189242, nat_lit 96, nat_lit 1305671499866, nat_lit 16, nat_lit 1305671499802, nat_lit 128, nat_lit 80, nat_lit 112, nat_lit 176, nat_lit 2490402, nat_lit 2490418, nat_lit 32, nat_lit 307, nat_lit 14942226, nat_lit 144],
  [nat_lit 32, nat_lit 208, nat_lit 16, nat_lit 80, nat_lit 2490402, nat_lit 2490418, nat_lit 240, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 64, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189242, nat_lit 192, nat_lit 64749842, nat_lit 224, nat_lit 137445638449],
  [nat_lit 48, nat_lit 1305671499802, nat_lit 112, nat_lit 64, nat_lit 96, nat_lit 160, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 128, nat_lit 144, nat_lit 1305670189946, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 80, nat_lit 1305671499866],
  [nat_lit 1305671499866, nat_lit 80, nat_lit 1305671499802, nat_lit 16, nat_lit 64, nat_lit 32, nat_lit 240, nat_lit 2490402, nat_lit 2490418, nat_lit 96, nat_lit 307, nat_lit 14942226, nat_lit 208, nat_lit 224, nat_lit 1305670189946, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 48],
  [nat_lit 80, nat_lit 307, nat_lit 14942226, nat_lit 192, nat_lit 208, nat_lit 1305670189946, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189242, nat_lit 32, nat_lit 1305671499866, nat_lit 64, nat_lit 1305671499802, nat_lit 176, nat_lit 48, nat_lit 16, nat_lit 224, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 2490418, nat_lit 160, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 1305670189338, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189242, nat_lit 112, nat_lit 423362578, nat_lit 144, nat_lit 1305671499802, nat_lit 80, nat_lit 128, nat_lit 96, nat_lit 32, nat_lit 2490402],
  [nat_lit 1305670189242, nat_lit 176, nat_lit 4981010, nat_lit 208, nat_lit 1305671499802, nat_lit 16, nat_lit 192, nat_lit 160, nat_lit 64, nat_lit 2490402, nat_lit 2490418, nat_lit 224, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48, nat_lit 1305670189946, nat_lit 4980754, nat_lit 343612325905],
  [nat_lit 343612325905, nat_lit 1305670189242, nat_lit 128, nat_lit 1305671499866, nat_lit 160, nat_lit 137565962449, nat_lit 96, nat_lit 144, nat_lit 112, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 176, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 64, nat_lit 1305670189946, nat_lit 4980754]]
theorem salez6L3C6_ok : levelOK 2042040 19 salez6ListedT salez6Q true salez6L3C6P salez6L3C6S salez6L3C6G = true := by
  decide +kernel
noncomputable def salez6L3C6O : List Nat := ([] : List Nat)
theorem salez6L3C6_open : opens 2042040 salez6L3C6P salez6L3C6G = salez6L3C6O := by
  decide +kernel

theorem salez6L3C6_cov3 : Covers 2042040 38798760 salez6Side
    salez6L3C6P
    salez6L3C6O :=
  (levelOK_covers_of (by decide) (by decide) (fun _ hs _ => hs) salez6L3C6_ok salez6L3C6_open)

noncomputable def salez6L3C7S : List Nat := [
  nat_lit 1617841, nat_lit 1377601, nat_lit 296521, nat_lit 1257481, nat_lit 536761, nat_lit 656881, nat_lit 1497721, nat_lit 416641, nat_lit 104161, nat_lit 1905961, nat_lit 824881, nat_lit 1785841,
  nat_lit 1065121, nat_lit 1185241, nat_lit 2026081, nat_lit 945001, nat_lit 510721, nat_lit 1471681, nat_lit 750961, nat_lit 871081, nat_lit 1711921, nat_lit 630841, nat_lit 1832041, nat_lit 1591801,
  nat_lit 1869001, nat_lit 787921, nat_lit 1989121, nat_lit 1748881, nat_lit 667801, nat_lit 1628761, nat_lit 908041]
noncomputable def salez6L3C7P : List Nat := [
  226801, 346921, 587161, 707281, 947521, 1428001, 1548121, 2028601, 155401, 275521, 515761, 635881,
  876121, 1356601, 1476721, 1957201, 44521, 164641, 404881, 885361, 1005481, 1485961, 1726201, 1846321,
  63001, 543481, 783721, 903841, 1144081, 1264201, 1504441]
noncomputable def salez6L3C7G : List (List Nat) := [
  [nat_lit 32, nat_lit 1305671499802, nat_lit 144, nat_lit 16, nat_lit 128, nat_lit 192, nat_lit 2490402, nat_lit 2490418, nat_lit 48, nat_lit 307, nat_lit 14942226, nat_lit 160, nat_lit 176, nat_lit 1305670189946, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 112, nat_lit 1305671499866],
  [nat_lit 307, nat_lit 14942226, nat_lit 144, nat_lit 160, nat_lit 127008978, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189242, nat_lit 96, nat_lit 1305671499866, nat_lit 16, nat_lit 1305671499802, nat_lit 128, nat_lit 80, nat_lit 112, nat_lit 176, nat_lit 2490402, nat_lit 2490418, nat_lit 32],
  [nat_lit 112, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 240, nat_lit 1305670189338, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189242, nat_lit 64, nat_lit 423362578, nat_lit 96, nat_lit 1305671499802, nat_lit 32, nat_lit 80, nat_lit 48, nat_lit 256, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 128, nat_lit 4981010, nat_lit 160, nat_lit 1305671499802, nat_lit 96, nat_lit 144, nat_lit 112, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 176, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 64, nat_lit 1305670189946, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189242],
  [nat_lit 1305670189242, nat_lit 80, nat_lit 1305671499866, nat_lit 112, nat_lit 1305671499802, nat_lit 48, nat_lit 96, nat_lit 64, nat_lit 272, nat_lit 2490402, nat_lit 2490418, nat_lit 128, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 16, nat_lit 1305670189946, nat_lit 4980754, nat_lit 343612325905],
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189242, nat_lit 48, nat_lit 1305671499866, nat_lit 16, nat_lit 1305671499802, nat_lit 80, nat_lit 32, nat_lit 64, nat_lit 128, nat_lit 2490402, nat_lit 2490418, nat_lit 288, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 112, nat_lit 1305670189946],
  [nat_lit 128, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 192, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 16, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 68784226577, nat_lit 144, nat_lit 1305671499866, nat_lit 176, nat_lit 137445638449, nat_lit 112, nat_lit 160],
  [nat_lit 64, nat_lit 16, nat_lit 48, nat_lit 112, nat_lit 2490402, nat_lit 2490418, nat_lit 272, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 96, nat_lit 1305670189946, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 32, nat_lit 1305671499866, nat_lit 256, nat_lit 1305671499802],
  [nat_lit 307, nat_lit 14942226, nat_lit 208, nat_lit 224, nat_lit 6528351076538, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 48, nat_lit 3779571351862, nat_lit 80, nat_lit 6528351731738, nat_lit 16, nat_lit 64, nat_lit 32, nat_lit 240, nat_lit 2490402, nat_lit 2490418, nat_lit 96],
  [nat_lit 3779571351862, nat_lit 48, nat_lit 6528351731738, nat_lit 160, nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402, nat_lit 2490418, nat_lit 64, nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192, nat_lit 6528351076538, nat_lit 4980754, nat_lit 343612325905, nat_lit 68838755601, nat_lit 16],
  [nat_lit 96, nat_lit 423362578, nat_lit 128, nat_lit 6528351731738, nat_lit 64, nat_lit 112, nat_lit 80, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 144, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 32, nat_lit 1305670189338, nat_lit 4980754, nat_lit 343612325905, nat_lit 68838755601],
  [nat_lit 2490418, nat_lit 208, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 32, nat_lit 6528351076538, nat_lit 4980754, nat_lit 343612325905, nat_lit 68838755601, nat_lit 160, nat_lit 4981010, nat_lit 192, nat_lit 6528351731738, nat_lit 128, nat_lit 176, nat_lit 144, nat_lit 48, nat_lit 2490402],
  [nat_lit 2490402, nat_lit 2490418, nat_lit 160, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 6528351076538, nat_lit 4980754, nat_lit 343612325905, nat_lit 68838755601, nat_lit 112, nat_lit 3779571351862, nat_lit 144, nat_lit 6528351731738, nat_lit 80, nat_lit 128, nat_lit 96, nat_lit 32],
  [nat_lit 96, nat_lit 160, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 128, nat_lit 144, nat_lit 6528351076538, nat_lit 4980754, nat_lit 343612325905, nat_lit 68838755601, nat_lit 80, nat_lit 3779571351862, nat_lit 48, nat_lit 6528351731738, nat_lit 112, nat_lit 64],
  [nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 68838755601, nat_lit 176, nat_lit 3779571351862, nat_lit 208, nat_lit 137445638449, nat_lit 16, nat_lit 192, nat_lit 160, nat_lit 64, nat_lit 2490402, nat_lit 2490418, nat_lit 224, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48],
  [nat_lit 112, nat_lit 128, nat_lit 12850542281014, nat_lit 4980754, nat_lit 343612325905, nat_lit 68838755601, nat_lit 64, nat_lit 3779571351862, nat_lit 32, nat_lit 6528351731738, nat_lit 96, nat_lit 48, nat_lit 80, nat_lit 144, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226],
  [nat_lit 240, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 64, nat_lit 1305670189338, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189334, nat_lit 192, nat_lit 423362578, nat_lit 224, nat_lit 6528351731738, nat_lit 32, nat_lit 208, nat_lit 16, nat_lit 80, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 64, nat_lit 4981010, nat_lit 32, nat_lit 6528351731738, nat_lit 96, nat_lit 48, nat_lit 80, nat_lit 144, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 112, nat_lit 128, nat_lit 6528351993894, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421178],
  [nat_lit 6528350421178, nat_lit 16, nat_lit 3779571351862, nat_lit 240, nat_lit 137565962449, nat_lit 48, nat_lit 224, nat_lit 32, nat_lit 96, nat_lit 2490402, nat_lit 2490418, nat_lit 256, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 80, nat_lit 6528351993894, nat_lit 4980754, nat_lit 343612325905],
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421178, nat_lit 64, nat_lit 3779571351862, nat_lit 96, nat_lit 6528351731738, nat_lit 32, nat_lit 80, nat_lit 48, nat_lit 256, nat_lit 2490402, nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 240, nat_lit 6528351993894],
  [nat_lit 96, nat_lit 160, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 128, nat_lit 144, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421178, nat_lit 80, nat_lit 64749842, nat_lit 48, nat_lit 137445638449, nat_lit 112, nat_lit 64],
  [nat_lit 16, nat_lit 64, nat_lit 32, nat_lit 240, nat_lit 2490402, nat_lit 2490418, nat_lit 96, nat_lit 307, nat_lit 14942226, nat_lit 208, nat_lit 224, nat_lit 6528351993894, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 48, nat_lit 3779571351862, nat_lit 80, nat_lit 6528351731738],
  [nat_lit 6528351731738, nat_lit 96, nat_lit 144, nat_lit 112, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 176, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 64, nat_lit 6528351993894, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 128, nat_lit 3779571351862, nat_lit 160],
  [nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 6528351993894, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421178, nat_lit 112, nat_lit 3779571351862, nat_lit 144, nat_lit 6528351731738, nat_lit 80, nat_lit 128, nat_lit 96, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 160, nat_lit 307],
  [nat_lit 112, nat_lit 2490402, nat_lit 2490418, nat_lit 272, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 96, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 68784226577, nat_lit 32, nat_lit 3779571351862, nat_lit 256, nat_lit 137445638449, nat_lit 64, nat_lit 16, nat_lit 48],
  [nat_lit 16, nat_lit 128, nat_lit 192, nat_lit 2490402, nat_lit 2490418, nat_lit 48, nat_lit 307, nat_lit 14942226, nat_lit 160, nat_lit 176, nat_lit 12850542281014, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 112, nat_lit 3779571351862, nat_lit 32, nat_lit 6528351731738, nat_lit 144],
  [nat_lit 48, nat_lit 96, nat_lit 64, nat_lit 272, nat_lit 2490402, nat_lit 2490418, nat_lit 128, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 16, nat_lit 6528351076538, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 80, nat_lit 3779571351862, nat_lit 112, nat_lit 6528351731738],
  [nat_lit 16, nat_lit 240, nat_lit 127008978, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421178, nat_lit 64, nat_lit 3779571351862, nat_lit 96, nat_lit 6528351731738, nat_lit 32, nat_lit 80, nat_lit 48, nat_lit 256, nat_lit 2490402, nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226],
  [nat_lit 14942226, nat_lit 96, nat_lit 16, nat_lit 1305670189338, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189334, nat_lit 144, nat_lit 423362578, nat_lit 176, nat_lit 6528351731738, nat_lit 112, nat_lit 160, nat_lit 128, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 192, nat_lit 307],
  [nat_lit 240, nat_lit 6528351731738, nat_lit 48, nat_lit 224, nat_lit 32, nat_lit 96, nat_lit 2490402, nat_lit 2490418, nat_lit 256, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 80, nat_lit 6528351076538, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421178, nat_lit 16, nat_lit 4981010],
  [nat_lit 3779571351862, nat_lit 192, nat_lit 6528351731738, nat_lit 128, nat_lit 176, nat_lit 144, nat_lit 48, nat_lit 2490402, nat_lit 2490418, nat_lit 208, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 32, nat_lit 6528351076538, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421178, nat_lit 160]]
theorem salez6L3C7_ok : levelOK 2042040 19 salez6ListedT salez6Q true salez6L3C7P salez6L3C7S salez6L3C7G = true := by
  decide +kernel
noncomputable def salez6L3C7O : List Nat := ([] : List Nat)
theorem salez6L3C7_open : opens 2042040 salez6L3C7P salez6L3C7G = salez6L3C7O := by
  decide +kernel

theorem salez6L3C7_cov3 : Covers 2042040 38798760 salez6Side
    salez6L3C7P
    salez6L3C7O :=
  (levelOK_covers_of (by decide) (by decide) (fun _ hs _ => hs) salez6L3C7_ok salez6L3C7_open)

noncomputable def salez6L3C8S : List Nat := [
  nat_lit 1028161, nat_lit 981961, nat_lit 1942921, nat_lit 1222201, nat_lit 1342321, nat_lit 141121, nat_lit 1102081, nat_lit 261241, nat_lit 21001]
noncomputable def salez6L3C8P : List Nat := [
  1984921, 201601, 321721, 561961, 1042441, 1162561, 1643041, 1883281, 2003401]
noncomputable def salez6L3C8G : List (List Nat) := [
  [nat_lit 6528350421178, nat_lit 16, nat_lit 3779571351862, nat_lit 48, nat_lit 6528351731738, nat_lit 160, nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402, nat_lit 2490418, nat_lit 64, nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192, nat_lit 6528351076538, nat_lit 4980754, nat_lit 343612325905],
  [nat_lit 208, nat_lit 224, nat_lit 16973710884905, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189334, nat_lit 48, nat_lit 64749586, nat_lit 80, nat_lit 137446424785, nat_lit 16, nat_lit 64, nat_lit 32, nat_lit 240, nat_lit 2490402, nat_lit 2490418, nat_lit 96, nat_lit 307, nat_lit 14942226],
  [nat_lit 137446424785, nat_lit 80, nat_lit 128, nat_lit 96, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 160, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 16973710884905, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421178, nat_lit 112, nat_lit 64749586, nat_lit 144],
  [nat_lit 96, nat_lit 137446424785, nat_lit 32, nat_lit 80, nat_lit 48, nat_lit 256, nat_lit 2490402, nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 240, nat_lit 16973710884905, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421178, nat_lit 64, nat_lit 64749586],
  [nat_lit 32, nat_lit 64749586, nat_lit 256, nat_lit 137446424785, nat_lit 64, nat_lit 16, nat_lit 48, nat_lit 112, nat_lit 2490402, nat_lit 2490418, nat_lit 272, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 96, nat_lit 16973710884905, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421178],
  [nat_lit 2490418, nat_lit 192, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 16, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421178, nat_lit 144, nat_lit 64749586, nat_lit 176, nat_lit 137446424785, nat_lit 112, nat_lit 160, nat_lit 128, nat_lit 32, nat_lit 2490402],
  [nat_lit 96, nat_lit 2490402, nat_lit 2490418, nat_lit 256, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 80, nat_lit 16973710884905, nat_lit 4980754, nat_lit 343612325905, nat_lit 22196391117241, nat_lit 16, nat_lit 64749586, nat_lit 240, nat_lit 137446424785, nat_lit 48, nat_lit 224, nat_lit 32],
  [nat_lit 128, nat_lit 192, nat_lit 2490402, nat_lit 2490418, nat_lit 48, nat_lit 307, nat_lit 14942226, nat_lit 160, nat_lit 176, nat_lit 16973710884905, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 112, nat_lit 64749586, nat_lit 32, nat_lit 137446424785, nat_lit 144, nat_lit 16],
  [nat_lit 16973710884905, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421178, nat_lit 96, nat_lit 64749586, nat_lit 16, nat_lit 137446424785, nat_lit 128, nat_lit 80, nat_lit 112, nat_lit 176, nat_lit 2490402, nat_lit 2490418, nat_lit 32, nat_lit 307, nat_lit 14942226, nat_lit 144, nat_lit 160]]
theorem salez6L3C8_ok : levelOK 2042040 19 salez6ListedT salez6Q true salez6L3C8P salez6L3C8S salez6L3C8G = true := by
  decide +kernel
noncomputable def salez6L3C8O : List Nat := ([] : List Nat)
theorem salez6L3C8_open : opens 2042040 salez6L3C8P salez6L3C8G = salez6L3C8O := by
  decide +kernel

theorem salez6L3C8_cov3 : Covers 2042040 38798760 salez6Side
    salez6L3C8P
    salez6L3C8O :=
  (levelOK_covers_of (by decide) (by decide) (fun _ hs _ => hs) salez6L3C8_ok salez6L3C8_open)

noncomputable def salez6SC6P : List Nat := [
  26637241, 20751361, 28919521, 23033641, 31201801, 4775401, 12943561, 9339961, 17508121, 11622241, 19790401, 1532161,
  32162761, 16186801, 24354961]
noncomputable def salez6SC6G : List (List Nat) := [
  [nat_lit 2680059854890, nat_lit 68726292657],
  [nat_lit 68726292657, nat_lit 2680059854890],
  [nat_lit 68726292657, nat_lit 2680059854890],
  [nat_lit 2680059854890, nat_lit 68726292657],
  [nat_lit 2680059854890, nat_lit 68726292657],
  [nat_lit 2680059854890, nat_lit 68726292657],
  [nat_lit 2680059854890, nat_lit 68726292657],
  [nat_lit 2680059854890, nat_lit 68726292657],
  [nat_lit 2680059854890, nat_lit 68726292657],
  [nat_lit 68726292657, nat_lit 2680059854890],
  [nat_lit 68726292657, nat_lit 2680059854890],
  [nat_lit 68726292657, nat_lit 2680059854890],
  [nat_lit 2680059854890, nat_lit 68726292657],
  [nat_lit 68726292657, nat_lit 2680059854890],
  [nat_lit 68726292657, nat_lit 2680059854890]]
theorem salez6SC6_ok : splitOK 38798760 salez6Q salez6SC6P salez6SC6G = true := by
  decide +kernel

noncomputable def salez6L3C9S : List Nat := [
  nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 714001, nat_lit 1554841, nat_lit 473761, nat_lit 1674961,
  nat_lit 1434721, nat_lit 353641, nat_lit 1314601, nat_lit 593881, nat_lit 0, nat_lit 316681, nat_lit 1517881, nat_lit 1277641, nat_lit 196561, nat_lit 1157521, nat_lit 436801, nat_lit 556921,
  nat_lit 1397761, nat_lit 1356841, nat_lit 1476961, nat_lit 275761, nat_lit 1236721, nat_lit 395881, nat_lit 155641]
noncomputable def salez6L3C9P : List Nat := [
  90721, 330961, 571201, 691321, 1171801, 1412041, 1532161, 1892521, 99961, 220081, 700561, 940801,
  1060921, 1301161, 1421281, 1661521, 1901761, 229321, 469561, 589681, 829921, 950041, 1190281, 1670761,
  1790881, 961, 481441, 601561, 1082041, 1322281, 1442401]
noncomputable def salez6L3C9G : List (List Nat) := [
  [nat_lit 14942226, nat_lit 1305671762010, nat_lit 1305671762007, nat_lit 6528351076538, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305671761943, nat_lit 34865362, nat_lit 3779571351862, nat_lit 447982430716181, nat_lit 6528351731738, nat_lit 1305671761943, nat_lit 64749618, nat_lit 15, nat_lit 1305670189270, nat_lit 2490402, nat_lit 2490418, nat_lit 1305670713558, nat_lit 307],
  [nat_lit 307, nat_lit 14942226, nat_lit 1305671762010, nat_lit 22196391378969, nat_lit 6528351076538, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305671761943, nat_lit 34865362, nat_lit 9002258923797, nat_lit 15, nat_lit 6528351731738, nat_lit 1305671761943, nat_lit 64749618, nat_lit 15, nat_lit 1305670189270, nat_lit 2490402, nat_lit 2490418, nat_lit 1305670713558],
  [nat_lit 1305670713558, nat_lit 307, nat_lit 14942226, nat_lit 288553085567001, nat_lit 1305671762007, nat_lit 6528351076538, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305671761943, nat_lit 34865362, nat_lit 3779571351862, nat_lit 15, nat_lit 6528351731738, nat_lit 1305671761943, nat_lit 64749618, nat_lit 15, nat_lit 1305670189270, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 34865362, nat_lit 3779571351862, nat_lit 15, nat_lit 137445638449, nat_lit 1305671761943, nat_lit 64749618, nat_lit 15, nat_lit 1305670189270, nat_lit 2490402, nat_lit 2490418, nat_lit 1305670713558, nat_lit 307, nat_lit 14942226, nat_lit 1305671762010, nat_lit 1305671762007, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305671761943],
  [nat_lit 343612325905, nat_lit 22196391117241, nat_lit 34865362, nat_lit 3779571351862, nat_lit 15, nat_lit 6528351731738, nat_lit 1305671761943, nat_lit 64749618, nat_lit 15, nat_lit 1305670189270, nat_lit 2490402, nat_lit 2490418, nat_lit 1305670713558, nat_lit 307, nat_lit 14942226, nat_lit 1305671762010, nat_lit 1305671762007, nat_lit 12850542281014, nat_lit 4980754],
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 34865362, nat_lit 3779571351862, nat_lit 15, nat_lit 6528351731738, nat_lit 1305671761943, nat_lit 64749618, nat_lit 15, nat_lit 1305670189270, nat_lit 2490402, nat_lit 2490418, nat_lit 1305670713558, nat_lit 307, nat_lit 14942226, nat_lit 288553091989593, nat_lit 1305671762007, nat_lit 6528351076538],
  [nat_lit 15, nat_lit 1305670189270, nat_lit 2490402, nat_lit 2490418, nat_lit 1305670713558, nat_lit 307, nat_lit 14942226, nat_lit 1305671762010, nat_lit 1305671762007, nat_lit 6528351076538, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305671761943, nat_lit 34865362, nat_lit 3779571351862, nat_lit 15, nat_lit 6528351731738, nat_lit 1305671761943, nat_lit 64749618],
  [nat_lit 1305671762007, nat_lit 6528351076538, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305671761943, nat_lit 34865362, nat_lit 4981010, nat_lit 15, nat_lit 6528351731738, nat_lit 1305671761943, nat_lit 64749618, nat_lit 15, nat_lit 69312184529, nat_lit 2490402, nat_lit 2490418, nat_lit 1305670713558, nat_lit 307, nat_lit 14942226, nat_lit 1305671762010],
  [nat_lit 3779571351862, nat_lit 144, nat_lit 16973710885369, nat_lit 80, nat_lit 128, nat_lit 96, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 160, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 48, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 112],
  [nat_lit 64, nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 16, nat_lit 3779571351862, nat_lit 48, nat_lit 137445638449, nat_lit 160, nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402, nat_lit 2490418],
  [nat_lit 2490402, nat_lit 2490418, nat_lit 144, nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 32, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 96, nat_lit 3779571351862, nat_lit 128, nat_lit 16973710885369, nat_lit 64, nat_lit 112, nat_lit 80, nat_lit 16],
  [nat_lit 64, nat_lit 2490402, nat_lit 2490418, nat_lit 224, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 68724457745, nat_lit 176, nat_lit 3779571351862, nat_lit 208, nat_lit 16973710885369, nat_lit 16, nat_lit 192, nat_lit 160],
  [nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 160, nat_lit 3779571351862, nat_lit 192, nat_lit 16973710885369, nat_lit 128, nat_lit 176, nat_lit 144, nat_lit 48, nat_lit 2490402, nat_lit 2490418, nat_lit 208, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 32, nat_lit 7471314],
  [nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 48, nat_lit 423362578, nat_lit 16, nat_lit 16973710885369, nat_lit 80, nat_lit 32, nat_lit 64, nat_lit 128, nat_lit 2490402, nat_lit 2490418, nat_lit 288, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 112],
  [nat_lit 16, nat_lit 128, nat_lit 192, nat_lit 2490402, nat_lit 2490418, nat_lit 48, nat_lit 307, nat_lit 14942226, nat_lit 160, nat_lit 176, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 112, nat_lit 4981010, nat_lit 32, nat_lit 16973710885369, nat_lit 144],
  [nat_lit 96, nat_lit 48, nat_lit 80, nat_lit 144, nat_lit 2490402, nat_lit 2490418, nat_lit 16, nat_lit 307, nat_lit 14942226, nat_lit 112, nat_lit 128, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 64, nat_lit 3779571351862, nat_lit 32, nat_lit 16973710885369],
  [nat_lit 16973710885369, nat_lit 0, nat_lit 0, nat_lit 288553083208489, nat_lit 0, nat_lit 2490402, nat_lit 2490418, nat_lit 0, nat_lit 307, nat_lit 14942226, nat_lit 1135177047398437, nat_lit 22196391378969, nat_lit 7471314, nat_lit 4980754, nat_lit 343612325905, nat_lit 137450881329, nat_lit 0, nat_lit 9002258923797, nat_lit 0],
  [nat_lit 22196391117241, nat_lit 144, nat_lit 3779571351862, nat_lit 176, nat_lit 6528351731738, nat_lit 112, nat_lit 160, nat_lit 128, nat_lit 32, nat_lit 2490402, nat_lit 2490418, nat_lit 192, nat_lit 307, nat_lit 14942226, nat_lit 96, nat_lit 16, nat_lit 288553087402153, nat_lit 4980754, nat_lit 343612325905],
  [nat_lit 343612325905, nat_lit 68724457745, nat_lit 32, nat_lit 3779571351862, nat_lit 256, nat_lit 6528351731738, nat_lit 64, nat_lit 16, nat_lit 48, nat_lit 112, nat_lit 2490402, nat_lit 2490418, nat_lit 272, nat_lit 307, nat_lit 14942226, nat_lit 80, nat_lit 96, nat_lit 6528351076538, nat_lit 4980754],
  [nat_lit 96, nat_lit 2490402, nat_lit 2490418, nat_lit 256, nat_lit 307, nat_lit 14942226, nat_lit 64, nat_lit 80, nat_lit 288553088319513, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421178, nat_lit 16, nat_lit 3779571351862, nat_lit 240, nat_lit 6528351731738, nat_lit 48, nat_lit 224, nat_lit 32],
  [nat_lit 112, nat_lit 176, nat_lit 2490402, nat_lit 2490418, nat_lit 32, nat_lit 307, nat_lit 14942226, nat_lit 144, nat_lit 160, nat_lit 1305670189338, nat_lit 4980754, nat_lit 343612325905, nat_lit 1305670189334, nat_lit 96, nat_lit 423362578, nat_lit 16, nat_lit 6528351731738, nat_lit 128, nat_lit 80],
  [nat_lit 6528351076538, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421178, nat_lit 48, nat_lit 4981010, nat_lit 80, nat_lit 6528351731738, nat_lit 16, nat_lit 64, nat_lit 32, nat_lit 240, nat_lit 2490402, nat_lit 2490418, nat_lit 96, nat_lit 307, nat_lit 14942226, nat_lit 208, nat_lit 224],
  [nat_lit 176, nat_lit 6528351076538, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421178, nat_lit 112, nat_lit 3779571351862, nat_lit 32, nat_lit 6528351731738, nat_lit 144, nat_lit 16, nat_lit 128, nat_lit 192, nat_lit 2490402, nat_lit 2490418, nat_lit 48, nat_lit 307, nat_lit 14942226, nat_lit 160],
  [nat_lit 14942226, nat_lit 16, nat_lit 32, nat_lit 6528351076538, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421178, nat_lit 160, nat_lit 3779571351862, nat_lit 192, nat_lit 6528351731738, nat_lit 128, nat_lit 176, nat_lit 144, nat_lit 48, nat_lit 2490402, nat_lit 2490418, nat_lit 208, nat_lit 307],
  [nat_lit 96, nat_lit 137445638449, nat_lit 32, nat_lit 80, nat_lit 48, nat_lit 256, nat_lit 2490402, nat_lit 2490418, nat_lit 112, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 240, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 6528350421178, nat_lit 64, nat_lit 3779571351862],
  [nat_lit 96, nat_lit 112, nat_lit 27419071873097, nat_lit 4980754, nat_lit 343612325905, nat_lit 104595474, nat_lit 48, nat_lit 1305670189626, nat_lit 16, nat_lit 137526116561, nat_lit 80, nat_lit 32, nat_lit 64, nat_lit 128, nat_lit 2490402, nat_lit 2490418, nat_lit 288, nat_lit 307, nat_lit 14942226],
  [nat_lit 307, nat_lit 14942226, nat_lit 48, nat_lit 32, nat_lit 27419071873097, nat_lit 4980754, nat_lit 343612325905, nat_lit 104595474, nat_lit 96, nat_lit 1305670189626, nat_lit 128, nat_lit 137526116561, nat_lit 64, nat_lit 112, nat_lit 80, nat_lit 16, nat_lit 2490402, nat_lit 2490418, nat_lit 144],
  [nat_lit 1305670189626, nat_lit 48, nat_lit 137445638449, nat_lit 160, nat_lit 32, nat_lit 144, nat_lit 208, nat_lit 2490402, nat_lit 2490418, nat_lit 64, nat_lit 307, nat_lit 14942226, nat_lit 176, nat_lit 192, nat_lit 6684978, nat_lit 4980754, nat_lit 343612325905, nat_lit 104595474, nat_lit 16],
  [nat_lit 104595474, nat_lit 80, nat_lit 1305670189626, nat_lit 112, nat_lit 137526116561, nat_lit 48, nat_lit 96, nat_lit 64, nat_lit 272, nat_lit 2490402, nat_lit 2490418, nat_lit 128, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 16, nat_lit 27419071873097, nat_lit 4980754, nat_lit 343612325905],
  [nat_lit 343612325905, nat_lit 68724457745, nat_lit 176, nat_lit 1305670189626, nat_lit 208, nat_lit 137526116561, nat_lit 16, nat_lit 192, nat_lit 160, nat_lit 64, nat_lit 2490402, nat_lit 2490418, nat_lit 224, nat_lit 307, nat_lit 14942226, nat_lit 32, nat_lit 48, nat_lit 27419071873097, nat_lit 4980754],
  [nat_lit 48, nat_lit 2490402, nat_lit 2490418, nat_lit 208, nat_lit 307, nat_lit 14942226, nat_lit 16, nat_lit 32, nat_lit 27419071873097, nat_lit 4980754, nat_lit 343612325905, nat_lit 104595474, nat_lit 160, nat_lit 1305670189626, nat_lit 192, nat_lit 137526116561, nat_lit 128, nat_lit 176, nat_lit 144]]
theorem salez6L3C9_ok : levelOK 2042040 19 salez6ListedT salez6Q true salez6L3C9P salez6L3C9S salez6L3C9G = true := by
  decide +kernel
noncomputable def salez6L3C9O : List Nat := salez6SC6P
theorem salez6L3C9_open : opens 2042040 salez6L3C9P salez6L3C9G = salez6L3C9O := by
  decide +kernel

theorem salez6L3C9_cov3 : Covers 2042040 38798760 salez6Side
    salez6L3C9P
    salez6L3C9O :=
  (levelOK_covers_of (by decide) (by decide) (fun _ hs _ => hs) salez6L3C9_ok salez6L3C9_open)
theorem salez6L3C9_cov4 : Covers 38798760 38798760 (fun _ => True)
    salez6SC6P
    ([] : List Nat) :=
  (splitOK_covers (by decide) salez6SC6_ok)

