module

public import ErdosStraus.Salez5.Base

@[expose] public section

noncomputable def salez5L0C0P : List Nat := [
  1, 121, 169, 289, 361, 529]
noncomputable def salez5L0C0G : List (List Nat) := [
  [nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 90130, nat_lit 15, nat_lit 738201625, nat_lit 179, nat_lit 15, nat_lit 45074],
  [nat_lit 179, nat_lit 15, nat_lit 45074, nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 336175121, nat_lit 90130, nat_lit 15, nat_lit 402698353],
  [nat_lit 15, nat_lit 45074, nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 67379281, nat_lit 270418, nat_lit 90130, nat_lit 15, nat_lit 738201625, nat_lit 179],
  [nat_lit 15, nat_lit 402698353, nat_lit 179, nat_lit 15, nat_lit 45074, nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 67379281, nat_lit 270418, nat_lit 90130],
  [nat_lit 15, nat_lit 630802, nat_lit 15, nat_lit 90130, nat_lit 15, nat_lit 67244257, nat_lit 179, nat_lit 15, nat_lit 45074, nat_lit 15, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 630802, nat_lit 270418, nat_lit 90130, nat_lit 15, nat_lit 67244257, nat_lit 179, nat_lit 15, nat_lit 45074]]
theorem salez5L0C0_ok : levelOK 840 11 salez5ListedT salez5Q false salez5L0C0P [] salez5L0C0G = true := by
  decide +kernel
noncomputable def salez5L0C0O : List Nat := [
  nat_lit 1, nat_lit 841, nat_lit 1681, nat_lit 2521, nat_lit 3361, nat_lit 5041, nat_lit 7561, nat_lit 961, nat_lit 2641, nat_lit 3481, nat_lit 4321, nat_lit 5161,
  nat_lit 7681, nat_lit 169, nat_lit 1849, nat_lit 2689, nat_lit 3529, nat_lit 6889, nat_lit 289, nat_lit 2809, nat_lit 4489, nat_lit 5329, nat_lit 6169, nat_lit 361,
  nat_lit 2041, nat_lit 3721, nat_lit 6241, nat_lit 7921, nat_lit 8761, nat_lit 529, nat_lit 1369, nat_lit 2209, nat_lit 5569, nat_lit 8089]
theorem salez5L0C0_open : opens 840 salez5L0C0P salez5L0C0G = salez5L0C0O := by
  decide +kernel

noncomputable def salez5L1C0P : List Nat := [
  1, 841, 1681, 2521, 3361, 5041, 7561, 961, 2641, 3481, 4321, 5161,
  7681, 169, 1849, 2689, 3529, 6889, 289, 2809, 4489, 5329, 6169, 361,
  2041, 3721, 6241, 7921, 8761, 529, 1369, 2209, 5569, 8089]
noncomputable def salez5L1C0G : List (List Nat) := [
  [nat_lit 15, nat_lit 134270993, nat_lit 2617253977, nat_lit 2617253913, nat_lit 9596575897, nat_lit 15, nat_lit 15, nat_lit 53266, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 9596575785, nat_lit 15],
  [nat_lit 15, nat_lit 53266, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 67739857, nat_lit 15, nat_lit 15, nat_lit 134270993, nat_lit 2617253977, nat_lit 2617253913, nat_lit 738250775, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 134270993, nat_lit 2617253977, nat_lit 2617253913, nat_lit 4100114, nat_lit 15, nat_lit 15, nat_lit 53266, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 15],
  [nat_lit 905634166197, nat_lit 4100146, nat_lit 53266, nat_lit 15, nat_lit 211, nat_lit 3690992042, nat_lit 15, nat_lit 9596571945, nat_lit 9596571721, nat_lit 134270993, nat_lit 2617253977, nat_lit 2617253913, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 9596571801, nat_lit 134270993, nat_lit 2617253977, nat_lit 2617253913, nat_lit 738201818, nat_lit 1811985845, nat_lit 15, nat_lit 53266, nat_lit 9596579913, nat_lit 211, nat_lit 5857298],
  [nat_lit 15, nat_lit 266418, nat_lit 15, nat_lit 15, nat_lit 134270993, nat_lit 2928674, nat_lit 2617253913, nat_lit 738250778, nat_lit 15, nat_lit 15, nat_lit 53266, nat_lit 15, nat_lit 211],
  [nat_lit 2617253977, nat_lit 2928690, nat_lit 738250807, nat_lit 15, nat_lit 15, nat_lit 53266, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 134270993],
  [nat_lit 15, nat_lit 15, nat_lit 53266, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 1863698, nat_lit 15, nat_lit 15, nat_lit 134270993, nat_lit 2617253977, nat_lit 372786, nat_lit 738250807],
  [nat_lit 9596575897, nat_lit 15, nat_lit 15, nat_lit 53266, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 1863698, nat_lit 15, nat_lit 15, nat_lit 134270993, nat_lit 2617253977, nat_lit 372786],
  [nat_lit 15, nat_lit 1863698, nat_lit 15, nat_lit 15, nat_lit 134270993, nat_lit 2617253977, nat_lit 372786, nat_lit 738250775, nat_lit 15, nat_lit 15, nat_lit 53266, nat_lit 15, nat_lit 211],
  [nat_lit 372786, nat_lit 9596592153, nat_lit 15, nat_lit 15, nat_lit 53266, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 1863698, nat_lit 15, nat_lit 15, nat_lit 134270993, nat_lit 2617253977],
  [nat_lit 211, nat_lit 3690992042, nat_lit 1863698, nat_lit 9596571945, nat_lit 9596571721, nat_lit 134270993, nat_lit 2617253977, nat_lit 372786, nat_lit 15, nat_lit 15, nat_lit 9596579897, nat_lit 53266, nat_lit 585842],
  [nat_lit 134270993, nat_lit 2928674, nat_lit 372786, nat_lit 738250778, nat_lit 15, nat_lit 15, nat_lit 53266, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 1863698, nat_lit 15, nat_lit 15],
  [nat_lit 211, nat_lit 15, nat_lit 402919441, nat_lit 15, nat_lit 15, nat_lit 134270993, nat_lit 106578, nat_lit 67215441, nat_lit 266258, nat_lit 15, nat_lit 15, nat_lit 53266, nat_lit 15],
  [nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 402919441, nat_lit 15, nat_lit 15, nat_lit 134270993, nat_lit 106578, nat_lit 67215441, nat_lit 266258, nat_lit 15, nat_lit 15, nat_lit 53266],
  [nat_lit 134270993, nat_lit 106578, nat_lit 67215441, nat_lit 266258, nat_lit 15, nat_lit 15, nat_lit 53266, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 402919441, nat_lit 15, nat_lit 15],
  [nat_lit 53266, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 402919441, nat_lit 15, nat_lit 15, nat_lit 134270993, nat_lit 106578, nat_lit 67215441, nat_lit 266258, nat_lit 15, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 53266, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 402919441, nat_lit 15, nat_lit 15, nat_lit 134270993, nat_lit 106578, nat_lit 67215441, nat_lit 266258],
  [nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 402919441, nat_lit 15, nat_lit 15, nat_lit 134270993, nat_lit 106578, nat_lit 67215441, nat_lit 266258, nat_lit 15, nat_lit 15, nat_lit 53266],
  [nat_lit 15, nat_lit 134270993, nat_lit 106578, nat_lit 67215441, nat_lit 266258, nat_lit 15, nat_lit 15, nat_lit 53266, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 402919441, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 134270993, nat_lit 106578, nat_lit 67215441, nat_lit 266258, nat_lit 15, nat_lit 15, nat_lit 53266, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 402919441],
  [nat_lit 15, nat_lit 15, nat_lit 53266, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 402919441, nat_lit 15, nat_lit 15, nat_lit 134270993, nat_lit 106578, nat_lit 67215441, nat_lit 266258],
  [nat_lit 402919441, nat_lit 15, nat_lit 15, nat_lit 134270993, nat_lit 106578, nat_lit 67215441, nat_lit 266258, nat_lit 15, nat_lit 15, nat_lit 53266, nat_lit 15, nat_lit 211, nat_lit 15],
  [nat_lit 15, nat_lit 9596579958, nat_lit 15, nat_lit 15, nat_lit 134270993, nat_lit 372770, nat_lit 2617253913, nat_lit 9596592153, nat_lit 15, nat_lit 15, nat_lit 53266, nat_lit 15, nat_lit 211],
  [nat_lit 211, nat_lit 5857298, nat_lit 15, nat_lit 9596572326, nat_lit 9596571801, nat_lit 134270993, nat_lit 372770, nat_lit 2617253913, nat_lit 30534557721, nat_lit 15, nat_lit 134803569, nat_lit 53266, nat_lit 9596579913],
  [nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 266418, nat_lit 15, nat_lit 15, nat_lit 134270993, nat_lit 372770, nat_lit 2617253913, nat_lit 30534557721, nat_lit 15, nat_lit 15, nat_lit 53266],
  [nat_lit 15, nat_lit 134270993, nat_lit 372770, nat_lit 2928690, nat_lit 30534557721, nat_lit 15, nat_lit 15, nat_lit 53266, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 9596653594, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 134270993, nat_lit 372770, nat_lit 2617253913, nat_lit 9596575897, nat_lit 15, nat_lit 15, nat_lit 53266, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 9596575785],
  [nat_lit 15, nat_lit 15, nat_lit 53266, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 9596592233, nat_lit 15, nat_lit 15, nat_lit 134270993, nat_lit 372770, nat_lit 2617253913, nat_lit 5857394],
  [nat_lit 15, nat_lit 53266, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 402919441, nat_lit 15, nat_lit 15, nat_lit 134270993, nat_lit 106578, nat_lit 67215441, nat_lit 266258, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 134270993, nat_lit 106578, nat_lit 67215441, nat_lit 266258, nat_lit 15, nat_lit 15, nat_lit 53266, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 402919441],
  [nat_lit 15, nat_lit 15, nat_lit 53266, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 402919441, nat_lit 15, nat_lit 15, nat_lit 134270993, nat_lit 106578, nat_lit 67215441, nat_lit 266258],
  [nat_lit 67215441, nat_lit 266258, nat_lit 15, nat_lit 15, nat_lit 53266, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 402919441, nat_lit 15, nat_lit 15, nat_lit 134270993, nat_lit 106578],
  [nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 402919441, nat_lit 15, nat_lit 15, nat_lit 134270993, nat_lit 106578, nat_lit 67215441, nat_lit 266258, nat_lit 15, nat_lit 15, nat_lit 53266]]
theorem salez5L1C0_ok : levelOK 9240 13 salez5ListedT salez5Q false salez5L1C0P [] salez5L1C0G = true := by
  decide +kernel
noncomputable def salez5L1C0O : List Nat := [
  nat_lit 1, nat_lit 46201, nat_lit 55441, nat_lit 73921, nat_lit 92401, nat_lit 110881, nat_lit 841, nat_lit 19321, nat_lit 37801, nat_lit 56281, nat_lit 65521, nat_lit 111721,
  nat_lit 1681, nat_lit 10921, nat_lit 57121, nat_lit 66361, nat_lit 84841, nat_lit 103321, nat_lit 112561, nat_lit 30241, nat_lit 57961, nat_lit 113401, nat_lit 3361, nat_lit 12601,
  nat_lit 77281, nat_lit 5041, nat_lit 23521, nat_lit 32761, nat_lit 78961, nat_lit 88201, nat_lit 106681, nat_lit 35281, nat_lit 44521, nat_lit 63001, nat_lit 81481, nat_lit 90721,
  nat_lit 99961, nat_lit 109201, nat_lit 961, nat_lit 10201, nat_lit 28681, nat_lit 47161, nat_lit 65641, nat_lit 74881, nat_lit 11881, nat_lit 21121, nat_lit 39601, nat_lit 58081,
  nat_lit 76561, nat_lit 85801, nat_lit 3481, nat_lit 21961, nat_lit 31201, nat_lit 77401, nat_lit 86641, nat_lit 105121, nat_lit 22801, nat_lit 32041, nat_lit 50521, nat_lit 69001,
  nat_lit 87481, nat_lit 96721, nat_lit 79081, nat_lit 88321, nat_lit 44641, nat_lit 53881, nat_lit 72361, nat_lit 90841, nat_lit 109321, nat_lit 118561, nat_lit 9409, nat_lit 27889,
  nat_lit 37129, nat_lit 83329, nat_lit 92569, nat_lit 111049, nat_lit 1849, nat_lit 20329, nat_lit 38809, nat_lit 48049, nat_lit 94249, nat_lit 103489, nat_lit 39649, nat_lit 48889,
  nat_lit 67369, nat_lit 85849, nat_lit 104329, nat_lit 113569, nat_lit 12769, nat_lit 31249, nat_lit 49729, nat_lit 58969, nat_lit 105169, nat_lit 114409, nat_lit 6889, nat_lit 16129,
  nat_lit 34609, nat_lit 53089, nat_lit 71569, nat_lit 80809, nat_lit 289, nat_lit 18769, nat_lit 37249, nat_lit 46489, nat_lit 92689, nat_lit 101929, nat_lit 2809, nat_lit 49009,
  nat_lit 58249, nat_lit 76729, nat_lit 95209, nat_lit 113689, nat_lit 4489, nat_lit 13729, nat_lit 59929, nat_lit 69169, nat_lit 87649, nat_lit 106129, nat_lit 5329, nat_lit 14569,
  nat_lit 33049, nat_lit 51529, nat_lit 70009, nat_lit 79249, nat_lit 15409, nat_lit 24649, nat_lit 70849, nat_lit 80089, nat_lit 98569, nat_lit 117049, nat_lit 361, nat_lit 18841,
  nat_lit 28081, nat_lit 74281, nat_lit 83521, nat_lit 102001, nat_lit 20521, nat_lit 85201, nat_lit 3721, nat_lit 22201, nat_lit 40681, nat_lit 49921, nat_lit 96121, nat_lit 105361,
  nat_lit 6241, nat_lit 52441, nat_lit 61681, nat_lit 80161, nat_lit 98641, nat_lit 117121, nat_lit 7921, nat_lit 17161, nat_lit 63361, nat_lit 72601, nat_lit 91081, nat_lit 109561,
  nat_lit 8761, nat_lit 18001, nat_lit 36481, nat_lit 54961, nat_lit 73441, nat_lit 82681, nat_lit 529, nat_lit 19009, nat_lit 37489, nat_lit 55969, nat_lit 65209, nat_lit 111409,
  nat_lit 1369, nat_lit 10609, nat_lit 56809, nat_lit 66049, nat_lit 84529, nat_lit 103009, nat_lit 2209, nat_lit 11449, nat_lit 29929, nat_lit 48409, nat_lit 66889, nat_lit 76129,
  nat_lit 24049, nat_lit 33289, nat_lit 51769, nat_lit 70249, nat_lit 88729, nat_lit 97969, nat_lit 8089, nat_lit 26569, nat_lit 45049, nat_lit 54289, nat_lit 100489, nat_lit 109729]
theorem salez5L1C0_open : opens 9240 salez5L1C0P salez5L1C0G = salez5L1C0O := by
  decide +kernel

noncomputable def salez5L2C0S : List Nat := [
  nat_lit 1, nat_lit 27721, nat_lit 73921, nat_lit 110881, nat_lit 64681, nat_lit 36961, nat_lit 63001, nat_lit 99961, nat_lit 53761, nat_lit 26041, nat_lit 109201, nat_lit 16801,
  nat_lit 69721, nat_lit 32761, nat_lit 60481, nat_lit 106681, nat_lit 23521, nat_lit 97441, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0,
  nat_lit 0, nat_lit 10081, nat_lit 102481, nat_lit 65521, nat_lit 93241, nat_lit 19321, nat_lit 56281, nat_lit 104161, nat_lit 30241, nat_lit 67201, nat_lit 21001]
noncomputable def salez5L2C0P : List Nat := [
  1, 46201, 55441, 73921, 92401, 110881, 841, 19321, 37801, 56281, 65521, 111721,
  1681, 10921, 57121, 66361, 84841, 103321, 112561, 30241, 57961, 113401, 3361, 12601,
  77281, 5041, 23521, 32761, 78961, 88201, 106681, 35281, 44521, 63001, 81481]
noncomputable def salez5L2C0G : List (List Nat) := [
  [nat_lit 16, nat_lit 128, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 64, nat_lit 7985967193, nat_lit 144, nat_lit 112, nat_lit 275, nat_lit 80, nat_lit 96, nat_lit 402722833, nat_lit 48, nat_lit 0, nat_lit 0, nat_lit 7985967145],
  [nat_lit 335683601, nat_lit 139282, nat_lit 64, nat_lit 4526098, nat_lit 224, nat_lit 16, nat_lit 275, nat_lit 48, nat_lit 32, nat_lit 402722833, nat_lit 80, nat_lit 373010, nat_lit 1812312344, nat_lit 944050193, nat_lit 96, nat_lit 208, nat_lit 69650],
  [nat_lit 176, nat_lit 144, nat_lit 275, nat_lit 112, nat_lit 128, nat_lit 402722833, nat_lit 32, nat_lit 2715682, nat_lit 13354733989, nat_lit 7985967145, nat_lit 48, nat_lit 160, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 16, nat_lit 68641809],
  [nat_lit 67428625, nat_lit 1532946, nat_lit 64, nat_lit 176, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 32, nat_lit 7985967193, nat_lit 192, nat_lit 160, nat_lit 275, nat_lit 16, nat_lit 144, nat_lit 402722833, nat_lit 48, nat_lit 15502217637],
  [nat_lit 7985967193, nat_lit 240, nat_lit 32, nat_lit 275, nat_lit 64, nat_lit 48, nat_lit 402722833, nat_lit 96, nat_lit 0, nat_lit 150256887221, nat_lit 7985967145, nat_lit 112, nat_lit 16, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 80],
  [nat_lit 33755899317, nat_lit 0, nat_lit 7985967145, nat_lit 32, nat_lit 144, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 80, nat_lit 7985967193, nat_lit 160, nat_lit 128, nat_lit 275, nat_lit 96, nat_lit 112, nat_lit 402722833, nat_lit 16],
  [nat_lit 48, nat_lit 7985967193, nat_lit 128, nat_lit 96, nat_lit 275, nat_lit 64, nat_lit 80, nat_lit 402722833, nat_lit 32, nat_lit 2715682, nat_lit 13354733989, nat_lit 1171730, nat_lit 16, nat_lit 112, nat_lit 69650, nat_lit 335683601, nat_lit 139282],
  [nat_lit 48, nat_lit 15502217637, nat_lit 67428625, nat_lit 7985967145, nat_lit 16, nat_lit 128, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 64, nat_lit 7985967193, nat_lit 144, nat_lit 112, nat_lit 275, nat_lit 80, nat_lit 96, nat_lit 402722833],
  [nat_lit 139282, nat_lit 32, nat_lit 7985967193, nat_lit 192, nat_lit 160, nat_lit 275, nat_lit 16, nat_lit 144, nat_lit 402722833, nat_lit 48, nat_lit 15502217255, nat_lit 150256887221, nat_lit 7985967145, nat_lit 64, nat_lit 176, nat_lit 69650, nat_lit 335683601],
  [nat_lit 402722833, nat_lit 16, nat_lit 33755899317, nat_lit 0, nat_lit 7985967145, nat_lit 256, nat_lit 96, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 32, nat_lit 7985967193, nat_lit 112, nat_lit 80, nat_lit 275, nat_lit 48, nat_lit 64],
  [nat_lit 7985967145, nat_lit 224, nat_lit 64, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 192, nat_lit 7985967193, nat_lit 80, nat_lit 48, nat_lit 275, nat_lit 16, nat_lit 32, nat_lit 402722833, nat_lit 208, nat_lit 15502217255, nat_lit 0],
  [nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 16, nat_lit 4526098, nat_lit 176, nat_lit 144, nat_lit 275, nat_lit 112, nat_lit 128, nat_lit 402722833, nat_lit 32, nat_lit 373010, nat_lit 1812312344, nat_lit 944050193, nat_lit 48, nat_lit 160],
  [nat_lit 128, nat_lit 112, nat_lit 402722833, nat_lit 160, nat_lit 17112805402, nat_lit 0, nat_lit 7985967145, nat_lit 176, nat_lit 16, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 144, nat_lit 7985967193, nat_lit 32, nat_lit 96, nat_lit 275],
  [nat_lit 17112805402, nat_lit 0, nat_lit 7985967145, nat_lit 160, nat_lit 64, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 128, nat_lit 7985967193, nat_lit 16, nat_lit 80, nat_lit 275, nat_lit 112, nat_lit 96, nat_lit 402722833, nat_lit 144],
  [nat_lit 240, nat_lit 80, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 16, nat_lit 4526098, nat_lit 96, nat_lit 64, nat_lit 275, nat_lit 32, nat_lit 48, nat_lit 402722833, nat_lit 224, nat_lit 373010, nat_lit 1812312344, nat_lit 944050193],
  [nat_lit 139282, nat_lit 160, nat_lit 7985967193, nat_lit 48, nat_lit 16, nat_lit 275, nat_lit 144, nat_lit 128, nat_lit 402722833, nat_lit 176, nat_lit 2715682, nat_lit 13354733989, nat_lit 7985967145, nat_lit 192, nat_lit 32, nat_lit 69650, nat_lit 335683601],
  [nat_lit 402722833, nat_lit 208, nat_lit 15502217637, nat_lit 67428625, nat_lit 7985967145, nat_lit 224, nat_lit 64, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 192, nat_lit 68280593, nat_lit 80, nat_lit 48, nat_lit 275, nat_lit 16, nat_lit 32],
  [nat_lit 335683601, nat_lit 139282, nat_lit 32, nat_lit 7985967193, nat_lit 112, nat_lit 80, nat_lit 275, nat_lit 48, nat_lit 64, nat_lit 402722833, nat_lit 16, nat_lit 17112805402, nat_lit 150256887221, nat_lit 7985967145, nat_lit 256, nat_lit 96, nat_lit 69650],
  [nat_lit 0, nat_lit 19914802, nat_lit 275, nat_lit 1275121941, nat_lit 0, nat_lit 402722833, nat_lit 0, nat_lit 17112805402, nat_lit 15, nat_lit 7985967145, nat_lit 0, nat_lit 0, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 0, nat_lit 7985967193],
  [nat_lit 7986090007, nat_lit 3691474966, nat_lit 402722833, nat_lit 7985967286, nat_lit 15502217637, nat_lit 67428625, nat_lit 7985967145, nat_lit 0, nat_lit 62746792361, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 62746894489, nat_lit 7985967193, nat_lit 7986090010, nat_lit 7986090007, nat_lit 275],
  [nat_lit 62746894489, nat_lit 7985967193, nat_lit 7986090010, nat_lit 7986090007, nat_lit 275, nat_lit 1275121941, nat_lit 1254063390165, nat_lit 402722833, nat_lit 7985967286, nat_lit 161531176149, nat_lit 31608320277, nat_lit 7985967145, nat_lit 0, nat_lit 62746792361, nat_lit 69650, nat_lit 335683601, nat_lit 139282],
  [nat_lit 402722833, nat_lit 7985967286, nat_lit 161531176149, nat_lit 31608320277, nat_lit 7985967145, nat_lit 0, nat_lit 62746792361, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 53083164949, nat_lit 7985967193, nat_lit 7986090010, nat_lit 7986090007, nat_lit 275, nat_lit 7986090007, nat_lit 3691474966],
  [nat_lit 335683601, nat_lit 139282, nat_lit 0, nat_lit 7985967193, nat_lit 0, nat_lit 0, nat_lit 275, nat_lit 1275121941, nat_lit 3690993530, nat_lit 402722833, nat_lit 15, nat_lit 1811984661, nat_lit 22481609941, nat_lit 7985967145, nat_lit 0, nat_lit 62746792089, nat_lit 69650],
  [nat_lit 0, nat_lit 0, nat_lit 275, nat_lit 62746894361, nat_lit 3690993530, nat_lit 402722833, nat_lit 0, nat_lit 1811984661, nat_lit 22481609941, nat_lit 7985967145, nat_lit 0, nat_lit 62746792089, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 0, nat_lit 7985967193],
  [nat_lit 62746792089, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 15, nat_lit 7985967193, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 62746894361, nat_lit 3690993530, nat_lit 402722833, nat_lit 15, nat_lit 2715682, nat_lit 13354733989, nat_lit 7985967145, nat_lit 15],
  [nat_lit 128, nat_lit 15502217258, nat_lit 765986, nat_lit 7985967145, nat_lit 144, nat_lit 48, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 112, nat_lit 7985967193, nat_lit 32, nat_lit 64, nat_lit 275, nat_lit 96, nat_lit 80, nat_lit 402722833],
  [nat_lit 139282, nat_lit 16, nat_lit 7985967193, nat_lit 176, nat_lit 144, nat_lit 275, nat_lit 112, nat_lit 128, nat_lit 402722833, nat_lit 32, nat_lit 59744274, nat_lit 765986, nat_lit 7985967145, nat_lit 48, nat_lit 160, nat_lit 69650, nat_lit 335683601],
  [nat_lit 128, nat_lit 275, nat_lit 96, nat_lit 112, nat_lit 402722833, nat_lit 16, nat_lit 15502217258, nat_lit 765986, nat_lit 7985967145, nat_lit 32, nat_lit 144, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 80, nat_lit 7985967193, nat_lit 160],
  [nat_lit 48, nat_lit 402722833, nat_lit 96, nat_lit 373010, nat_lit 765986, nat_lit 944050193, nat_lit 112, nat_lit 16, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 80, nat_lit 4526098, nat_lit 240, nat_lit 32, nat_lit 275, nat_lit 64],
  [nat_lit 765986, nat_lit 7985967145, nat_lit 80, nat_lit 192, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 48, nat_lit 7985967193, nat_lit 208, nat_lit 176, nat_lit 275, nat_lit 32, nat_lit 16, nat_lit 402722833, nat_lit 64, nat_lit 2715682],
  [nat_lit 7985967193, nat_lit 224, nat_lit 16, nat_lit 275, nat_lit 48, nat_lit 32, nat_lit 402722833, nat_lit 80, nat_lit 15502217637, nat_lit 765986, nat_lit 7985967145, nat_lit 96, nat_lit 208, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 64],
  [nat_lit 4526098, nat_lit 16, nat_lit 80, nat_lit 275, nat_lit 112, nat_lit 96, nat_lit 402722833, nat_lit 144, nat_lit 766002, nat_lit 1812312344, nat_lit 944050193, nat_lit 160, nat_lit 64, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 128],
  [nat_lit 80, nat_lit 64, nat_lit 402722833, nat_lit 112, nat_lit 766002, nat_lit 13354733989, nat_lit 7985967145, nat_lit 128, nat_lit 32, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 96, nat_lit 7985967193, nat_lit 16, nat_lit 48, nat_lit 275],
  [nat_lit 48, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 112, nat_lit 7985967193, nat_lit 32, nat_lit 64, nat_lit 275, nat_lit 96, nat_lit 80, nat_lit 402722833, nat_lit 128, nat_lit 766002, nat_lit 67428625, nat_lit 7985967145, nat_lit 144],
  [nat_lit 275, nat_lit 144, nat_lit 128, nat_lit 402722833, nat_lit 176, nat_lit 766002, nat_lit 150256887221, nat_lit 7985967145, nat_lit 192, nat_lit 32, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 160, nat_lit 7985967193, nat_lit 48, nat_lit 16]]
theorem salez5L2C0_ok : levelOK 120120 17 salez5ListedT salez5Q true salez5L2C0P salez5L2C0S salez5L2C0G = true := by
  decide +kernel
noncomputable def salez5L2C0O : List Nat := [
  nat_lit 1073521, nat_lit 1204561, nat_lit 557761, nat_lit 798001, nat_lit 918121, nat_lit 1518721, nat_lit 1999201]
theorem salez5L2C0_open : opens 120120 salez5L2C0P salez5L2C0G = salez5L2C0O := by
  decide +kernel

noncomputable def salez5L2C1S : List Nat := [
  nat_lit 0, nat_lit 113401, nat_lit 76441, nat_lit 35521, nat_lit 81721, nat_lit 118681, nat_lit 72481, nat_lit 44761, nat_lit 7801, nat_lit 79201, nat_lit 5281, nat_lit 42241,
  nat_lit 116161, nat_lit 88441, nat_lit 51481, nat_lit 105241, nat_lit 77521, nat_lit 40561, nat_lit 68281, nat_lit 114481, nat_lit 31321, nat_lit 111961, nat_lit 38041, nat_lit 75001,
  nat_lit 28801, nat_lit 1081, nat_lit 84241, nat_lit 0, nat_lit 0, nat_lit 24601, nat_lit 70801, nat_lit 107761, nat_lit 61561, nat_lit 33841, nat_lit 117001]
noncomputable def salez5L2C1P : List Nat := [
  90721, 99961, 109201, 961, 10201, 28681, 47161, 65641, 74881, 11881, 21121, 39601,
  58081, 76561, 85801, 3481, 21961, 31201, 77401, 86641, 105121, 22801, 32041, 50521,
  69001, 87481, 96721, 79081, 88321, 44641, 53881, 72361, 90841, 109321, 118561]
noncomputable def salez5L2C1G : List (List Nat) := [
  [nat_lit 15, nat_lit 766002, nat_lit 15, nat_lit 7985967145, nat_lit 15, nat_lit 15, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 15, nat_lit 7985967193, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 1275121941, nat_lit 15, nat_lit 402722833],
  [nat_lit 96, nat_lit 208, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 64, nat_lit 7985967193, nat_lit 224, nat_lit 16, nat_lit 275, nat_lit 48, nat_lit 32, nat_lit 402722833, nat_lit 80, nat_lit 766002, nat_lit 0, nat_lit 7985967145],
  [nat_lit 139282, nat_lit 48, nat_lit 7985967193, nat_lit 208, nat_lit 176, nat_lit 275, nat_lit 32, nat_lit 16, nat_lit 402722833, nat_lit 64, nat_lit 766002, nat_lit 3422605494, nat_lit 7985967145, nat_lit 80, nat_lit 192, nat_lit 69650, nat_lit 335683601],
  [nat_lit 192, nat_lit 766002, nat_lit 7985967129, nat_lit 944050193, nat_lit 208, nat_lit 48, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 176, nat_lit 67178721, nat_lit 64, nat_lit 32, nat_lit 275, nat_lit 160, nat_lit 16, nat_lit 402722833],
  [nat_lit 160, nat_lit 64, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 128, nat_lit 67178721, nat_lit 16, nat_lit 80, nat_lit 275, nat_lit 112, nat_lit 96, nat_lit 402722833, nat_lit 144, nat_lit 766002, nat_lit 7985967129, nat_lit 3422556342],
  [nat_lit 96, nat_lit 275, nat_lit 128, nat_lit 112, nat_lit 402722833, nat_lit 160, nat_lit 766002, nat_lit 67428625, nat_lit 3422556342, nat_lit 176, nat_lit 16, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 144, nat_lit 67178721, nat_lit 32],
  [nat_lit 3422556342, nat_lit 224, nat_lit 64, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 192, nat_lit 67178721, nat_lit 80, nat_lit 48, nat_lit 275, nat_lit 16, nat_lit 32, nat_lit 402722833, nat_lit 208, nat_lit 766002, nat_lit 7985967129],
  [nat_lit 32, nat_lit 64, nat_lit 275, nat_lit 96, nat_lit 80, nat_lit 402722833, nat_lit 128, nat_lit 766002, nat_lit 7985967129, nat_lit 3422556342, nat_lit 144, nat_lit 48, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 112, nat_lit 67178721],
  [nat_lit 64, nat_lit 402722833, nat_lit 112, nat_lit 766002, nat_lit 7985967129, nat_lit 3422556342, nat_lit 128, nat_lit 32, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 96, nat_lit 67178721, nat_lit 16, nat_lit 48, nat_lit 275, nat_lit 80],
  [nat_lit 80, nat_lit 64, nat_lit 402722833, nat_lit 112, nat_lit 2437170, nat_lit 5361682, nat_lit 944050193, nat_lit 128, nat_lit 32, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 96, nat_lit 67178721, nat_lit 16, nat_lit 48, nat_lit 275],
  [nat_lit 2715682, nat_lit 5361682, nat_lit 29460862053, nat_lit 96, nat_lit 208, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 64, nat_lit 67178721, nat_lit 224, nat_lit 16, nat_lit 275, nat_lit 48, nat_lit 32, nat_lit 402722833, nat_lit 80],
  [nat_lit 80, nat_lit 67178721, nat_lit 240, nat_lit 32, nat_lit 275, nat_lit 64, nat_lit 48, nat_lit 402722833, nat_lit 96, nat_lit 2437170, nat_lit 5361682, nat_lit 1532946, nat_lit 112, nat_lit 16, nat_lit 69650, nat_lit 335683601, nat_lit 139282],
  [nat_lit 128, nat_lit 2437170, nat_lit 5361682, nat_lit 29460862053, nat_lit 144, nat_lit 48, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 112, nat_lit 67178721, nat_lit 32, nat_lit 64, nat_lit 275, nat_lit 96, nat_lit 80, nat_lit 402722833],
  [nat_lit 139282, nat_lit 32, nat_lit 67178721, nat_lit 192, nat_lit 160, nat_lit 275, nat_lit 16, nat_lit 144, nat_lit 402722833, nat_lit 48, nat_lit 2437170, nat_lit 5361682, nat_lit 29460862053, nat_lit 64, nat_lit 176, nat_lit 69650, nat_lit 335683601],
  [nat_lit 144, nat_lit 275, nat_lit 112, nat_lit 128, nat_lit 402722833, nat_lit 32, nat_lit 2437170, nat_lit 5361682, nat_lit 29460862053, nat_lit 48, nat_lit 160, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 16, nat_lit 67178721, nat_lit 176],
  [nat_lit 32, nat_lit 402722833, nat_lit 80, nat_lit 2437170, nat_lit 7985967129, nat_lit 29460862053, nat_lit 96, nat_lit 208, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 64, nat_lit 67178721, nat_lit 224, nat_lit 16, nat_lit 275, nat_lit 48],
  [nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 64, nat_lit 67178721, nat_lit 144, nat_lit 112, nat_lit 275, nat_lit 80, nat_lit 96, nat_lit 402722833, nat_lit 48, nat_lit 2437170, nat_lit 7985967129, nat_lit 29460862053, nat_lit 16, nat_lit 128],
  [nat_lit 67178721, nat_lit 128, nat_lit 96, nat_lit 275, nat_lit 64, nat_lit 80, nat_lit 402722833, nat_lit 32, nat_lit 2437170, nat_lit 7985967129, nat_lit 29460862053, nat_lit 16, nat_lit 112, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 48],
  [nat_lit 275, nat_lit 32, nat_lit 16, nat_lit 402722833, nat_lit 64, nat_lit 2437170, nat_lit 7985967129, nat_lit 944050193, nat_lit 80, nat_lit 192, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 48, nat_lit 67178721, nat_lit 208, nat_lit 176],
  [nat_lit 16, nat_lit 2715682, nat_lit 7985967129, nat_lit 1171730, nat_lit 32, nat_lit 144, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 80, nat_lit 67178721, nat_lit 160, nat_lit 128, nat_lit 275, nat_lit 96, nat_lit 112, nat_lit 402722833],
  [nat_lit 139282, nat_lit 32, nat_lit 67178721, nat_lit 192, nat_lit 160, nat_lit 275, nat_lit 16, nat_lit 144, nat_lit 402722833, nat_lit 48, nat_lit 2437170, nat_lit 67428625, nat_lit 29460862053, nat_lit 64, nat_lit 176, nat_lit 69650, nat_lit 335683601],
  [nat_lit 128, nat_lit 96, nat_lit 275, nat_lit 64, nat_lit 80, nat_lit 402722833, nat_lit 32, nat_lit 2437170, nat_lit 7985967129, nat_lit 944050193, nat_lit 16, nat_lit 112, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 48, nat_lit 67178721],
  [nat_lit 48, nat_lit 402722833, nat_lit 224, nat_lit 2715682, nat_lit 7985967129, nat_lit 29460862053, nat_lit 240, nat_lit 80, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 16, nat_lit 67178721, nat_lit 96, nat_lit 64, nat_lit 275, nat_lit 32],
  [nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 32, nat_lit 67178721, nat_lit 112, nat_lit 80, nat_lit 275, nat_lit 48, nat_lit 64, nat_lit 402722833, nat_lit 16, nat_lit 2437170, nat_lit 67428625, nat_lit 29460862053, nat_lit 256, nat_lit 96],
  [nat_lit 96, nat_lit 112, nat_lit 402722833, nat_lit 16, nat_lit 2437170, nat_lit 7985967129, nat_lit 29460862053, nat_lit 32, nat_lit 144, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 80, nat_lit 67178721, nat_lit 160, nat_lit 128, nat_lit 275],
  [nat_lit 64, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 192, nat_lit 67178721, nat_lit 80, nat_lit 48, nat_lit 275, nat_lit 16, nat_lit 32, nat_lit 402722833, nat_lit 208, nat_lit 2437170, nat_lit 7985967129, nat_lit 29460862053, nat_lit 224],
  [nat_lit 160, nat_lit 67178721, nat_lit 48, nat_lit 16, nat_lit 275, nat_lit 144, nat_lit 128, nat_lit 402722833, nat_lit 176, nat_lit 2437170, nat_lit 7985967129, nat_lit 29460862053, nat_lit 192, nat_lit 32, nat_lit 69650, nat_lit 335683601, nat_lit 139282],
  [nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 53083164949, nat_lit 67178721, nat_lit 7986090023, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 7986090023, nat_lit 402722833, nat_lit 7985959974, nat_lit 2437170, nat_lit 7985967129, nat_lit 29460862053, nat_lit 7986090006, nat_lit 62746792361],
  [nat_lit 67178721, nat_lit 68868769, nat_lit 0, nat_lit 275, nat_lit 0, nat_lit 7986090023, nat_lit 402722833, nat_lit 7985959974, nat_lit 2437170, nat_lit 7985967129, nat_lit 944050193, nat_lit 7986090006, nat_lit 62746792361, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 62746894489],
  [nat_lit 64, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 128, nat_lit 67178721, nat_lit 16, nat_lit 80, nat_lit 275, nat_lit 112, nat_lit 96, nat_lit 402722833, nat_lit 144, nat_lit 2437170, nat_lit 765986, nat_lit 944050193, nat_lit 160],
  [nat_lit 80, nat_lit 67178721, nat_lit 240, nat_lit 32, nat_lit 275, nat_lit 64, nat_lit 48, nat_lit 402722833, nat_lit 96, nat_lit 2715682, nat_lit 765986, nat_lit 29460862053, nat_lit 112, nat_lit 16, nat_lit 69650, nat_lit 335683601, nat_lit 139282],
  [nat_lit 112, nat_lit 2437170, nat_lit 765986, nat_lit 29460862053, nat_lit 128, nat_lit 32, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 96, nat_lit 67178721, nat_lit 16, nat_lit 48, nat_lit 275, nat_lit 80, nat_lit 64, nat_lit 402722833],
  [nat_lit 139282, nat_lit 144, nat_lit 67178721, nat_lit 32, nat_lit 96, nat_lit 275, nat_lit 128, nat_lit 112, nat_lit 402722833, nat_lit 160, nat_lit 2437170, nat_lit 765986, nat_lit 29460862053, nat_lit 176, nat_lit 16, nat_lit 69650, nat_lit 335683601],
  [nat_lit 402722833, nat_lit 80, nat_lit 2437170, nat_lit 765986, nat_lit 29460862053, nat_lit 96, nat_lit 208, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 64, nat_lit 67178721, nat_lit 224, nat_lit 16, nat_lit 275, nat_lit 48, nat_lit 32],
  [nat_lit 29460862053, nat_lit 64, nat_lit 176, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 32, nat_lit 67178721, nat_lit 192, nat_lit 160, nat_lit 275, nat_lit 16, nat_lit 144, nat_lit 402722833, nat_lit 48, nat_lit 2437170, nat_lit 765986]]
theorem salez5L2C1_ok : levelOK 120120 17 salez5ListedT salez5Q true salez5L2C1P salez5L2C1S salez5L2C1G = true := by
  decide +kernel
noncomputable def salez5L2C1O : List Nat := [
  nat_lit 90721, nat_lit 330961, nat_lit 571201, nat_lit 691321, nat_lit 1171801, nat_lit 1412041, nat_lit 1532161, nat_lit 1892521, nat_lit 799801, nat_lit 1040041]
theorem salez5L2C1_open : opens 120120 salez5L2C1P salez5L2C1G = salez5L2C1O := by
  decide +kernel

noncomputable def salez5L2C2S : List Nat := [
  nat_lit 117097, nat_lit 89377, nat_lit 52417, nat_lit 80137, nat_lit 6217, nat_lit 43177, nat_lit 86857, nat_lit 40657, nat_lit 12937, nat_lit 96097, nat_lit 3697, nat_lit 49897,
  nat_lit 112897, nat_lit 38977, nat_lit 75937, nat_lit 29737, nat_lit 2017, nat_lit 85177, nat_lit 119617, nat_lit 73417, nat_lit 45697, nat_lit 8737, nat_lit 36457, nat_lit 82657,
  nat_lit 69217, nat_lit 115417, nat_lit 32257, nat_lit 106177, nat_lit 78457, nat_lit 41497, nat_lit 83737, nat_lit 37537, nat_lit 9817, nat_lit 92977, nat_lit 577]
noncomputable def salez5L2C2P : List Nat := [
  9409, 27889, 37129, 83329, 92569, 111049, 1849, 20329, 38809, 48049, 94249, 103489,
  39649, 48889, 67369, 85849, 104329, 113569, 12769, 31249, 49729, 58969, 105169, 114409,
  6889, 16129, 34609, 53089, 71569, 80809, 289, 18769, 37249, 46489, 92689]
noncomputable def salez5L2C2G : List (List Nat) := [
  [nat_lit 64, nat_lit 69714, nat_lit 144, nat_lit 112, nat_lit 275, nat_lit 80, nat_lit 96, nat_lit 402722833, nat_lit 48, nat_lit 766002, nat_lit 62746812473, nat_lit 134287441, nat_lit 16, nat_lit 128, nat_lit 69650, nat_lit 335683601, nat_lit 139282],
  [nat_lit 192, nat_lit 766002, nat_lit 62746812473, nat_lit 134287441, nat_lit 208, nat_lit 48, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 176, nat_lit 69714, nat_lit 64, nat_lit 32, nat_lit 275, nat_lit 160, nat_lit 16, nat_lit 402722833],
  [nat_lit 192, nat_lit 32, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 160, nat_lit 69714, nat_lit 48, nat_lit 16, nat_lit 275, nat_lit 144, nat_lit 128, nat_lit 402722833, nat_lit 176, nat_lit 766002, nat_lit 62746812473, nat_lit 134287441],
  [nat_lit 335683601, nat_lit 139282, nat_lit 48, nat_lit 69714, nat_lit 128, nat_lit 96, nat_lit 275, nat_lit 64, nat_lit 80, nat_lit 402722833, nat_lit 32, nat_lit 766002, nat_lit 62746812473, nat_lit 134287441, nat_lit 16, nat_lit 112, nat_lit 69650],
  [nat_lit 96, nat_lit 64, nat_lit 275, nat_lit 32, nat_lit 48, nat_lit 402722833, nat_lit 224, nat_lit 766002, nat_lit 68014241, nat_lit 134287441, nat_lit 240, nat_lit 80, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 16, nat_lit 69714],
  [nat_lit 67428625, nat_lit 134287441, nat_lit 256, nat_lit 96, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 32, nat_lit 69714, nat_lit 112, nat_lit 80, nat_lit 275, nat_lit 48, nat_lit 64, nat_lit 402722833, nat_lit 16, nat_lit 766002],
  [nat_lit 112, nat_lit 402722833, nat_lit 160, nat_lit 905378, nat_lit 67428625, nat_lit 134287441, nat_lit 176, nat_lit 16, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 144, nat_lit 69714, nat_lit 32, nat_lit 96, nat_lit 275, nat_lit 128],
  [nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 192, nat_lit 69714, nat_lit 80, nat_lit 48, nat_lit 275, nat_lit 16, nat_lit 32, nat_lit 402722833, nat_lit 208, nat_lit 0, nat_lit 150256887221, nat_lit 134287441, nat_lit 224, nat_lit 64],
  [nat_lit 96, nat_lit 80, nat_lit 402722833, nat_lit 128, nat_lit 33755899317, nat_lit 0, nat_lit 134287441, nat_lit 144, nat_lit 48, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 112, nat_lit 69714, nat_lit 32, nat_lit 64, nat_lit 275],
  [nat_lit 0, nat_lit 0, nat_lit 134287441, nat_lit 112, nat_lit 16, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 80, nat_lit 69714, nat_lit 240, nat_lit 32, nat_lit 275, nat_lit 64, nat_lit 48, nat_lit 402722833, nat_lit 96],
  [nat_lit 208, nat_lit 48, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 176, nat_lit 69714, nat_lit 64, nat_lit 32, nat_lit 275, nat_lit 160, nat_lit 16, nat_lit 402722833, nat_lit 192, nat_lit 373010, nat_lit 1812312344, nat_lit 134287441],
  [nat_lit 139282, nat_lit 128, nat_lit 69714, nat_lit 16, nat_lit 80, nat_lit 275, nat_lit 112, nat_lit 96, nat_lit 402722833, nat_lit 144, nat_lit 2715682, nat_lit 68014241, nat_lit 134287441, nat_lit 160, nat_lit 64, nat_lit 69650, nat_lit 335683601],
  [nat_lit 1812312344, nat_lit 134287441, nat_lit 144, nat_lit 48, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 112, nat_lit 69714, nat_lit 32, nat_lit 64, nat_lit 275, nat_lit 96, nat_lit 80, nat_lit 402722833, nat_lit 128, nat_lit 373010],
  [nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 80, nat_lit 69714, nat_lit 240, nat_lit 32, nat_lit 275, nat_lit 64, nat_lit 48, nat_lit 402722833, nat_lit 96, nat_lit 2715682, nat_lit 68014241, nat_lit 134287441, nat_lit 112, nat_lit 16],
  [nat_lit 80, nat_lit 64, nat_lit 402722833, nat_lit 112, nat_lit 905378, nat_lit 67428625, nat_lit 134287441, nat_lit 128, nat_lit 32, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 96, nat_lit 69714, nat_lit 16, nat_lit 48, nat_lit 275],
  [nat_lit 16, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 144, nat_lit 69714, nat_lit 32, nat_lit 96, nat_lit 275, nat_lit 128, nat_lit 112, nat_lit 402722833, nat_lit 160, nat_lit 15502217255, nat_lit 150256887221, nat_lit 134287441, nat_lit 176],
  [nat_lit 275, nat_lit 48, nat_lit 32, nat_lit 402722833, nat_lit 80, nat_lit 33755899317, nat_lit 0, nat_lit 134287441, nat_lit 96, nat_lit 208, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 64, nat_lit 69714, nat_lit 224, nat_lit 16],
  [nat_lit 48, nat_lit 15502217255, nat_lit 0, nat_lit 134287441, nat_lit 64, nat_lit 176, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 32, nat_lit 69714, nat_lit 192, nat_lit 160, nat_lit 275, nat_lit 16, nat_lit 144, nat_lit 402722833],
  [nat_lit 144, nat_lit 275, nat_lit 112, nat_lit 128, nat_lit 402722833, nat_lit 32, nat_lit 905378, nat_lit 67428625, nat_lit 134287441, nat_lit 48, nat_lit 160, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 16, nat_lit 69714, nat_lit 176],
  [nat_lit 134287441, nat_lit 96, nat_lit 208, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 64, nat_lit 69714, nat_lit 224, nat_lit 16, nat_lit 275, nat_lit 48, nat_lit 32, nat_lit 402722833, nat_lit 80, nat_lit 0, nat_lit 150256887221],
  [nat_lit 144, nat_lit 112, nat_lit 275, nat_lit 80, nat_lit 96, nat_lit 402722833, nat_lit 48, nat_lit 33755899317, nat_lit 0, nat_lit 134287441, nat_lit 16, nat_lit 128, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 64, nat_lit 69714],
  [nat_lit 80, nat_lit 402722833, nat_lit 32, nat_lit 0, nat_lit 0, nat_lit 134287441, nat_lit 16, nat_lit 112, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 48, nat_lit 69714, nat_lit 128, nat_lit 96, nat_lit 275, nat_lit 64],
  [nat_lit 373010, nat_lit 1812312344, nat_lit 134287441, nat_lit 80, nat_lit 192, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 48, nat_lit 69714, nat_lit 208, nat_lit 176, nat_lit 275, nat_lit 32, nat_lit 16, nat_lit 402722833, nat_lit 64],
  [nat_lit 144, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 80, nat_lit 69714, nat_lit 160, nat_lit 128, nat_lit 275, nat_lit 96, nat_lit 112, nat_lit 402722833, nat_lit 16, nat_lit 2715682, nat_lit 68014241, nat_lit 134287441, nat_lit 32],
  [nat_lit 80, nat_lit 48, nat_lit 275, nat_lit 16, nat_lit 32, nat_lit 402722833, nat_lit 208, nat_lit 373010, nat_lit 765986, nat_lit 134287441, nat_lit 224, nat_lit 64, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 192, nat_lit 69714],
  [nat_lit 112, nat_lit 402722833, nat_lit 160, nat_lit 2715682, nat_lit 765986, nat_lit 134287441, nat_lit 176, nat_lit 16, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 144, nat_lit 69714, nat_lit 32, nat_lit 96, nat_lit 275, nat_lit 128],
  [nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 176, nat_lit 69714, nat_lit 64, nat_lit 32, nat_lit 275, nat_lit 160, nat_lit 16, nat_lit 402722833, nat_lit 192, nat_lit 905378, nat_lit 765986, nat_lit 134287441, nat_lit 208, nat_lit 48],
  [nat_lit 32, nat_lit 48, nat_lit 402722833, nat_lit 224, nat_lit 62746812633, nat_lit 765986, nat_lit 134287441, nat_lit 240, nat_lit 80, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 16, nat_lit 69714, nat_lit 96, nat_lit 64, nat_lit 275],
  [nat_lit 64, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 128, nat_lit 69714, nat_lit 16, nat_lit 80, nat_lit 275, nat_lit 112, nat_lit 96, nat_lit 402722833, nat_lit 144, nat_lit 59744274, nat_lit 765986, nat_lit 134287441, nat_lit 160],
  [nat_lit 112, nat_lit 69714, nat_lit 32, nat_lit 64, nat_lit 275, nat_lit 96, nat_lit 80, nat_lit 402722833, nat_lit 128, nat_lit 62746812633, nat_lit 765986, nat_lit 134287441, nat_lit 144, nat_lit 48, nat_lit 69650, nat_lit 335683601, nat_lit 139282],
  [nat_lit 275, nat_lit 32, nat_lit 48, nat_lit 402722833, nat_lit 224, nat_lit 905378, nat_lit 765986, nat_lit 134287441, nat_lit 240, nat_lit 80, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 16, nat_lit 69714, nat_lit 96, nat_lit 64],
  [nat_lit 16, nat_lit 128, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 64, nat_lit 69714, nat_lit 144, nat_lit 112, nat_lit 275, nat_lit 80, nat_lit 96, nat_lit 402722833, nat_lit 48, nat_lit 7985975353, nat_lit 765986, nat_lit 134287441],
  [nat_lit 32, nat_lit 275, nat_lit 160, nat_lit 16, nat_lit 402722833, nat_lit 192, nat_lit 59744274, nat_lit 765986, nat_lit 134287441, nat_lit 208, nat_lit 48, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 176, nat_lit 69714, nat_lit 64],
  [nat_lit 402722833, nat_lit 160, nat_lit 7985975353, nat_lit 765986, nat_lit 134287441, nat_lit 176, nat_lit 16, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 144, nat_lit 69714, nat_lit 32, nat_lit 96, nat_lit 275, nat_lit 128, nat_lit 112],
  [nat_lit 765986, nat_lit 134287441, nat_lit 16, nat_lit 112, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 48, nat_lit 69714, nat_lit 128, nat_lit 96, nat_lit 275, nat_lit 64, nat_lit 80, nat_lit 402722833, nat_lit 32, nat_lit 7985975353]]
theorem salez5L2C2_ok : levelOK 120120 17 salez5ListedT salez5Q true salez5L2C2P salez5L2C2S salez5L2C2G = true := by
  decide +kernel
def salez5L2C2O : List Nat := []
theorem salez5L2C2_open : opens 120120 salez5L2C2P salez5L2C2G = salez5L2C2O := by
  decide +kernel

noncomputable def salez5L2C3S : List Nat := [
  nat_lit 46777, nat_lit 103897, nat_lit 11497, nat_lit 57697, nat_lit 94657, nat_lit 48457, nat_lit 20737, nat_lit 64417, nat_lit 27457, nat_lit 55177, nat_lit 101377, nat_lit 18217,
  nat_lit 92137, nat_lit 44257, nat_lit 90457, nat_lit 7297, nat_lit 81217, nat_lit 53497, nat_lit 16537, nat_lit 97177, nat_lit 60217, nat_lit 87937, nat_lit 14017, nat_lit 50977,
  nat_lit 4777, nat_lit 63121, nat_lit 35401, nat_lit 118561, nat_lit 26161, nat_lit 72361, nat_lit 109321, nat_lit 0, nat_lit 0, nat_lit 21961, nat_lit 95881]
noncomputable def salez5L2C3P : List Nat := [
  101929, 2809, 49009, 58249, 76729, 95209, 113689, 4489, 13729, 59929, 69169, 87649,
  106129, 5329, 14569, 33049, 51529, 70009, 79249, 15409, 24649, 70849, 80089, 98569,
  117049, 361, 18841, 28081, 74281, 83521, 102001, 20521, 85201, 3721, 22201]
noncomputable def salez5L2C3G : List (List Nat) := [
  [nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 192, nat_lit 69714, nat_lit 80, nat_lit 48, nat_lit 275, nat_lit 16, nat_lit 32, nat_lit 402722833, nat_lit 208, nat_lit 2715682, nat_lit 765986, nat_lit 134287441, nat_lit 224, nat_lit 64],
  [nat_lit 80, nat_lit 48, nat_lit 275, nat_lit 16, nat_lit 32, nat_lit 402722833, nat_lit 208, nat_lit 766002, nat_lit 1044594, nat_lit 134287441, nat_lit 224, nat_lit 64, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 192, nat_lit 69714],
  [nat_lit 112, nat_lit 128, nat_lit 402722833, nat_lit 32, nat_lit 766002, nat_lit 1044594, nat_lit 134287441, nat_lit 48, nat_lit 160, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 16, nat_lit 69714, nat_lit 176, nat_lit 144, nat_lit 275],
  [nat_lit 766002, nat_lit 1044594, nat_lit 134287441, nat_lit 16, nat_lit 112, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 48, nat_lit 69714, nat_lit 128, nat_lit 96, nat_lit 275, nat_lit 64, nat_lit 80, nat_lit 402722833, nat_lit 32],
  [nat_lit 64, nat_lit 69714, nat_lit 144, nat_lit 112, nat_lit 275, nat_lit 80, nat_lit 96, nat_lit 402722833, nat_lit 48, nat_lit 766002, nat_lit 67428625, nat_lit 134287441, nat_lit 16, nat_lit 128, nat_lit 69650, nat_lit 335683601, nat_lit 139282],
  [nat_lit 48, nat_lit 766002, nat_lit 1044594, nat_lit 134287441, nat_lit 64, nat_lit 176, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 32, nat_lit 69714, nat_lit 192, nat_lit 160, nat_lit 275, nat_lit 16, nat_lit 144, nat_lit 402722833],
  [nat_lit 139282, nat_lit 32, nat_lit 69714, nat_lit 112, nat_lit 80, nat_lit 275, nat_lit 48, nat_lit 64, nat_lit 402722833, nat_lit 16, nat_lit 766002, nat_lit 1044594, nat_lit 134287441, nat_lit 256, nat_lit 96, nat_lit 69650, nat_lit 335683601],
  [nat_lit 176, nat_lit 16, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 144, nat_lit 69714, nat_lit 32, nat_lit 96, nat_lit 275, nat_lit 128, nat_lit 112, nat_lit 402722833, nat_lit 160, nat_lit 7985975353, nat_lit 5361682, nat_lit 134287441],
  [nat_lit 139282, nat_lit 128, nat_lit 69714, nat_lit 16, nat_lit 80, nat_lit 275, nat_lit 112, nat_lit 96, nat_lit 402722833, nat_lit 144, nat_lit 7985975353, nat_lit 5361682, nat_lit 134287441, nat_lit 160, nat_lit 64, nat_lit 69650, nat_lit 335683601],
  [nat_lit 96, nat_lit 64, nat_lit 275, nat_lit 32, nat_lit 48, nat_lit 402722833, nat_lit 224, nat_lit 7985975353, nat_lit 5361682, nat_lit 134287441, nat_lit 240, nat_lit 80, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 16, nat_lit 69714],
  [nat_lit 128, nat_lit 402722833, nat_lit 176, nat_lit 2715682, nat_lit 5361682, nat_lit 134287441, nat_lit 192, nat_lit 32, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 160, nat_lit 69714, nat_lit 48, nat_lit 16, nat_lit 275, nat_lit 144],
  [nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 192, nat_lit 69714, nat_lit 80, nat_lit 48, nat_lit 275, nat_lit 16, nat_lit 32, nat_lit 402722833, nat_lit 208, nat_lit 905378, nat_lit 5361682, nat_lit 134287441, nat_lit 224, nat_lit 64],
  [nat_lit 48, nat_lit 64, nat_lit 402722833, nat_lit 16, nat_lit 7985975353, nat_lit 5361682, nat_lit 134287441, nat_lit 256, nat_lit 96, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 32, nat_lit 69714, nat_lit 112, nat_lit 80, nat_lit 275],
  [nat_lit 160, nat_lit 69714, nat_lit 48, nat_lit 16, nat_lit 275, nat_lit 144, nat_lit 128, nat_lit 402722833, nat_lit 176, nat_lit 7985975353, nat_lit 1044594, nat_lit 134287441, nat_lit 192, nat_lit 32, nat_lit 69650, nat_lit 335683601, nat_lit 139282],
  [nat_lit 275, nat_lit 96, nat_lit 80, nat_lit 402722833, nat_lit 128, nat_lit 2715682, nat_lit 1044594, nat_lit 134287441, nat_lit 144, nat_lit 48, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 112, nat_lit 69714, nat_lit 32, nat_lit 64],
  [nat_lit 176, nat_lit 16, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 144, nat_lit 69714, nat_lit 32, nat_lit 96, nat_lit 275, nat_lit 128, nat_lit 112, nat_lit 402722833, nat_lit 160, nat_lit 905378, nat_lit 67428625, nat_lit 134287441],
  [nat_lit 32, nat_lit 275, nat_lit 160, nat_lit 16, nat_lit 402722833, nat_lit 192, nat_lit 7985975353, nat_lit 1044594, nat_lit 134287441, nat_lit 208, nat_lit 48, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 176, nat_lit 69714, nat_lit 64],
  [nat_lit 134287441, nat_lit 128, nat_lit 32, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 96, nat_lit 69714, nat_lit 16, nat_lit 48, nat_lit 275, nat_lit 80, nat_lit 64, nat_lit 402722833, nat_lit 112, nat_lit 7985975353, nat_lit 1044594],
  [nat_lit 335683601, nat_lit 139282, nat_lit 80, nat_lit 69714, nat_lit 240, nat_lit 32, nat_lit 275, nat_lit 64, nat_lit 48, nat_lit 402722833, nat_lit 96, nat_lit 7985975353, nat_lit 1044594, nat_lit 134287441, nat_lit 112, nat_lit 16, nat_lit 69650],
  [nat_lit 7985975353, nat_lit 1044594, nat_lit 134287441, nat_lit 48, nat_lit 160, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 16, nat_lit 69714, nat_lit 176, nat_lit 144, nat_lit 275, nat_lit 112, nat_lit 128, nat_lit 402722833, nat_lit 32],
  [nat_lit 144, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 80, nat_lit 69714, nat_lit 160, nat_lit 128, nat_lit 275, nat_lit 96, nat_lit 112, nat_lit 402722833, nat_lit 16, nat_lit 7985975353, nat_lit 1044594, nat_lit 134287441, nat_lit 32],
  [nat_lit 139282, nat_lit 80, nat_lit 69714, nat_lit 240, nat_lit 32, nat_lit 275, nat_lit 64, nat_lit 48, nat_lit 402722833, nat_lit 96, nat_lit 7985975353, nat_lit 1044594, nat_lit 134287441, nat_lit 112, nat_lit 16, nat_lit 69650, nat_lit 335683601],
  [nat_lit 176, nat_lit 275, nat_lit 32, nat_lit 16, nat_lit 402722833, nat_lit 64, nat_lit 2715682, nat_lit 1044594, nat_lit 134287441, nat_lit 80, nat_lit 192, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 48, nat_lit 69714, nat_lit 208],
  [nat_lit 134287441, nat_lit 96, nat_lit 208, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 64, nat_lit 69714, nat_lit 224, nat_lit 16, nat_lit 275, nat_lit 48, nat_lit 32, nat_lit 402722833, nat_lit 80, nat_lit 905378, nat_lit 67428625],
  [nat_lit 32, nat_lit 64, nat_lit 275, nat_lit 96, nat_lit 80, nat_lit 402722833, nat_lit 128, nat_lit 7985975353, nat_lit 1044594, nat_lit 134287441, nat_lit 144, nat_lit 48, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 112, nat_lit 69714],
  [nat_lit 32, nat_lit 64, nat_lit 275, nat_lit 96, nat_lit 80, nat_lit 402722833, nat_lit 128, nat_lit 7985967273, nat_lit 2437154, nat_lit 69858, nat_lit 144, nat_lit 48, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 112, nat_lit 738267162],
  [nat_lit 2437154, nat_lit 69858, nat_lit 64, nat_lit 176, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 32, nat_lit 738267162, nat_lit 192, nat_lit 160, nat_lit 275, nat_lit 16, nat_lit 144, nat_lit 402722833, nat_lit 48, nat_lit 7985967273],
  [nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 80, nat_lit 738267162, nat_lit 160, nat_lit 128, nat_lit 275, nat_lit 96, nat_lit 112, nat_lit 402722833, nat_lit 16, nat_lit 7985967273, nat_lit 2437154, nat_lit 69858, nat_lit 32, nat_lit 144],
  [nat_lit 96, nat_lit 4526098, nat_lit 16, nat_lit 48, nat_lit 275, nat_lit 80, nat_lit 64, nat_lit 402722833, nat_lit 112, nat_lit 7985967273, nat_lit 2437154, nat_lit 69858, nat_lit 128, nat_lit 32, nat_lit 69650, nat_lit 335683601, nat_lit 139282],
  [nat_lit 275, nat_lit 32, nat_lit 16, nat_lit 402722833, nat_lit 64, nat_lit 2715682, nat_lit 2437154, nat_lit 69858, nat_lit 80, nat_lit 192, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 48, nat_lit 738267162, nat_lit 208, nat_lit 176],
  [nat_lit 96, nat_lit 208, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 64, nat_lit 68280593, nat_lit 224, nat_lit 16, nat_lit 275, nat_lit 48, nat_lit 32, nat_lit 402722833, nat_lit 80, nat_lit 7985967273, nat_lit 2437154, nat_lit 69858],
  [nat_lit 0, nat_lit 275, nat_lit 1275121941, nat_lit 0, nat_lit 402722833, nat_lit 15, nat_lit 7985967273, nat_lit 2437154, nat_lit 69858, nat_lit 0, nat_lit 62746792089, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 0, nat_lit 50935698533, nat_lit 0],
  [nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 0, nat_lit 4526098, nat_lit 0, nat_lit 0, nat_lit 275, nat_lit 62746894361, nat_lit 1759906, nat_lit 402722833, nat_lit 0, nat_lit 7985967273, nat_lit 2437154, nat_lit 69858, nat_lit 0, nat_lit 62746792089],
  [nat_lit 48, nat_lit 64, nat_lit 402722833, nat_lit 16, nat_lit 7985967273, nat_lit 765986, nat_lit 69858, nat_lit 256, nat_lit 96, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 32, nat_lit 738267159, nat_lit 112, nat_lit 80, nat_lit 275],
  [nat_lit 128, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 64, nat_lit 738267159, nat_lit 144, nat_lit 112, nat_lit 275, nat_lit 80, nat_lit 96, nat_lit 402722833, nat_lit 48, nat_lit 7985967273, nat_lit 765986, nat_lit 69858, nat_lit 16]]
theorem salez5L2C3_ok : levelOK 120120 17 salez5ListedT salez5Q true salez5L2C3P salez5L2C3S salez5L2C3G = true := by
  decide +kernel
noncomputable def salez5L2C3O : List Nat := [
  nat_lit 621121]
theorem salez5L2C3_open : opens 120120 salez5L2C3P salez5L2C3G = salez5L2C3O := by
  decide +kernel

noncomputable def salez5L2C4S : List Nat := [
  nat_lit 68161, nat_lit 31201, nat_lit 58921, nat_lit 105121, nat_lit 42121, nat_lit 69841, nat_lit 116041, nat_lit 32881, nat_lit 106801, nat_lit 79081, nat_lit 2641, nat_lit 85801,
  nat_lit 113521, nat_lit 39601, nat_lit 76561, nat_lit 30361, nat_lit 102601, nat_lit 28681, nat_lit 65641, nat_lit 19441, nat_lit 111841, nat_lit 74881, nat_lit 15577, nat_lit 52537,
  nat_lit 6337, nat_lit 98737, nat_lit 61777, nat_lit 89497, nat_lit 87817, nat_lit 50857, nat_lit 78577, nat_lit 4657, nat_lit 41617, nat_lit 115537, nat_lit 2137]
noncomputable def salez5L2C4P : List Nat := [
  40681, 49921, 96121, 105361, 6241, 52441, 61681, 80161, 98641, 117121, 7921, 17161,
  63361, 72601, 91081, 109561, 8761, 18001, 36481, 54961, 73441, 82681, 529, 19009,
  37489, 55969, 65209, 111409, 1369, 10609, 56809, 66049, 84529, 103009, 2209]
noncomputable def salez5L2C4G : List (List Nat) := [
  [nat_lit 275, nat_lit 160, nat_lit 16, nat_lit 402722833, nat_lit 192, nat_lit 59744274, nat_lit 765986, nat_lit 69858, nat_lit 208, nat_lit 48, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 176, nat_lit 738267159, nat_lit 64, nat_lit 32],
  [nat_lit 176, nat_lit 7985967273, nat_lit 765986, nat_lit 69858, nat_lit 192, nat_lit 32, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 160, nat_lit 738267159, nat_lit 48, nat_lit 16, nat_lit 275, nat_lit 144, nat_lit 128, nat_lit 402722833],
  [nat_lit 69858, nat_lit 16, nat_lit 112, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 48, nat_lit 4526098, nat_lit 128, nat_lit 96, nat_lit 275, nat_lit 64, nat_lit 80, nat_lit 402722833, nat_lit 32, nat_lit 7985967273, nat_lit 765986],
  [nat_lit 335683601, nat_lit 139282, nat_lit 192, nat_lit 738267159, nat_lit 80, nat_lit 48, nat_lit 275, nat_lit 16, nat_lit 32, nat_lit 402722833, nat_lit 208, nat_lit 2715682, nat_lit 765986, nat_lit 69858, nat_lit 224, nat_lit 64, nat_lit 69650],
  [nat_lit 64, nat_lit 275, nat_lit 32, nat_lit 48, nat_lit 402722833, nat_lit 224, nat_lit 766002, nat_lit 2437154, nat_lit 69858, nat_lit 240, nat_lit 80, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 16, nat_lit 738267194, nat_lit 96],
  [nat_lit 128, nat_lit 402722833, nat_lit 32, nat_lit 766002, nat_lit 2437154, nat_lit 69858, nat_lit 48, nat_lit 160, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 16, nat_lit 4526098, nat_lit 176, nat_lit 144, nat_lit 275, nat_lit 112],
  [nat_lit 2437154, nat_lit 69858, nat_lit 16, nat_lit 112, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 48, nat_lit 738267194, nat_lit 128, nat_lit 96, nat_lit 275, nat_lit 64, nat_lit 80, nat_lit 402722833, nat_lit 32, nat_lit 766002],
  [nat_lit 738267194, nat_lit 160, nat_lit 128, nat_lit 275, nat_lit 96, nat_lit 112, nat_lit 402722833, nat_lit 16, nat_lit 766002, nat_lit 2437154, nat_lit 69858, nat_lit 32, nat_lit 144, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 80],
  [nat_lit 766002, nat_lit 2437154, nat_lit 69858, nat_lit 64, nat_lit 176, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 32, nat_lit 738267194, nat_lit 192, nat_lit 160, nat_lit 275, nat_lit 16, nat_lit 144, nat_lit 402722833, nat_lit 48],
  [nat_lit 32, nat_lit 738267194, nat_lit 112, nat_lit 80, nat_lit 275, nat_lit 48, nat_lit 64, nat_lit 402722833, nat_lit 16, nat_lit 766002, nat_lit 2437154, nat_lit 69858, nat_lit 256, nat_lit 96, nat_lit 69650, nat_lit 335683601, nat_lit 139282],
  [nat_lit 32, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 160, nat_lit 50935698533, nat_lit 48, nat_lit 16, nat_lit 275, nat_lit 144, nat_lit 128, nat_lit 402722833, nat_lit 176, nat_lit 676450321, nat_lit 2437154, nat_lit 69858, nat_lit 192],
  [nat_lit 128, nat_lit 50935698533, nat_lit 16, nat_lit 80, nat_lit 275, nat_lit 112, nat_lit 96, nat_lit 402722833, nat_lit 144, nat_lit 676450321, nat_lit 2437154, nat_lit 69858, nat_lit 160, nat_lit 64, nat_lit 69650, nat_lit 335683601, nat_lit 139282],
  [nat_lit 64, nat_lit 275, nat_lit 32, nat_lit 48, nat_lit 402722833, nat_lit 224, nat_lit 676450321, nat_lit 2437154, nat_lit 69858, nat_lit 240, nat_lit 80, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 16, nat_lit 4526098, nat_lit 96],
  [nat_lit 402722833, nat_lit 192, nat_lit 2715682, nat_lit 2437154, nat_lit 69858, nat_lit 208, nat_lit 48, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 176, nat_lit 68641809, nat_lit 64, nat_lit 32, nat_lit 275, nat_lit 160, nat_lit 16],
  [nat_lit 335683601, nat_lit 139282, nat_lit 192, nat_lit 50935698533, nat_lit 80, nat_lit 48, nat_lit 275, nat_lit 16, nat_lit 32, nat_lit 402722833, nat_lit 208, nat_lit 676450321, nat_lit 2437154, nat_lit 69858, nat_lit 224, nat_lit 64, nat_lit 69650],
  [nat_lit 80, nat_lit 402722833, nat_lit 32, nat_lit 676450321, nat_lit 2437154, nat_lit 69858, nat_lit 16, nat_lit 112, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 48, nat_lit 50935698533, nat_lit 128, nat_lit 96, nat_lit 275, nat_lit 64],
  [nat_lit 4526098, nat_lit 48, nat_lit 16, nat_lit 275, nat_lit 144, nat_lit 128, nat_lit 402722833, nat_lit 176, nat_lit 7985967273, nat_lit 2437154, nat_lit 69858, nat_lit 192, nat_lit 32, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 160],
  [nat_lit 112, nat_lit 96, nat_lit 402722833, nat_lit 144, nat_lit 2715682, nat_lit 2437154, nat_lit 69858, nat_lit 160, nat_lit 64, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 128, nat_lit 738267158, nat_lit 16, nat_lit 80, nat_lit 275],
  [nat_lit 16, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 144, nat_lit 738267158, nat_lit 32, nat_lit 96, nat_lit 275, nat_lit 128, nat_lit 112, nat_lit 402722833, nat_lit 160, nat_lit 7985967273, nat_lit 2437154, nat_lit 69858, nat_lit 176],
  [nat_lit 275, nat_lit 16, nat_lit 32, nat_lit 402722833, nat_lit 208, nat_lit 7985967273, nat_lit 2437154, nat_lit 69858, nat_lit 224, nat_lit 64, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 192, nat_lit 738267158, nat_lit 80, nat_lit 48],
  [nat_lit 128, nat_lit 32, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 96, nat_lit 738267158, nat_lit 16, nat_lit 48, nat_lit 275, nat_lit 80, nat_lit 64, nat_lit 402722833, nat_lit 112, nat_lit 7985967273, nat_lit 2437154, nat_lit 69858],
  [nat_lit 139282, nat_lit 80, nat_lit 738267158, nat_lit 240, nat_lit 32, nat_lit 275, nat_lit 64, nat_lit 48, nat_lit 402722833, nat_lit 96, nat_lit 7985967273, nat_lit 2437154, nat_lit 69858, nat_lit 112, nat_lit 16, nat_lit 69650, nat_lit 335683601],
  [nat_lit 144, nat_lit 275, nat_lit 112, nat_lit 128, nat_lit 402722833, nat_lit 32, nat_lit 2715682, nat_lit 68014241, nat_lit 134287441, nat_lit 48, nat_lit 160, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 16, nat_lit 69714, nat_lit 176],
  [nat_lit 134287441, nat_lit 64, nat_lit 176, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 32, nat_lit 69714, nat_lit 192, nat_lit 160, nat_lit 275, nat_lit 16, nat_lit 144, nat_lit 402722833, nat_lit 48, nat_lit 905378, nat_lit 67428625],
  [nat_lit 240, nat_lit 32, nat_lit 275, nat_lit 64, nat_lit 48, nat_lit 402722833, nat_lit 96, nat_lit 135262321, nat_lit 7985975337, nat_lit 134287441, nat_lit 112, nat_lit 16, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 80, nat_lit 69714],
  [nat_lit 7985975337, nat_lit 134287441, nat_lit 16, nat_lit 128, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 64, nat_lit 69714, nat_lit 144, nat_lit 112, nat_lit 275, nat_lit 80, nat_lit 96, nat_lit 402722833, nat_lit 48, nat_lit 135262321],
  [nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 48, nat_lit 69714, nat_lit 128, nat_lit 96, nat_lit 275, nat_lit 64, nat_lit 80, nat_lit 402722833, nat_lit 32, nat_lit 135262321, nat_lit 7985975337, nat_lit 134287441, nat_lit 16, nat_lit 112],
  [nat_lit 48, nat_lit 69714, nat_lit 208, nat_lit 176, nat_lit 275, nat_lit 32, nat_lit 16, nat_lit 402722833, nat_lit 64, nat_lit 135262321, nat_lit 7985975337, nat_lit 134287441, nat_lit 80, nat_lit 192, nat_lit 69650, nat_lit 335683601, nat_lit 139282],
  [nat_lit 224, nat_lit 135262321, nat_lit 7985975337, nat_lit 134287441, nat_lit 240, nat_lit 80, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 16, nat_lit 69714, nat_lit 96, nat_lit 64, nat_lit 275, nat_lit 32, nat_lit 48, nat_lit 402722833],
  [nat_lit 224, nat_lit 64, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 192, nat_lit 69714, nat_lit 80, nat_lit 48, nat_lit 275, nat_lit 16, nat_lit 32, nat_lit 402722833, nat_lit 208, nat_lit 135262321, nat_lit 7985975337, nat_lit 134287441],
  [nat_lit 335683601, nat_lit 139282, nat_lit 80, nat_lit 69714, nat_lit 160, nat_lit 128, nat_lit 275, nat_lit 96, nat_lit 112, nat_lit 402722833, nat_lit 16, nat_lit 135262321, nat_lit 7985975337, nat_lit 134287441, nat_lit 32, nat_lit 144, nat_lit 69650],
  [nat_lit 128, nat_lit 96, nat_lit 275, nat_lit 64, nat_lit 80, nat_lit 402722833, nat_lit 32, nat_lit 2715682, nat_lit 68014241, nat_lit 134287441, nat_lit 16, nat_lit 112, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 48, nat_lit 69714],
  [nat_lit 67428625, nat_lit 134287441, nat_lit 16, nat_lit 128, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 64, nat_lit 69714, nat_lit 144, nat_lit 112, nat_lit 275, nat_lit 80, nat_lit 96, nat_lit 402722833, nat_lit 48, nat_lit 905378],
  [nat_lit 69714, nat_lit 176, nat_lit 144, nat_lit 275, nat_lit 112, nat_lit 128, nat_lit 402722833, nat_lit 32, nat_lit 135262321, nat_lit 7985975337, nat_lit 134287441, nat_lit 48, nat_lit 160, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 16],
  [nat_lit 80, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 16, nat_lit 69714, nat_lit 96, nat_lit 64, nat_lit 275, nat_lit 32, nat_lit 48, nat_lit 402722833, nat_lit 224, nat_lit 135262321, nat_lit 7985975337, nat_lit 134287441, nat_lit 240]]
theorem salez5L2C4_ok : levelOK 120120 17 salez5ListedT salez5Q true salez5L2C4P salez5L2C4S salez5L2C4G = true := by
  decide +kernel
def salez5L2C4O : List Nat := []
theorem salez5L2C4_open : opens 120120 salez5L2C4P salez5L2C4G = salez5L2C4O := by
  decide +kernel

noncomputable def salez5L2C5S : List Nat := [
  nat_lit 48337, nat_lit 85297, nat_lit 39097, nat_lit 11377, nat_lit 94537, nat_lit 34897, nat_lit 81097, nat_lit 118057, nat_lit 71857, nat_lit 44137, nat_lit 7177, nat_lit 8857,
  nat_lit 82777, nat_lit 55057, nat_lit 18097, nat_lit 45817, nat_lit 92017]
noncomputable def salez5L2C5P : List Nat := [
  11449, 29929, 48409, 66889, 76129, 24049, 33289, 51769, 70249, 88729, 97969, 8089,
  26569, 45049, 54289, 100489, 109729]
noncomputable def salez5L2C5G : List (List Nat) := [
  [nat_lit 160, nat_lit 69714, nat_lit 48, nat_lit 16, nat_lit 275, nat_lit 144, nat_lit 128, nat_lit 402722833, nat_lit 176, nat_lit 2715682, nat_lit 68014241, nat_lit 134287441, nat_lit 192, nat_lit 32, nat_lit 69650, nat_lit 335683601, nat_lit 139282],
  [nat_lit 192, nat_lit 905378, nat_lit 67428625, nat_lit 134287441, nat_lit 208, nat_lit 48, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 176, nat_lit 69714, nat_lit 64, nat_lit 32, nat_lit 275, nat_lit 160, nat_lit 16, nat_lit 402722833],
  [nat_lit 139282, nat_lit 32, nat_lit 69714, nat_lit 112, nat_lit 80, nat_lit 275, nat_lit 48, nat_lit 64, nat_lit 402722833, nat_lit 16, nat_lit 135262321, nat_lit 7985975337, nat_lit 134287441, nat_lit 256, nat_lit 96, nat_lit 69650, nat_lit 335683601],
  [nat_lit 402722833, nat_lit 160, nat_lit 135262321, nat_lit 7985975337, nat_lit 134287441, nat_lit 176, nat_lit 16, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 144, nat_lit 69714, nat_lit 32, nat_lit 96, nat_lit 275, nat_lit 128, nat_lit 112],
  [nat_lit 134287441, nat_lit 144, nat_lit 48, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 112, nat_lit 69714, nat_lit 32, nat_lit 64, nat_lit 275, nat_lit 96, nat_lit 80, nat_lit 402722833, nat_lit 128, nat_lit 135262321, nat_lit 7985975337],
  [nat_lit 402722833, nat_lit 96, nat_lit 135262321, nat_lit 765986, nat_lit 134287441, nat_lit 112, nat_lit 16, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 80, nat_lit 69714, nat_lit 240, nat_lit 32, nat_lit 275, nat_lit 64, nat_lit 48],
  [nat_lit 134287441, nat_lit 64, nat_lit 176, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 32, nat_lit 69714, nat_lit 192, nat_lit 160, nat_lit 275, nat_lit 16, nat_lit 144, nat_lit 402722833, nat_lit 48, nat_lit 2715682, nat_lit 765986],
  [nat_lit 208, nat_lit 176, nat_lit 275, nat_lit 32, nat_lit 16, nat_lit 402722833, nat_lit 64, nat_lit 905378, nat_lit 765986, nat_lit 134287441, nat_lit 80, nat_lit 192, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 48, nat_lit 69714],
  [nat_lit 765986, nat_lit 134287441, nat_lit 128, nat_lit 32, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 96, nat_lit 69714, nat_lit 16, nat_lit 48, nat_lit 275, nat_lit 80, nat_lit 64, nat_lit 402722833, nat_lit 112, nat_lit 135262321],
  [nat_lit 69714, nat_lit 176, nat_lit 144, nat_lit 275, nat_lit 112, nat_lit 128, nat_lit 402722833, nat_lit 32, nat_lit 135262321, nat_lit 765986, nat_lit 134287441, nat_lit 48, nat_lit 160, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 16],
  [nat_lit 96, nat_lit 112, nat_lit 402722833, nat_lit 16, nat_lit 135262321, nat_lit 765986, nat_lit 134287441, nat_lit 32, nat_lit 144, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 80, nat_lit 69714, nat_lit 160, nat_lit 128, nat_lit 275],
  [nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 112, nat_lit 69714, nat_lit 32, nat_lit 64, nat_lit 275, nat_lit 96, nat_lit 80, nat_lit 402722833, nat_lit 128, nat_lit 766002, nat_lit 67428625, nat_lit 134287441, nat_lit 144, nat_lit 48],
  [nat_lit 128, nat_lit 112, nat_lit 402722833, nat_lit 160, nat_lit 766002, nat_lit 7985975337, nat_lit 134287441, nat_lit 176, nat_lit 16, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 144, nat_lit 69714, nat_lit 32, nat_lit 96, nat_lit 275],
  [nat_lit 208, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 64, nat_lit 69714, nat_lit 224, nat_lit 16, nat_lit 275, nat_lit 48, nat_lit 32, nat_lit 402722833, nat_lit 80, nat_lit 766002, nat_lit 7985975337, nat_lit 134287441, nat_lit 96],
  [nat_lit 48, nat_lit 69714, nat_lit 208, nat_lit 176, nat_lit 275, nat_lit 32, nat_lit 16, nat_lit 402722833, nat_lit 64, nat_lit 766002, nat_lit 7985975337, nat_lit 134287441, nat_lit 80, nat_lit 192, nat_lit 69650, nat_lit 335683601, nat_lit 139282],
  [nat_lit 80, nat_lit 275, nat_lit 112, nat_lit 96, nat_lit 402722833, nat_lit 144, nat_lit 766002, nat_lit 7985975337, nat_lit 134287441, nat_lit 160, nat_lit 64, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 128, nat_lit 69714, nat_lit 16],
  [nat_lit 402722833, nat_lit 96, nat_lit 766002, nat_lit 68014241, nat_lit 134287441, nat_lit 112, nat_lit 16, nat_lit 69650, nat_lit 335683601, nat_lit 139282, nat_lit 80, nat_lit 69714, nat_lit 240, nat_lit 32, nat_lit 275, nat_lit 64, nat_lit 48]]
theorem salez5L2C5_ok : levelOK 120120 17 salez5ListedT salez5Q true salez5L2C5P salez5L2C5S salez5L2C5G = true := by
  decide +kernel
def salez5L2C5O : List Nat := []
theorem salez5L2C5_open : opens 120120 salez5L2C5P salez5L2C5G = salez5L2C5O := by
  decide +kernel

