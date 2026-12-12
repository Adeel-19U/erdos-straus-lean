module

public import ErdosStraus.Salez6.Base

@[expose] public section

noncomputable def salez6L0C0P : List Nat := [
  1, 121, 169, 289, 361, 529]
noncomputable def salez6L0C0G : List (List Nat) := [
  [nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 2883602, nat_lit 15, nat_lit 755914375193, nat_lit 179, nat_lit 15, nat_lit 1441810],
  [nat_lit 179, nat_lit 15, nat_lit 1441810, nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 343617568785, nat_lit 2883602, nat_lit 15, nat_lit 412318302321],
  [nat_lit 15, nat_lit 1441810, nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 68728127569, nat_lit 8650834, nat_lit 2883602, nat_lit 15, nat_lit 755914375193, nat_lit 179],
  [nat_lit 15, nat_lit 412318302321, nat_lit 179, nat_lit 15, nat_lit 1441810, nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 68728127569, nat_lit 8650834, nat_lit 2883602],
  [nat_lit 15, nat_lit 20185106, nat_lit 15, nat_lit 2883602, nat_lit 15, nat_lit 68723802337, nat_lit 179, nat_lit 15, nat_lit 1441810, nat_lit 15, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 20185106, nat_lit 8650834, nat_lit 2883602, nat_lit 15, nat_lit 68723802337, nat_lit 179, nat_lit 15, nat_lit 1441810]]
theorem salez6L0C0_ok : levelOK 840 11 salez6ListedT salez6Q false salez6L0C0P [] salez6L0C0G = true := by
  decide +kernel
noncomputable def salez6L0C0O : List Nat := [
  nat_lit 1, nat_lit 841, nat_lit 1681, nat_lit 2521, nat_lit 3361, nat_lit 5041, nat_lit 7561, nat_lit 961, nat_lit 2641, nat_lit 3481, nat_lit 4321, nat_lit 5161,
  nat_lit 7681, nat_lit 169, nat_lit 1849, nat_lit 2689, nat_lit 3529, nat_lit 6889, nat_lit 289, nat_lit 2809, nat_lit 4489, nat_lit 5329, nat_lit 6169, nat_lit 361,
  nat_lit 2041, nat_lit 3721, nat_lit 6241, nat_lit 7921, nat_lit 8761, nat_lit 529, nat_lit 1369, nat_lit 2209, nat_lit 5569, nat_lit 8089]
theorem salez6L0C0_open : opens 840 salez6L0C0P salez6L0C0G = salez6L0C0O := by
  decide +kernel

noncomputable def salez6L1C0P : List Nat := [
  1, 841, 1681, 2521, 3361, 5041, 7561, 961, 2641, 3481, 4321, 5161,
  7681, 169, 1849, 2689, 3529, 6889, 289, 2809, 4489, 5329, 6169, 361,
  2041, 3721, 6241, 7921, 8761, 529, 1369, 2209, 5569, 8089]
noncomputable def salez6L1C0G : List (List Nat) := [
  [nat_lit 15, nat_lit 137440657425, nat_lit 2680059854937, nat_lit 2680059854873, nat_lit 9826885435545, nat_lit 15, nat_lit 15, nat_lit 1703954, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 9826885435433, nat_lit 15],
  [nat_lit 15, nat_lit 1703954, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 68739662033, nat_lit 15, nat_lit 15, nat_lit 137440657425, nat_lit 2680059854937, nat_lit 2680059854873, nat_lit 755915948055, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 137440657425, nat_lit 2680059854937, nat_lit 2680059854873, nat_lit 131203090, nat_lit 15, nat_lit 15, nat_lit 1703954, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 15],
  [nat_lit 927369339995573, nat_lit 131203122, nat_lit 1703954, nat_lit 15, nat_lit 211, nat_lit 3779571351978, nat_lit 15, nat_lit 9826885304617, nat_lit 9826885304393, nat_lit 137440657425, nat_lit 2680059854937, nat_lit 2680059854873, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 9826885304473, nat_lit 137440657425, nat_lit 2680059854937, nat_lit 2680059854873, nat_lit 755914375386, nat_lit 1855427315125, nat_lit 15, nat_lit 1703954, nat_lit 9826885566537, nat_lit 211, nat_lit 187432978],
  [nat_lit 15, nat_lit 8519858, nat_lit 15, nat_lit 15, nat_lit 137440657425, nat_lit 93716514, nat_lit 2680059854873, nat_lit 755915948058, nat_lit 15, nat_lit 15, nat_lit 1703954, nat_lit 15, nat_lit 211],
  [nat_lit 2680059854937, nat_lit 93716530, nat_lit 755915948087, nat_lit 15, nat_lit 15, nat_lit 1703954, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 137440657425],
  [nat_lit 15, nat_lit 15, nat_lit 1703954, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 59637778, nat_lit 15, nat_lit 15, nat_lit 137440657425, nat_lit 2680059854937, nat_lit 11927602, nat_lit 755915948087],
  [nat_lit 9826885435545, nat_lit 15, nat_lit 15, nat_lit 1703954, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 59637778, nat_lit 15, nat_lit 15, nat_lit 137440657425, nat_lit 2680059854937, nat_lit 11927602],
  [nat_lit 15, nat_lit 59637778, nat_lit 15, nat_lit 15, nat_lit 137440657425, nat_lit 2680059854937, nat_lit 11927602, nat_lit 755915948055, nat_lit 15, nat_lit 15, nat_lit 1703954, nat_lit 15, nat_lit 211],
  [nat_lit 11927602, nat_lit 9826885959705, nat_lit 15, nat_lit 15, nat_lit 1703954, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 59637778, nat_lit 15, nat_lit 15, nat_lit 137440657425, nat_lit 2680059854937],
  [nat_lit 211, nat_lit 3779571351978, nat_lit 59637778, nat_lit 9826885304617, nat_lit 9826885304393, nat_lit 137440657425, nat_lit 2680059854937, nat_lit 11927602, nat_lit 15, nat_lit 15, nat_lit 9826885566521, nat_lit 1703954, nat_lit 18743410],
  [nat_lit 137440657425, nat_lit 93716514, nat_lit 11927602, nat_lit 755915948058, nat_lit 15, nat_lit 15, nat_lit 1703954, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 59637778, nat_lit 15, nat_lit 15],
  [nat_lit 211, nat_lit 15, nat_lit 412325380113, nat_lit 15, nat_lit 15, nat_lit 137440657425, nat_lit 3407954, nat_lit 68722884689, nat_lit 8519698, nat_lit 15, nat_lit 15, nat_lit 1703954, nat_lit 15],
  [nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 412325380113, nat_lit 15, nat_lit 15, nat_lit 137440657425, nat_lit 3407954, nat_lit 68722884689, nat_lit 8519698, nat_lit 15, nat_lit 15, nat_lit 1703954],
  [nat_lit 137440657425, nat_lit 3407954, nat_lit 68722884689, nat_lit 8519698, nat_lit 15, nat_lit 15, nat_lit 1703954, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 412325380113, nat_lit 15, nat_lit 15],
  [nat_lit 1703954, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 412325380113, nat_lit 15, nat_lit 15, nat_lit 137440657425, nat_lit 3407954, nat_lit 68722884689, nat_lit 8519698, nat_lit 15, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 1703954, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 412325380113, nat_lit 15, nat_lit 15, nat_lit 137440657425, nat_lit 3407954, nat_lit 68722884689, nat_lit 8519698],
  [nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 412325380113, nat_lit 15, nat_lit 15, nat_lit 137440657425, nat_lit 3407954, nat_lit 68722884689, nat_lit 8519698, nat_lit 15, nat_lit 15, nat_lit 1703954],
  [nat_lit 15, nat_lit 137440657425, nat_lit 3407954, nat_lit 68722884689, nat_lit 8519698, nat_lit 15, nat_lit 15, nat_lit 1703954, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 412325380113, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 137440657425, nat_lit 3407954, nat_lit 68722884689, nat_lit 8519698, nat_lit 15, nat_lit 15, nat_lit 1703954, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 412325380113],
  [nat_lit 15, nat_lit 15, nat_lit 1703954, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 412325380113, nat_lit 15, nat_lit 15, nat_lit 137440657425, nat_lit 3407954, nat_lit 68722884689, nat_lit 8519698],
  [nat_lit 412325380113, nat_lit 15, nat_lit 15, nat_lit 137440657425, nat_lit 3407954, nat_lit 68722884689, nat_lit 8519698, nat_lit 15, nat_lit 15, nat_lit 1703954, nat_lit 15, nat_lit 211, nat_lit 15],
  [nat_lit 15, nat_lit 9826885566582, nat_lit 15, nat_lit 15, nat_lit 137440657425, nat_lit 11927586, nat_lit 2680059854873, nat_lit 9826885959705, nat_lit 15, nat_lit 15, nat_lit 1703954, nat_lit 15, nat_lit 211],
  [nat_lit 211, nat_lit 187432978, nat_lit 15, nat_lit 9826885304998, nat_lit 9826885304473, nat_lit 137440657425, nat_lit 11927586, nat_lit 2680059854873, nat_lit 31267362701337, nat_lit 15, nat_lit 137457696881, nat_lit 1703954, nat_lit 9826885566537],
  [nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 8519858, nat_lit 15, nat_lit 15, nat_lit 137440657425, nat_lit 11927586, nat_lit 2680059854873, nat_lit 31267362701337, nat_lit 15, nat_lit 15, nat_lit 1703954],
  [nat_lit 15, nat_lit 137440657425, nat_lit 11927586, nat_lit 93716530, nat_lit 31267362701337, nat_lit 15, nat_lit 15, nat_lit 1703954, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 9826887925786, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 137440657425, nat_lit 11927586, nat_lit 2680059854873, nat_lit 9826885435545, nat_lit 15, nat_lit 15, nat_lit 1703954, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 9826885435433],
  [nat_lit 15, nat_lit 15, nat_lit 1703954, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 9826885959785, nat_lit 15, nat_lit 15, nat_lit 137440657425, nat_lit 11927586, nat_lit 2680059854873, nat_lit 187433074],
  [nat_lit 15, nat_lit 1703954, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 412325380113, nat_lit 15, nat_lit 15, nat_lit 137440657425, nat_lit 3407954, nat_lit 68722884689, nat_lit 8519698, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 137440657425, nat_lit 3407954, nat_lit 68722884689, nat_lit 8519698, nat_lit 15, nat_lit 15, nat_lit 1703954, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 412325380113],
  [nat_lit 15, nat_lit 15, nat_lit 1703954, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 412325380113, nat_lit 15, nat_lit 15, nat_lit 137440657425, nat_lit 3407954, nat_lit 68722884689, nat_lit 8519698],
  [nat_lit 68722884689, nat_lit 8519698, nat_lit 15, nat_lit 15, nat_lit 1703954, nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 412325380113, nat_lit 15, nat_lit 15, nat_lit 137440657425, nat_lit 3407954],
  [nat_lit 15, nat_lit 211, nat_lit 15, nat_lit 412325380113, nat_lit 15, nat_lit 15, nat_lit 137440657425, nat_lit 3407954, nat_lit 68722884689, nat_lit 8519698, nat_lit 15, nat_lit 15, nat_lit 1703954]]
theorem salez6L1C0_ok : levelOK 9240 13 salez6ListedT salez6Q false salez6L1C0P [] salez6L1C0G = true := by
  decide +kernel
noncomputable def salez6L1C0O : List Nat := [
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
theorem salez6L1C0_open : opens 9240 salez6L1C0P salez6L1C0G = salez6L1C0O := by
  decide +kernel

noncomputable def salez6L2C0P : List Nat := [
  1, 46201, 55441, 73921, 92401, 110881, 841, 19321, 37801, 56281, 65521, 111721,
  1681, 10921, 57121, 66361, 84841, 103321, 112561, 30241, 57961, 113401, 3361, 12601,
  77281, 5041, 23521, 32761, 78961, 88201, 106681, 35281, 44521, 63001, 81481]
noncomputable def salez6L2C0G : List (List Nat) := [
  [nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 8177618124889, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 8177618124841],
  [nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 144834578, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 11927826, nat_lit 1855437799704, nat_lit 962217508881, nat_lit 15, nat_lit 15, nat_lit 2228242],
  [nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 86900770, nat_lit 13675178099109, nat_lit 8177618124841, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 68768498705],
  [nat_lit 68729700625, nat_lit 49021970, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 8177618124889, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 15874201354661],
  [nat_lit 8177618124889, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 15, nat_lit 153862912869813, nat_lit 8177618124841, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15],
  [nat_lit 34565901256117, nat_lit 15, nat_lit 8177618124841, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 8177618124889, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15],
  [nat_lit 15, nat_lit 8177618124889, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 86900770, nat_lit 13675178099109, nat_lit 37486866, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466],
  [nat_lit 15, nat_lit 15874201354661, nat_lit 68729700625, nat_lit 8177618124841, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 8177618124889, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657],
  [nat_lit 4456466, nat_lit 15, nat_lit 8177618124889, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 15874201354279, nat_lit 153862912869813, nat_lit 8177618124841, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145],
  [nat_lit 412319088657, nat_lit 15, nat_lit 34565901256117, nat_lit 15, nat_lit 8177618124841, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 8177618124889, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15],
  [nat_lit 8177618124841, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 8177618124889, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 15874201354279, nat_lit 15],
  [nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 144834578, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 11927826, nat_lit 1855437799704, nat_lit 962217508881, nat_lit 15, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 17523468009498, nat_lit 15, nat_lit 8177618124841, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 8177618124889, nat_lit 15, nat_lit 15, nat_lit 275],
  [nat_lit 17523468009498, nat_lit 15, nat_lit 8177618124841, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 8177618124889, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 144834578, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 11927826, nat_lit 1855437799704, nat_lit 962217508881],
  [nat_lit 4456466, nat_lit 15, nat_lit 8177618124889, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 86900770, nat_lit 13675178099109, nat_lit 8177618124841, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145],
  [nat_lit 412319088657, nat_lit 15, nat_lit 15874201354661, nat_lit 68729700625, nat_lit 8177618124841, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 68756963601, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15],
  [nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 8177618124889, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 17523468009498, nat_lit 153862912869813, nat_lit 8177618124841, nat_lit 15, nat_lit 15, nat_lit 2228242],
  [nat_lit 15, nat_lit 637272114, nat_lit 275, nat_lit 1305671762197, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 17523468009498, nat_lit 15, nat_lit 8177618124841, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 8177618124889],
  [nat_lit 8177622056983, nat_lit 3779586818070, nat_lit 412319088657, nat_lit 8177618124982, nat_lit 15874201354661, nat_lit 68729700625, nat_lit 8177618124841, nat_lit 15, nat_lit 64252710879657, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 64252714156185, nat_lit 8177618124889, nat_lit 8177622056986, nat_lit 8177622056983, nat_lit 275],
  [nat_lit 64252714156185, nat_lit 8177618124889, nat_lit 8177622056986, nat_lit 8177622056983, nat_lit 275, nat_lit 1305671762197, nat_lit 1284160863210965, nat_lit 412319088657, nat_lit 8177618124982, nat_lit 165407784961237, nat_lit 32366874984725, nat_lit 8177618124841, nat_lit 15, nat_lit 64252710879657, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466],
  [nat_lit 412319088657, nat_lit 8177618124982, nat_lit 165407784961237, nat_lit 32366874984725, nat_lit 8177618124841, nat_lit 15, nat_lit 64252710879657, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 54357107802389, nat_lit 8177618124889, nat_lit 8177622056986, nat_lit 8177622056983, nat_lit 275, nat_lit 8177622056983, nat_lit 3779586818070],
  [nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 8177618124889, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 1305671762197, nat_lit 3779571353466, nat_lit 412319088657, nat_lit 15, nat_lit 1855427313941, nat_lit 23021029164245, nat_lit 8177618124841, nat_lit 15, nat_lit 64252710879385, nat_lit 2228242],
  [nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 64252714156057, nat_lit 3779571353466, nat_lit 412319088657, nat_lit 15, nat_lit 1855427313941, nat_lit 23021029164245, nat_lit 8177618124841, nat_lit 15, nat_lit 64252710879385, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 8177618124889],
  [nat_lit 64252710879385, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 8177618124889, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 64252714156057, nat_lit 3779571353466, nat_lit 412319088657, nat_lit 15, nat_lit 86900770, nat_lit 13675178099109, nat_lit 8177618124841, nat_lit 15],
  [nat_lit 15, nat_lit 15874201354282, nat_lit 24510498, nat_lit 8177618124841, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 8177618124889, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657],
  [nat_lit 4456466, nat_lit 15, nat_lit 8177618124889, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 1911816210, nat_lit 24510498, nat_lit 8177618124841, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145],
  [nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 15874201354282, nat_lit 24510498, nat_lit 8177618124841, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 8177618124889, nat_lit 15],
  [nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 11927826, nat_lit 24510498, nat_lit 962217508881, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 144834578, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15],
  [nat_lit 24510498, nat_lit 8177618124841, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 8177618124889, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 86900770],
  [nat_lit 8177618124889, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 15874201354661, nat_lit 24510498, nat_lit 8177618124841, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15],
  [nat_lit 144834578, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514, nat_lit 1855437799704, nat_lit 962217508881, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514, nat_lit 13675178099109, nat_lit 8177618124841, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 8177618124889, nat_lit 15, nat_lit 15, nat_lit 275],
  [nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 8177618124889, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514, nat_lit 68729700625, nat_lit 8177618124841, nat_lit 15],
  [nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514, nat_lit 153862912869813, nat_lit 8177618124841, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 8177618124889, nat_lit 15, nat_lit 15]]
theorem salez6L2C0_ok : levelOK 120120 17 salez6ListedT salez6Q false salez6L2C0P [] salez6L2C0G = true := by
  decide +kernel
noncomputable def salez6L2C0O : List Nat := [
  nat_lit 1, nat_lit 120121, nat_lit 600601, nat_lit 840841, nat_lit 960961, nat_lit 1201201, nat_lit 1321321, nat_lit 1561561, nat_lit 1681681, nat_lit 1801801, nat_lit 286441, nat_lit 526681,
  nat_lit 646801, nat_lit 887041, nat_lit 1007161, nat_lit 1247401, nat_lit 1727881, nat_lit 1848001, nat_lit 55441, nat_lit 175561, nat_lit 415801, nat_lit 535921, nat_lit 776161, nat_lit 1256641,
  nat_lit 1376761, nat_lit 1857241, nat_lit 314161, nat_lit 434281, nat_lit 914761, nat_lit 1155001, nat_lit 1275121, nat_lit 1515361, nat_lit 1635481, nat_lit 1875721, nat_lit 212521, nat_lit 332641,
  nat_lit 572881, nat_lit 693001, nat_lit 933241, nat_lit 1053361, nat_lit 1413721, nat_lit 1533841, nat_lit 2014321, nat_lit 231001, nat_lit 471241, nat_lit 591361, nat_lit 1071841, nat_lit 1312081,
  nat_lit 1432201, nat_lit 1672441, nat_lit 1792561, nat_lit 2032801, nat_lit 841, nat_lit 241081, nat_lit 361201, nat_lit 601441, nat_lit 721561, nat_lit 961801, nat_lit 1442281, nat_lit 1562401,
  nat_lit 19321, nat_lit 499801, nat_lit 619921, nat_lit 1100401, nat_lit 1340641, nat_lit 1460761, nat_lit 1701001, nat_lit 1821121, nat_lit 157921, nat_lit 398161, nat_lit 518281, nat_lit 758521,
  nat_lit 878641, nat_lit 1118881, nat_lit 1599361, nat_lit 1719481, nat_lit 176401, nat_lit 416641, nat_lit 656881, nat_lit 777001, nat_lit 1257481, nat_lit 1497721, nat_lit 1617841, nat_lit 1858081,
  nat_lit 1978201, nat_lit 185641, nat_lit 305761, nat_lit 786241, nat_lit 1026481, nat_lit 1146601, nat_lit 1386841, nat_lit 1506961, nat_lit 1747201, nat_lit 1987441, nat_lit 472081, nat_lit 712321,
  nat_lit 832441, nat_lit 1072681, nat_lit 1192801, nat_lit 1433041, nat_lit 1913521, nat_lit 2033641, nat_lit 1681, nat_lit 121801, nat_lit 362041, nat_lit 602281, nat_lit 842521, nat_lit 962641,
  nat_lit 1443121, nat_lit 1683361, nat_lit 1803481, nat_lit 131041, nat_lit 371281, nat_lit 491401, nat_lit 971881, nat_lit 1212121, nat_lit 1332241, nat_lit 1572481, nat_lit 1692601, nat_lit 1932841,
  nat_lit 57121, nat_lit 177241, nat_lit 657721, nat_lit 897961, nat_lit 1018081, nat_lit 1258321, nat_lit 1378441, nat_lit 1618681, nat_lit 186481, nat_lit 426721, nat_lit 546841, nat_lit 787081,
  nat_lit 907201, nat_lit 1147441, nat_lit 1627921, nat_lit 1748041, nat_lit 204961, nat_lit 685441, nat_lit 805561, nat_lit 1286041, nat_lit 1526281, nat_lit 1646401, nat_lit 1886641, nat_lit 2006761,
  nat_lit 343561, nat_lit 583801, nat_lit 703921, nat_lit 944161, nat_lit 1064281, nat_lit 1304521, nat_lit 1785001, nat_lit 1905121, nat_lit 112561, nat_lit 593041, nat_lit 833281, nat_lit 1073521,
  nat_lit 1313761, nat_lit 1433881, nat_lit 1914361, nat_lit 871081, nat_lit 1499401, nat_lit 714001, nat_lit 243601, nat_lit 483841, nat_lit 603961, nat_lit 1204561, nat_lit 1685041, nat_lit 12601,
  nat_lit 132721, nat_lit 733321, nat_lit 1213801, nat_lit 1814401, nat_lit 557761, nat_lit 798001, nat_lit 918121, nat_lit 1518721, nat_lit 1999201, nat_lit 5041, nat_lit 485521, nat_lit 605641,
  nat_lit 1086121, nat_lit 1326361, nat_lit 1446481, nat_lit 1686721, nat_lit 1806841, nat_lit 143641, nat_lit 383881, nat_lit 504001, nat_lit 744241, nat_lit 864361, nat_lit 1104601, nat_lit 1585081,
  nat_lit 1705201, nat_lit 32761, nat_lit 273001, nat_lit 393121, nat_lit 633361, nat_lit 1113841, nat_lit 1233961, nat_lit 1714441, nat_lit 1954681, nat_lit 78961, nat_lit 319201, nat_lit 799681,
  nat_lit 919801, nat_lit 1400281, nat_lit 1640521, nat_lit 1760641, nat_lit 2000881, nat_lit 328441, nat_lit 448561, nat_lit 929041, nat_lit 1169281, nat_lit 1289401, nat_lit 1529641, nat_lit 1649761,
  nat_lit 1890001, nat_lit 226801, nat_lit 346921, nat_lit 587161, nat_lit 707281, nat_lit 947521, nat_lit 1428001, nat_lit 1548121, nat_lit 2028601, nat_lit 155401, nat_lit 275521, nat_lit 515761,
  nat_lit 635881, nat_lit 876121, nat_lit 1356601, nat_lit 1476721, nat_lit 1957201, nat_lit 44521, nat_lit 164641, nat_lit 404881, nat_lit 885361, nat_lit 1005481, nat_lit 1485961, nat_lit 1726201,
  nat_lit 1846321, nat_lit 63001, nat_lit 543481, nat_lit 783721, nat_lit 903841, nat_lit 1144081, nat_lit 1264201, nat_lit 1504441, nat_lit 1984921, nat_lit 201601, nat_lit 321721, nat_lit 561961,
  nat_lit 1042441, nat_lit 1162561, nat_lit 1643041, nat_lit 1883281, nat_lit 2003401]
theorem salez6L2C0_open : opens 120120 salez6L2C0P salez6L2C0G = salez6L2C0O := by
  decide +kernel

noncomputable def salez6L2C1P : List Nat := [
  90721, 99961, 109201, 961, 10201, 28681, 47161, 65641, 74881, 11881, 21121, 39601,
  58081, 76561, 85801, 3481, 21961, 31201, 77401, 86641, 105121, 22801, 32041, 50521,
  69001, 87481, 96721, 79081, 88321, 44641, 53881, 72361, 90841, 109321, 118561]
noncomputable def salez6L2C1G : List (List Nat) := [
  [nat_lit 15, nat_lit 24510514, nat_lit 15, nat_lit 8177618124841, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 8177618124889, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 1305671762197, nat_lit 15, nat_lit 412319088657],
  [nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 8177618124889, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514, nat_lit 15, nat_lit 8177618124841],
  [nat_lit 4456466, nat_lit 15, nat_lit 8177618124889, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514, nat_lit 3504695017654, nat_lit 8177618124841, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145],
  [nat_lit 15, nat_lit 24510514, nat_lit 8177618124825, nat_lit 962217508881, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 68721705185, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657],
  [nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 68721705185, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514, nat_lit 8177618124825, nat_lit 3504693444790],
  [nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514, nat_lit 68729700625, nat_lit 3504693444790, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 68721705185, nat_lit 15],
  [nat_lit 3504693444790, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 68721705185, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514, nat_lit 8177618124825],
  [nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514, nat_lit 8177618124825, nat_lit 3504693444790, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 68721705185],
  [nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514, nat_lit 8177618124825, nat_lit 3504693444790, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 68721705185, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 77987890, nat_lit 171573266, nat_lit 962217508881, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 68721705185, nat_lit 15, nat_lit 15, nat_lit 275],
  [nat_lit 86900770, nat_lit 171573266, nat_lit 30167852516453, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 68721705185, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15],
  [nat_lit 15, nat_lit 68721705185, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 77987890, nat_lit 171573266, nat_lit 49021970, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466],
  [nat_lit 15, nat_lit 77987890, nat_lit 171573266, nat_lit 30167852516453, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 68721705185, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657],
  [nat_lit 4456466, nat_lit 15, nat_lit 68721705185, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 77987890, nat_lit 171573266, nat_lit 30167852516453, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145],
  [nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 77987890, nat_lit 171573266, nat_lit 30167852516453, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 68721705185, nat_lit 15],
  [nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 77987890, nat_lit 8177618124825, nat_lit 30167852516453, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 68721705185, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15],
  [nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 68721705185, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 77987890, nat_lit 8177618124825, nat_lit 30167852516453, nat_lit 15, nat_lit 15],
  [nat_lit 68721705185, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 77987890, nat_lit 8177618124825, nat_lit 30167852516453, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15],
  [nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 77987890, nat_lit 8177618124825, nat_lit 962217508881, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 68721705185, nat_lit 15, nat_lit 15],
  [nat_lit 15, nat_lit 86900770, nat_lit 8177618124825, nat_lit 37486866, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 68721705185, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657],
  [nat_lit 4456466, nat_lit 15, nat_lit 68721705185, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 77987890, nat_lit 68729700625, nat_lit 30167852516453, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145],
  [nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 77987890, nat_lit 8177618124825, nat_lit 962217508881, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 68721705185],
  [nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 86900770, nat_lit 8177618124825, nat_lit 30167852516453, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 68721705185, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15],
  [nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 68721705185, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 77987890, nat_lit 68729700625, nat_lit 30167852516453, nat_lit 15, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 77987890, nat_lit 8177618124825, nat_lit 30167852516453, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 68721705185, nat_lit 15, nat_lit 15, nat_lit 275],
  [nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 68721705185, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 77987890, nat_lit 8177618124825, nat_lit 30167852516453, nat_lit 15],
  [nat_lit 15, nat_lit 68721705185, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 77987890, nat_lit 8177618124825, nat_lit 30167852516453, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466],
  [nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 54357107802389, nat_lit 68721705185, nat_lit 8177622056999, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 8177622056999, nat_lit 412319088657, nat_lit 8177617863718, nat_lit 77987890, nat_lit 8177618124825, nat_lit 30167852516453, nat_lit 8177622056982, nat_lit 64252710879657],
  [nat_lit 68721705185, nat_lit 68775709345, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 8177622056999, nat_lit 412319088657, nat_lit 8177617863718, nat_lit 77987890, nat_lit 8177618124825, nat_lit 962217508881, nat_lit 8177622056982, nat_lit 64252710879657, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 64252714156185],
  [nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 68721705185, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 77987890, nat_lit 24510498, nat_lit 962217508881, nat_lit 15],
  [nat_lit 15, nat_lit 68721705185, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 86900770, nat_lit 24510498, nat_lit 30167852516453, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466],
  [nat_lit 15, nat_lit 77987890, nat_lit 24510498, nat_lit 30167852516453, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 68721705185, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657],
  [nat_lit 4456466, nat_lit 15, nat_lit 68721705185, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 77987890, nat_lit 24510498, nat_lit 30167852516453, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145],
  [nat_lit 412319088657, nat_lit 15, nat_lit 77987890, nat_lit 24510498, nat_lit 30167852516453, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 68721705185, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15],
  [nat_lit 30167852516453, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 68721705185, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 77987890, nat_lit 24510498]]
theorem salez6L2C1_ok : levelOK 120120 17 salez6ListedT salez6Q false salez6L2C1P [] salez6L2C1G = true := by
  decide +kernel
noncomputable def salez6L2C1O : List Nat := [
  nat_lit 90721, nat_lit 330961, nat_lit 571201, nat_lit 691321, nat_lit 1171801, nat_lit 1412041, nat_lit 1532161, nat_lit 1892521, nat_lit 99961, nat_lit 220081, nat_lit 700561, nat_lit 940801,
  nat_lit 1060921, nat_lit 1301161, nat_lit 1421281, nat_lit 1661521, nat_lit 1901761, nat_lit 229321, nat_lit 469561, nat_lit 589681, nat_lit 829921, nat_lit 950041, nat_lit 1190281, nat_lit 1670761,
  nat_lit 1790881, nat_lit 961, nat_lit 481441, nat_lit 601561, nat_lit 1082041, nat_lit 1322281, nat_lit 1442401, nat_lit 1682641, nat_lit 1802761, nat_lit 10201, nat_lit 130321, nat_lit 610801,
  nat_lit 851041, nat_lit 971161, nat_lit 1211401, nat_lit 1331521, nat_lit 1571761, nat_lit 28681, nat_lit 268921, nat_lit 389041, nat_lit 629281, nat_lit 1109761, nat_lit 1229881, nat_lit 1710361,
  nat_lit 1950601, nat_lit 167281, nat_lit 287401, nat_lit 767881, nat_lit 1008121, nat_lit 1128241, nat_lit 1368481, nat_lit 1488601, nat_lit 1728841, nat_lit 65641, nat_lit 185761, nat_lit 426001,
  nat_lit 546121, nat_lit 786361, nat_lit 1266841, nat_lit 1386961, nat_lit 1867441, nat_lit 74881, nat_lit 315121, nat_lit 795601, nat_lit 915721, nat_lit 1396201, nat_lit 1636441, nat_lit 1756561,
  nat_lit 1996801, nat_lit 11881, nat_lit 132001, nat_lit 372241, nat_lit 852721, nat_lit 972841, nat_lit 1453321, nat_lit 1693561, nat_lit 1813681, nat_lit 381481, nat_lit 501601, nat_lit 982081,
  nat_lit 1222321, nat_lit 1342441, nat_lit 1582681, nat_lit 1702801, nat_lit 1943041, nat_lit 39601, nat_lit 279841, nat_lit 399961, nat_lit 640201, nat_lit 760321, nat_lit 1000561, nat_lit 1481041,
  nat_lit 1601161, nat_lit 58081, nat_lit 538561, nat_lit 658681, nat_lit 1139161, nat_lit 1379401, nat_lit 1499521, nat_lit 1739761, nat_lit 1859881, nat_lit 196681, nat_lit 436921, nat_lit 557041,
  nat_lit 797281, nat_lit 917401, nat_lit 1157641, nat_lit 1638121, nat_lit 1758241, nat_lit 85801, nat_lit 326041, nat_lit 446161, nat_lit 686401, nat_lit 1166881, nat_lit 1287001, nat_lit 1767481,
  nat_lit 2007721, nat_lit 3481, nat_lit 243721, nat_lit 724201, nat_lit 844321, nat_lit 1324801, nat_lit 1565041, nat_lit 1685161, nat_lit 1925401, nat_lit 382321, nat_lit 622561, nat_lit 742681,
  nat_lit 982921, nat_lit 1103041, nat_lit 1343281, nat_lit 1823761, nat_lit 1943881, nat_lit 151321, nat_lit 271441, nat_lit 511681, nat_lit 631801, nat_lit 872041, nat_lit 1352521, nat_lit 1472641,
  nat_lit 1953121, nat_lit 197521, nat_lit 317641, nat_lit 557881, nat_lit 1038361, nat_lit 1158481, nat_lit 1638961, nat_lit 1879201, nat_lit 1999321, nat_lit 86641, nat_lit 567121, nat_lit 687241,
  nat_lit 1167721, nat_lit 1407961, nat_lit 1528081, nat_lit 1768321, nat_lit 1888441, nat_lit 225241, nat_lit 465481, nat_lit 585601, nat_lit 825841, nat_lit 945961, nat_lit 1186201, nat_lit 1666681,
  nat_lit 1786801, nat_lit 22801, nat_lit 142921, nat_lit 383161, nat_lit 503281, nat_lit 743521, nat_lit 1224001, nat_lit 1344121, nat_lit 1824601, nat_lit 32041, nat_lit 272281, nat_lit 752761,
  nat_lit 872881, nat_lit 1353361, nat_lit 1593601, nat_lit 1713721, nat_lit 1953961, nat_lit 410881, nat_lit 651121, nat_lit 771241, nat_lit 1011481, nat_lit 1131601, nat_lit 1371841, nat_lit 1852321,
  nat_lit 1972441, nat_lit 69001, nat_lit 189121, nat_lit 429361, nat_lit 909841, nat_lit 1029961, nat_lit 1510441, nat_lit 1750681, nat_lit 1870801, nat_lit 87481, nat_lit 567961, nat_lit 808201,
  nat_lit 928321, nat_lit 1168561, nat_lit 1288681, nat_lit 1528921, nat_lit 2009401, nat_lit 96721, nat_lit 336961, nat_lit 457081, nat_lit 697321, nat_lit 817441, nat_lit 1057681, nat_lit 1538161,
  nat_lit 1658281, nat_lit 799801, nat_lit 1040041, nat_lit 328561, nat_lit 568801, nat_lit 44641, nat_lit 525121, nat_lit 765361, nat_lit 885481, nat_lit 1125721, nat_lit 1245841, nat_lit 1486081,
  nat_lit 1966561, nat_lit 53881, nat_lit 294121, nat_lit 414241, nat_lit 654481, nat_lit 774601, nat_lit 1014841, nat_lit 1495321, nat_lit 1615441, nat_lit 72361, nat_lit 552841, nat_lit 672961,
  nat_lit 1153441, nat_lit 1393681, nat_lit 1513801, nat_lit 1754041, nat_lit 1874161, nat_lit 210961, nat_lit 451201, nat_lit 571321, nat_lit 811561, nat_lit 931681, nat_lit 1171921, nat_lit 1652401,
  nat_lit 1772521, nat_lit 229441, nat_lit 709921, nat_lit 830041, nat_lit 1310521, nat_lit 1550761, nat_lit 1670881, nat_lit 1911121, nat_lit 2031241, nat_lit 238681, nat_lit 358801, nat_lit 839281,
  nat_lit 1079521, nat_lit 1199641, nat_lit 1439881, nat_lit 1560001, nat_lit 1800241]
theorem salez6L2C1_open : opens 120120 salez6L2C1P salez6L2C1G = salez6L2C1O := by
  decide +kernel

noncomputable def salez6L2C2P : List Nat := [
  9409, 27889, 37129, 83329, 92569, 111049, 1849, 20329, 38809, 48049, 94249, 103489,
  39649, 48889, 67369, 85849, 104329, 113569, 12769, 31249, 49729, 58969, 105169, 114409,
  6889, 16129, 34609, 53089, 71569, 80809, 289, 18769, 37249, 46489, 92689]
noncomputable def salez6L2C2G : List (List Nat) := [
  [nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514, nat_lit 64252711534649, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466],
  [nat_lit 15, nat_lit 24510514, nat_lit 64252711534649, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657],
  [nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514, nat_lit 64252711534649, nat_lit 137441181777],
  [nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514, nat_lit 64252711534649, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242],
  [nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514, nat_lit 68748443809, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306],
  [nat_lit 68729700625, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514],
  [nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 28967074, nat_lit 68729700625, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15],
  [nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 15, nat_lit 153862912869813, nat_lit 137441181777, nat_lit 15, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 34565901256117, nat_lit 15, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275],
  [nat_lit 15, nat_lit 15, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 11927826, nat_lit 1855437799704, nat_lit 137441181777],
  [nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 86900770, nat_lit 68748443809, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145],
  [nat_lit 1855437799704, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 11927826],
  [nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 86900770, nat_lit 68748443809, nat_lit 137441181777, nat_lit 15, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 28967074, nat_lit 68729700625, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275],
  [nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 15874201354279, nat_lit 153862912869813, nat_lit 137441181777, nat_lit 15],
  [nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 34565901256117, nat_lit 15, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15],
  [nat_lit 15, nat_lit 15874201354279, nat_lit 15, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657],
  [nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 28967074, nat_lit 68729700625, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15],
  [nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 15, nat_lit 153862912869813],
  [nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 34565901256117, nat_lit 15, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306],
  [nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 15, nat_lit 15, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15],
  [nat_lit 11927826, nat_lit 1855437799704, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15],
  [nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 86900770, nat_lit 68748443809, nat_lit 137441181777, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 11927826, nat_lit 24510498, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306],
  [nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 86900770, nat_lit 24510498, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15],
  [nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 28967074, nat_lit 24510498, nat_lit 137441181777, nat_lit 15, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 64252711534809, nat_lit 24510498, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275],
  [nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 1911816210, nat_lit 24510498, nat_lit 137441181777, nat_lit 15],
  [nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 64252711534809, nat_lit 24510498, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466],
  [nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 28967074, nat_lit 24510498, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 8177618387001, nat_lit 24510498, nat_lit 137441181777],
  [nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 1911816210, nat_lit 24510498, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15],
  [nat_lit 412319088657, nat_lit 15, nat_lit 8177618387001, nat_lit 24510498, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15],
  [nat_lit 24510498, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 8177618387001]]
theorem salez6L2C2_ok : levelOK 120120 17 salez6ListedT salez6Q false salez6L2C2P [] salez6L2C2G = true := by
  decide +kernel
noncomputable def salez6L2C2O : List Nat := [
  nat_lit 9409, nat_lit 249649, nat_lit 369769, nat_lit 610009, nat_lit 730129, nat_lit 970369, nat_lit 1450849, nat_lit 1570969, nat_lit 27889, nat_lit 508369, nat_lit 628489, nat_lit 1108969,
  nat_lit 1349209, nat_lit 1469329, nat_lit 1709569, nat_lit 1829689, nat_lit 37129, nat_lit 157249, nat_lit 637729, nat_lit 877969, nat_lit 998089, nat_lit 1238329, nat_lit 1358449, nat_lit 1598689,
  nat_lit 323569, nat_lit 563809, nat_lit 683929, nat_lit 924169, nat_lit 1044289, nat_lit 1284529, nat_lit 1765009, nat_lit 1885129, nat_lit 92569, nat_lit 212689, nat_lit 452929, nat_lit 573049,
  nat_lit 813289, nat_lit 1293769, nat_lit 1413889, nat_lit 1894369, nat_lit 351289, nat_lit 471409, nat_lit 951889, nat_lit 1192129, nat_lit 1312249, nat_lit 1552489, nat_lit 1672609, nat_lit 1912849,
  nat_lit 1849, nat_lit 242089, nat_lit 722569, nat_lit 842689, nat_lit 1323169, nat_lit 1563409, nat_lit 1683529, nat_lit 1923769, nat_lit 380689, nat_lit 620929, nat_lit 741049, nat_lit 981289,
  nat_lit 1101409, nat_lit 1341649, nat_lit 1461769, nat_lit 1822129, nat_lit 1942249, nat_lit 38809, nat_lit 158929, nat_lit 399169, nat_lit 639409, nat_lit 879649, nat_lit 999769, nat_lit 1480249,
  nat_lit 1720489, nat_lit 1840609, nat_lit 48049, nat_lit 168169, nat_lit 408409, nat_lit 528529, nat_lit 1009009, nat_lit 1249249, nat_lit 1369369, nat_lit 1609609, nat_lit 1729729, nat_lit 1969969,
  nat_lit 94249, nat_lit 214369, nat_lit 694849, nat_lit 935089, nat_lit 1055209, nat_lit 1295449, nat_lit 1415569, nat_lit 1655809, nat_lit 223609, nat_lit 463849, nat_lit 583969, nat_lit 824209,
  nat_lit 944329, nat_lit 1184569, nat_lit 1665049, nat_lit 1785169, nat_lit 279889, nat_lit 400009, nat_lit 880489, nat_lit 1120729, nat_lit 1240849, nat_lit 1481089, nat_lit 1601209, nat_lit 1841449,
  nat_lit 409249, nat_lit 649489, nat_lit 769609, nat_lit 1009849, nat_lit 1129969, nat_lit 1370209, nat_lit 1850689, nat_lit 1970809, nat_lit 67369, nat_lit 187489, nat_lit 427729, nat_lit 908209,
  nat_lit 1028329, nat_lit 1508809, nat_lit 1749049, nat_lit 1869169, nat_lit 85849, nat_lit 566329, nat_lit 806569, nat_lit 926689, nat_lit 1166929, nat_lit 1287049, nat_lit 1527289, nat_lit 2007769,
  nat_lit 224449, nat_lit 344569, nat_lit 584809, nat_lit 825049, nat_lit 1065289, nat_lit 1185409, nat_lit 1665889, nat_lit 1906129, nat_lit 2026249, nat_lit 113569, nat_lit 353809, nat_lit 594049,
  nat_lit 714169, nat_lit 1194649, nat_lit 1434889, nat_lit 1555009, nat_lit 1795249, nat_lit 1915369, nat_lit 12769, nat_lit 253009, nat_lit 373129, nat_lit 613369, nat_lit 1093849, nat_lit 1213969,
  nat_lit 1694449, nat_lit 1934689, nat_lit 151369, nat_lit 271489, nat_lit 751969, nat_lit 992209, nat_lit 1112329, nat_lit 1352569, nat_lit 1472689, nat_lit 1712929, nat_lit 1833049, nat_lit 49729,
  nat_lit 169849, nat_lit 410089, nat_lit 530209, nat_lit 770449, nat_lit 1010689, nat_lit 1250929, nat_lit 1371049, nat_lit 1851529, nat_lit 58969, nat_lit 299209, nat_lit 419329, nat_lit 539449,
  nat_lit 779689, nat_lit 899809, nat_lit 1380289, nat_lit 1620529, nat_lit 1740649, nat_lit 1980889, nat_lit 465529, nat_lit 585649, nat_lit 1066129, nat_lit 1306369, nat_lit 1426489, nat_lit 1666729,
  nat_lit 1786849, nat_lit 2027089, nat_lit 114409, nat_lit 594889, nat_lit 835129, nat_lit 955249, nat_lit 1195489, nat_lit 1315609, nat_lit 1555849, nat_lit 2036329, nat_lit 6889, nat_lit 127009,
  nat_lit 367249, nat_lit 487369, nat_lit 727609, nat_lit 1208089, nat_lit 1328209, nat_lit 1808689, nat_lit 16129, nat_lit 256369, nat_lit 736849, nat_lit 856969, nat_lit 1337449, nat_lit 1577689,
  nat_lit 1697809, nat_lit 1938049, nat_lit 394969, nat_lit 635209, nat_lit 755329, nat_lit 995569, nat_lit 1115689, nat_lit 1355929, nat_lit 1836409, nat_lit 1956529, nat_lit 53089, nat_lit 173209,
  nat_lit 413449, nat_lit 893929, nat_lit 1014049, nat_lit 1494529, nat_lit 1734769, nat_lit 1854889, nat_lit 71569, nat_lit 552049, nat_lit 792289, nat_lit 912409, nat_lit 1152649, nat_lit 1272769,
  nat_lit 1513009, nat_lit 1993489, nat_lit 80809, nat_lit 321049, nat_lit 441169, nat_lit 681409, nat_lit 801529, nat_lit 1041769, nat_lit 1522249, nat_lit 1642369, nat_lit 120409, nat_lit 240529,
  nat_lit 480769, nat_lit 961249, nat_lit 1081369, nat_lit 1561849, nat_lit 1802089, nat_lit 1922209, nat_lit 18769, nat_lit 138889, nat_lit 619369, nat_lit 859609, nat_lit 979729, nat_lit 1219969,
  nat_lit 1340089, nat_lit 1580329, nat_lit 37249, nat_lit 277489, nat_lit 397609, nat_lit 637849, nat_lit 1118329, nat_lit 1238449, nat_lit 1718929, nat_lit 1959169, nat_lit 166609, nat_lit 647089,
  nat_lit 767209, nat_lit 1247689, nat_lit 1487929, nat_lit 1608049, nat_lit 1848289, nat_lit 1968409, nat_lit 332929, nat_lit 453049, nat_lit 933529, nat_lit 1173769, nat_lit 1293889, nat_lit 1534129,
  nat_lit 1654249, nat_lit 1894489]
theorem salez6L2C2_open : opens 120120 salez6L2C2P salez6L2C2G = salez6L2C2O := by
  decide +kernel

noncomputable def salez6L2C3P : List Nat := [
  101929, 2809, 49009, 58249, 76729, 95209, 113689, 4489, 13729, 59929, 69169, 87649,
  106129, 5329, 14569, 33049, 51529, 70009, 79249, 15409, 24649, 70849, 80089, 98569,
  117049, 361, 18841, 28081, 74281, 83521, 102001, 20521, 85201, 3721, 22201]
noncomputable def salez6L2C3G : List (List Nat) := [
  [nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 86900770, nat_lit 24510498, nat_lit 137441181777, nat_lit 15, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514, nat_lit 33423474, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306],
  [nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514, nat_lit 33423474, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275],
  [nat_lit 24510514, nat_lit 33423474, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15],
  [nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514, nat_lit 68729700625, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466],
  [nat_lit 15, nat_lit 24510514, nat_lit 33423474, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657],
  [nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514, nat_lit 33423474, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145],
  [nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 8177618387001, nat_lit 171573266, nat_lit 137441181777],
  [nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 8177618387001, nat_lit 171573266, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145],
  [nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 8177618387001, nat_lit 171573266, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306],
  [nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 86900770, nat_lit 171573266, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15],
  [nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 28967074, nat_lit 171573266, nat_lit 137441181777, nat_lit 15, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 8177618387001, nat_lit 171573266, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275],
  [nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 8177618387001, nat_lit 33423474, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466],
  [nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 86900770, nat_lit 33423474, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 28967074, nat_lit 68729700625, nat_lit 137441181777],
  [nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 8177618387001, nat_lit 33423474, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15],
  [nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 8177618387001, nat_lit 33423474],
  [nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 8177618387001, nat_lit 33423474, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242],
  [nat_lit 8177618387001, nat_lit 33423474, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15],
  [nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 8177618387001, nat_lit 33423474, nat_lit 137441181777, nat_lit 15],
  [nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 8177618387001, nat_lit 33423474, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145],
  [nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 86900770, nat_lit 33423474, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15],
  [nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 28967074, nat_lit 68729700625],
  [nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 8177618387001, nat_lit 33423474, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306],
  [nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 8177618124969, nat_lit 77987874, nat_lit 2228450, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 755916472346],
  [nat_lit 77987874, nat_lit 2228450, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 755916472346, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 8177618124969],
  [nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 755916472346, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 8177618124969, nat_lit 77987874, nat_lit 2228450, nat_lit 15, nat_lit 15],
  [nat_lit 15, nat_lit 144834578, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 8177618124969, nat_lit 77987874, nat_lit 2228450, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466],
  [nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 86900770, nat_lit 77987874, nat_lit 2228450, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 755916472346, nat_lit 15, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 68756963601, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 8177618124969, nat_lit 77987874, nat_lit 2228450],
  [nat_lit 15, nat_lit 275, nat_lit 1305671762197, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 8177618124969, nat_lit 77987874, nat_lit 2228450, nat_lit 15, nat_lit 64252710879385, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 52158085071973, nat_lit 15],
  [nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 144834578, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 64252714156057, nat_lit 56232610, nat_lit 412319088657, nat_lit 15, nat_lit 8177618124969, nat_lit 77987874, nat_lit 2228450, nat_lit 15, nat_lit 64252710879385],
  [nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 8177618124969, nat_lit 24510498, nat_lit 2228450, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 755916472343, nat_lit 15, nat_lit 15, nat_lit 275],
  [nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 755916472343, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 8177618124969, nat_lit 24510498, nat_lit 2228450, nat_lit 15]]
theorem salez6L2C3_ok : levelOK 120120 17 salez6ListedT salez6Q false salez6L2C3P [] salez6L2C3G = true := by
  decide +kernel
noncomputable def salez6L2C3O : List Nat := [
  nat_lit 462289, nat_lit 702529, nat_lit 822649, nat_lit 1062889, nat_lit 1183009, nat_lit 1423249, nat_lit 1903729, nat_lit 2023849, nat_lit 2809, nat_lit 122929, nat_lit 363169, nat_lit 483289,
  nat_lit 723529, nat_lit 1204009, nat_lit 1324129, nat_lit 1804609, nat_lit 49009, nat_lit 169129, nat_lit 409369, nat_lit 889849, nat_lit 1009969, nat_lit 1490449, nat_lit 1730689, nat_lit 1850809,
  nat_lit 418609, nat_lit 538729, nat_lit 1019209, nat_lit 1259449, nat_lit 1379569, nat_lit 1619809, nat_lit 1739929, nat_lit 1980169, nat_lit 76729, nat_lit 316969, nat_lit 437089, nat_lit 677329,
  nat_lit 797449, nat_lit 1037689, nat_lit 1518169, nat_lit 1638289, nat_lit 95209, nat_lit 575689, nat_lit 695809, nat_lit 1176289, nat_lit 1416529, nat_lit 1536649, nat_lit 1776889, nat_lit 1897009,
  nat_lit 233809, nat_lit 474049, nat_lit 594169, nat_lit 834409, nat_lit 954529, nat_lit 1194769, nat_lit 1675249, nat_lit 1795369, nat_lit 4489, nat_lit 124609, nat_lit 605089, nat_lit 845329,
  nat_lit 965449, nat_lit 1205689, nat_lit 1325809, nat_lit 1566049, nat_lit 133849, nat_lit 374089, nat_lit 494209, nat_lit 734449, nat_lit 854569, nat_lit 1094809, nat_lit 1575289, nat_lit 1695409,
  nat_lit 59929, nat_lit 180049, nat_lit 420289, nat_lit 540409, nat_lit 780649, nat_lit 1261129, nat_lit 1381249, nat_lit 1861729, nat_lit 69169, nat_lit 309409, nat_lit 789889, nat_lit 910009,
  nat_lit 1390489, nat_lit 1630729, nat_lit 1750849, nat_lit 1991089, nat_lit 448009, nat_lit 688249, nat_lit 808369, nat_lit 1048609, nat_lit 1168729, nat_lit 1408969, nat_lit 1889449, nat_lit 2009569,
  nat_lit 106129, nat_lit 226249, nat_lit 466489, nat_lit 946969, nat_lit 1067089, nat_lit 1547569, nat_lit 1787809, nat_lit 1907929, nat_lit 5329, nat_lit 245569, nat_lit 365689, nat_lit 605929,
  nat_lit 726049, nat_lit 966289, nat_lit 1446769, nat_lit 1566889, nat_lit 134689, nat_lit 254809, nat_lit 495049, nat_lit 975529, nat_lit 1095649, nat_lit 1576129, nat_lit 1816369, nat_lit 1936489,
  nat_lit 33049, nat_lit 153169, nat_lit 633649, nat_lit 873889, nat_lit 994009, nat_lit 1234249, nat_lit 1354369, nat_lit 1594609, nat_lit 51529, nat_lit 291769, nat_lit 411889, nat_lit 652129,
  nat_lit 1132609, nat_lit 1252729, nat_lit 1733209, nat_lit 1973449, nat_lit 190129, nat_lit 310249, nat_lit 790729, nat_lit 1030969, nat_lit 1151089, nat_lit 1391329, nat_lit 1511449, nat_lit 1751689,
  nat_lit 319489, nat_lit 559729, nat_lit 679849, nat_lit 920089, nat_lit 1040209, nat_lit 1280449, nat_lit 1760929, nat_lit 1881049, nat_lit 375769, nat_lit 495889, nat_lit 976369, nat_lit 1216609,
  nat_lit 1336729, nat_lit 1576969, nat_lit 1697089, nat_lit 1937329, nat_lit 24649, nat_lit 505129, nat_lit 745369, nat_lit 865489, nat_lit 1105729, nat_lit 1225849, nat_lit 1466089, nat_lit 1946569,
  nat_lit 190969, nat_lit 431209, nat_lit 551329, nat_lit 791569, nat_lit 911689, nat_lit 1151929, nat_lit 1632409, nat_lit 1752529, nat_lit 80089, nat_lit 320329, nat_lit 440449, nat_lit 680689,
  nat_lit 1161169, nat_lit 1281289, nat_lit 1761769, nat_lit 2002009, nat_lit 218689, nat_lit 338809, nat_lit 819289, nat_lit 1059529, nat_lit 1179649, nat_lit 1419889, nat_lit 1540009, nat_lit 1780249,
  nat_lit 117049, nat_lit 237169, nat_lit 477409, nat_lit 597529, nat_lit 837769, nat_lit 1318249, nat_lit 1438369, nat_lit 1918849, nat_lit 361, nat_lit 120481, nat_lit 360721, nat_lit 480841,
  nat_lit 721081, nat_lit 1201561, nat_lit 1321681, nat_lit 1802161, nat_lit 259081, nat_lit 379201, nat_lit 859681, nat_lit 1099921, nat_lit 1220041, nat_lit 1460281, nat_lit 1580401, nat_lit 1820641,
  nat_lit 388441, nat_lit 628681, nat_lit 748801, nat_lit 989041, nat_lit 1109161, nat_lit 1349401, nat_lit 1829881, nat_lit 1950001, nat_lit 74281, nat_lit 314521, nat_lit 434641, nat_lit 674881,
  nat_lit 795001, nat_lit 1035241, nat_lit 1515721, nat_lit 1635841, nat_lit 203641, nat_lit 323761, nat_lit 564001, nat_lit 1044481, nat_lit 1164601, nat_lit 1645081, nat_lit 1885321, nat_lit 2005441,
  nat_lit 102001, nat_lit 222121, nat_lit 702601, nat_lit 942841, nat_lit 1062961, nat_lit 1303201, nat_lit 1423321, nat_lit 1663561, nat_lit 20521, nat_lit 380881, nat_lit 621121, nat_lit 1101601,
  nat_lit 1702201, nat_lit 1942441, nat_lit 445561, nat_lit 685801, nat_lit 805921, nat_lit 1406521, nat_lit 1887001, nat_lit 3721, nat_lit 123841, nat_lit 364081, nat_lit 844561, nat_lit 964681,
  nat_lit 1445161, nat_lit 1685401, nat_lit 1805521, nat_lit 22201, nat_lit 502681, nat_lit 742921, nat_lit 863041, nat_lit 1103281, nat_lit 1223401, nat_lit 1463641, nat_lit 1944121]
theorem salez6L2C3_open : opens 120120 salez6L2C3P salez6L2C3G = salez6L2C3O := by
  decide +kernel

noncomputable def salez6L2C4P : List Nat := [
  40681, 49921, 96121, 105361, 6241, 52441, 61681, 80161, 98641, 117121, 7921, 17161,
  63361, 72601, 91081, 109561, 8761, 18001, 36481, 54961, 73441, 82681, 529, 19009,
  37489, 55969, 65209, 111409, 1369, 10609, 56809, 66049, 84529, 103009, 2209]
noncomputable def salez6L2C4G : List (List Nat) := [
  [nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 1911816210, nat_lit 24510498, nat_lit 2228450, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 755916472343, nat_lit 15, nat_lit 15],
  [nat_lit 15, nat_lit 8177618124969, nat_lit 24510498, nat_lit 2228450, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 755916472343, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657],
  [nat_lit 2228450, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 144834578, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 8177618124969, nat_lit 24510498],
  [nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 755916472343, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 86900770, nat_lit 24510498, nat_lit 2228450, nat_lit 15, nat_lit 15, nat_lit 2228242],
  [nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514, nat_lit 77987874, nat_lit 2228450, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 755916472378, nat_lit 15],
  [nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514, nat_lit 77987874, nat_lit 2228450, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 144834578, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15],
  [nat_lit 77987874, nat_lit 2228450, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 755916472378, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514],
  [nat_lit 755916472378, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514, nat_lit 77987874, nat_lit 2228450, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15],
  [nat_lit 24510514, nat_lit 77987874, nat_lit 2228450, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 755916472378, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15],
  [nat_lit 15, nat_lit 755916472378, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514, nat_lit 77987874, nat_lit 2228450, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466],
  [nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 52158085071973, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 687366340625, nat_lit 77987874, nat_lit 2228450, nat_lit 15],
  [nat_lit 15, nat_lit 52158085071973, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 687366340625, nat_lit 77987874, nat_lit 2228450, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466],
  [nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 687366340625, nat_lit 77987874, nat_lit 2228450, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 144834578, nat_lit 15],
  [nat_lit 412319088657, nat_lit 15, nat_lit 86900770, nat_lit 77987874, nat_lit 2228450, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 68768498705, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15],
  [nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 52158085071973, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 687366340625, nat_lit 77987874, nat_lit 2228450, nat_lit 15, nat_lit 15, nat_lit 2228242],
  [nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 687366340625, nat_lit 77987874, nat_lit 2228450, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 52158085071973, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15],
  [nat_lit 144834578, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 8177618124969, nat_lit 77987874, nat_lit 2228450, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 86900770, nat_lit 77987874, nat_lit 2228450, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 755916472342, nat_lit 15, nat_lit 15, nat_lit 275],
  [nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 755916472342, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 8177618124969, nat_lit 77987874, nat_lit 2228450, nat_lit 15],
  [nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 8177618124969, nat_lit 77987874, nat_lit 2228450, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 755916472342, nat_lit 15, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 755916472342, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 8177618124969, nat_lit 77987874, nat_lit 2228450],
  [nat_lit 4456466, nat_lit 15, nat_lit 755916472342, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 8177618124969, nat_lit 77987874, nat_lit 2228450, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145],
  [nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 86900770, nat_lit 68748443809, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15],
  [nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 28967074, nat_lit 68729700625],
  [nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 137472376945, nat_lit 8177618386985, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306],
  [nat_lit 8177618386985, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 137472376945],
  [nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 137472376945, nat_lit 8177618386985, nat_lit 137441181777, nat_lit 15, nat_lit 15],
  [nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 137472376945, nat_lit 8177618386985, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466],
  [nat_lit 15, nat_lit 137472376945, nat_lit 8177618386985, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657],
  [nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 137472376945, nat_lit 8177618386985, nat_lit 137441181777],
  [nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 137472376945, nat_lit 8177618386985, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242],
  [nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 86900770, nat_lit 68748443809, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306],
  [nat_lit 68729700625, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 28967074],
  [nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 137472376945, nat_lit 8177618386985, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15],
  [nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 137472376945, nat_lit 8177618386985, nat_lit 137441181777, nat_lit 15]]
theorem salez6L2C4_ok : levelOK 120120 17 salez6ListedT salez6Q false salez6L2C4P [] salez6L2C4G = true := by
  decide +kernel
noncomputable def salez6L2C4O : List Nat := [
  nat_lit 160801, nat_lit 280921, nat_lit 521161, nat_lit 1001641, nat_lit 1121761, nat_lit 1602241, nat_lit 1842481, nat_lit 1962601, nat_lit 49921, nat_lit 530401, nat_lit 650521, nat_lit 1131001,
  nat_lit 1371241, nat_lit 1491361, nat_lit 1731601, nat_lit 1851721, nat_lit 216241, nat_lit 336361, nat_lit 816841, nat_lit 1057081, nat_lit 1177201, nat_lit 1417441, nat_lit 1537561, nat_lit 1777801,
  nat_lit 345601, nat_lit 585841, nat_lit 705961, nat_lit 946201, nat_lit 1066321, nat_lit 1306561, nat_lit 1787041, nat_lit 1907161, nat_lit 6241, nat_lit 246481, nat_lit 366601, nat_lit 606841,
  nat_lit 1087321, nat_lit 1207441, nat_lit 1687921, nat_lit 1928161, nat_lit 52441, nat_lit 292681, nat_lit 773161, nat_lit 893281, nat_lit 1373761, nat_lit 1614001, nat_lit 1734121, nat_lit 1974361,
  nat_lit 301921, nat_lit 422041, nat_lit 902521, nat_lit 1142761, nat_lit 1262881, nat_lit 1503121, nat_lit 1623241, nat_lit 1863481, nat_lit 200281, nat_lit 320401, nat_lit 560641, nat_lit 680761,
  nat_lit 921001, nat_lit 1401481, nat_lit 1521601, nat_lit 2002081, nat_lit 459001, nat_lit 579121, nat_lit 1059601, nat_lit 1299841, nat_lit 1419961, nat_lit 1660201, nat_lit 1780321, nat_lit 2020561,
  nat_lit 117121, nat_lit 357361, nat_lit 477481, nat_lit 717721, nat_lit 837841, nat_lit 1078081, nat_lit 1558561, nat_lit 1678681, nat_lit 7921, nat_lit 488401, nat_lit 728641, nat_lit 848761,
  nat_lit 1089001, nat_lit 1209121, nat_lit 1449361, nat_lit 1929841, nat_lit 17161, nat_lit 257401, nat_lit 377521, nat_lit 617761, nat_lit 737881, nat_lit 978121, nat_lit 1458601, nat_lit 1578721,
  nat_lit 63361, nat_lit 303601, nat_lit 423721, nat_lit 663961, nat_lit 1144441, nat_lit 1264561, nat_lit 1745041, nat_lit 1985281, nat_lit 192721, nat_lit 673201, nat_lit 793321, nat_lit 1273801,
  nat_lit 1514041, nat_lit 1634161, nat_lit 1874401, nat_lit 1994521, nat_lit 331321, nat_lit 571561, nat_lit 691681, nat_lit 931921, nat_lit 1052041, nat_lit 1292281, nat_lit 1772761, nat_lit 1892881,
  nat_lit 109561, nat_lit 349801, nat_lit 830281, nat_lit 950401, nat_lit 1430881, nat_lit 1671121, nat_lit 1791241, nat_lit 2031481, nat_lit 128881, nat_lit 249001, nat_lit 489241, nat_lit 609361,
  nat_lit 849601, nat_lit 1330081, nat_lit 1450201, nat_lit 1930681, nat_lit 18001, nat_lit 138121, nat_lit 378361, nat_lit 858841, nat_lit 978961, nat_lit 1459441, nat_lit 1699681, nat_lit 1819801,
  nat_lit 36481, nat_lit 516961, nat_lit 757201, nat_lit 877321, nat_lit 1117561, nat_lit 1237681, nat_lit 1477921, nat_lit 1958401, nat_lit 175081, nat_lit 295201, nat_lit 535441, nat_lit 1015921,
  nat_lit 1136041, nat_lit 1616521, nat_lit 1856761, nat_lit 1976881, nat_lit 73441, nat_lit 193561, nat_lit 674041, nat_lit 914281, nat_lit 1034401, nat_lit 1274641, nat_lit 1394761, nat_lit 1635001,
  nat_lit 202801, nat_lit 443041, nat_lit 563161, nat_lit 803401, nat_lit 923521, nat_lit 1163761, nat_lit 1644241, nat_lit 1764361, nat_lit 529, nat_lit 240769, nat_lit 360889, nat_lit 601129,
  nat_lit 1081609, nat_lit 1201729, nat_lit 1682209, nat_lit 1922449, nat_lit 139129, nat_lit 259249, nat_lit 739729, nat_lit 979969, nat_lit 1100089, nat_lit 1340329, nat_lit 1460449, nat_lit 1700689,
  nat_lit 37489, nat_lit 157609, nat_lit 397849, nat_lit 517969, nat_lit 758209, nat_lit 1238689, nat_lit 1358809, nat_lit 1839289, nat_lit 296209, nat_lit 416329, nat_lit 896809, nat_lit 1137049,
  nat_lit 1257169, nat_lit 1497409, nat_lit 1617529, nat_lit 1857769, nat_lit 425569, nat_lit 665809, nat_lit 785929, nat_lit 1026169, nat_lit 1146289, nat_lit 1386529, nat_lit 1867009, nat_lit 1987129,
  nat_lit 111409, nat_lit 351649, nat_lit 471769, nat_lit 712009, nat_lit 832129, nat_lit 1072369, nat_lit 1552849, nat_lit 1672969, nat_lit 1369, nat_lit 481849, nat_lit 601969, nat_lit 1082449,
  nat_lit 1322689, nat_lit 1442809, nat_lit 1683049, nat_lit 1803169, nat_lit 10609, nat_lit 130729, nat_lit 611209, nat_lit 851449, nat_lit 971569, nat_lit 1211809, nat_lit 1331929, nat_lit 1572169,
  nat_lit 297049, nat_lit 537289, nat_lit 657409, nat_lit 897649, nat_lit 1017769, nat_lit 1258009, nat_lit 1738489, nat_lit 1858609, nat_lit 66049, nat_lit 186169, nat_lit 426409, nat_lit 546529,
  nat_lit 786769, nat_lit 1267249, nat_lit 1387369, nat_lit 1867849, nat_lit 324769, nat_lit 444889, nat_lit 925369, nat_lit 1165609, nat_lit 1285729, nat_lit 1525969, nat_lit 1646089, nat_lit 1886329,
  nat_lit 223129, nat_lit 343249, nat_lit 583489, nat_lit 703609, nat_lit 943849, nat_lit 1424329, nat_lit 1544449, nat_lit 2024929, nat_lit 2209, nat_lit 482689, nat_lit 722929, nat_lit 843049,
  nat_lit 1083289, nat_lit 1203409, nat_lit 1443649, nat_lit 1924129]
theorem salez6L2C4_open : opens 120120 salez6L2C4P salez6L2C4G = salez6L2C4O := by
  decide +kernel

noncomputable def salez6L2C5P : List Nat := [
  11449, 29929, 48409, 66889, 76129, 24049, 33289, 51769, 70249, 88729, 97969, 8089,
  26569, 45049, 54289, 100489, 109729]
noncomputable def salez6L2C5G : List (List Nat) := [
  [nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 86900770, nat_lit 68748443809, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466],
  [nat_lit 15, nat_lit 28967074, nat_lit 68729700625, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657],
  [nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 137472376945, nat_lit 8177618386985, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145],
  [nat_lit 412319088657, nat_lit 15, nat_lit 137472376945, nat_lit 8177618386985, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15],
  [nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 137472376945, nat_lit 8177618386985],
  [nat_lit 412319088657, nat_lit 15, nat_lit 137472376945, nat_lit 24510498, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15],
  [nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 86900770, nat_lit 24510498],
  [nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 28967074, nat_lit 24510498, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306],
  [nat_lit 24510498, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 137472376945],
  [nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 137472376945, nat_lit 24510498, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 137472376945, nat_lit 24510498, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275],
  [nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514, nat_lit 68729700625, nat_lit 137441181777, nat_lit 15, nat_lit 15],
  [nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514, nat_lit 8177618386985, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275],
  [nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514, nat_lit 8177618386985, nat_lit 137441181777, nat_lit 15],
  [nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514, nat_lit 8177618386985, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466],
  [nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15, nat_lit 412319088657, nat_lit 15, nat_lit 24510514, nat_lit 8177618386985, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15],
  [nat_lit 412319088657, nat_lit 15, nat_lit 24510514, nat_lit 68748443809, nat_lit 137441181777, nat_lit 15, nat_lit 15, nat_lit 2228242, nat_lit 343601840145, nat_lit 4456466, nat_lit 15, nat_lit 2228306, nat_lit 15, nat_lit 15, nat_lit 275, nat_lit 15, nat_lit 15]]
theorem salez6L2C5_ok : levelOK 120120 17 salez6ListedT salez6Q false salez6L2C5P [] salez6L2C5G = true := by
  decide +kernel
noncomputable def salez6L2C5O : List Nat := [
  nat_lit 11449, nat_lit 251689, nat_lit 371809, nat_lit 612049, nat_lit 732169, nat_lit 972409, nat_lit 1452889, nat_lit 1573009, nat_lit 29929, nat_lit 510409, nat_lit 630529, nat_lit 1111009,
  nat_lit 1351249, nat_lit 1471369, nat_lit 1711609, nat_lit 1831729, nat_lit 168529, nat_lit 408769, nat_lit 528889, nat_lit 769129, nat_lit 889249, nat_lit 1129489, nat_lit 1609969, nat_lit 1730089,
  nat_lit 187009, nat_lit 667489, nat_lit 787609, nat_lit 1268089, nat_lit 1508329, nat_lit 1628449, nat_lit 1868689, nat_lit 1988809, nat_lit 196249, nat_lit 316369, nat_lit 796849, nat_lit 1037089,
  nat_lit 1157209, nat_lit 1397449, nat_lit 1517569, nat_lit 1757809, nat_lit 144169, nat_lit 624649, nat_lit 744769, nat_lit 1225249, nat_lit 1465489, nat_lit 1585609, nat_lit 1825849, nat_lit 1945969,
  nat_lit 153409, nat_lit 273529, nat_lit 754009, nat_lit 994249, nat_lit 1114369, nat_lit 1354609, nat_lit 1474729, nat_lit 1714969, nat_lit 51769, nat_lit 171889, nat_lit 412129, nat_lit 532249,
  nat_lit 772489, nat_lit 1252969, nat_lit 1373089, nat_lit 1853569, nat_lit 310489, nat_lit 430609, nat_lit 911089, nat_lit 1151329, nat_lit 1271449, nat_lit 1511689, nat_lit 1631809, nat_lit 1872049,
  nat_lit 208849, nat_lit 328969, nat_lit 569209, nat_lit 689329, nat_lit 929569, nat_lit 1410049, nat_lit 1530169, nat_lit 2010649, nat_lit 97969, nat_lit 218089, nat_lit 458329, nat_lit 938809,
  nat_lit 1058929, nat_lit 1539409, nat_lit 1779649, nat_lit 1899769, nat_lit 368449, nat_lit 608689, nat_lit 728809, nat_lit 969049, nat_lit 1089169, nat_lit 1329409, nat_lit 1809889, nat_lit 1930009,
  nat_lit 26569, nat_lit 146689, nat_lit 386929, nat_lit 867409, nat_lit 987529, nat_lit 1468009, nat_lit 1708249, nat_lit 1828369, nat_lit 45049, nat_lit 525529, nat_lit 765769, nat_lit 885889,
  nat_lit 1126129, nat_lit 1246249, nat_lit 1486489, nat_lit 1966969, nat_lit 54289, nat_lit 294529, nat_lit 414649, nat_lit 654889, nat_lit 775009, nat_lit 1015249, nat_lit 1495729, nat_lit 1615849,
  nat_lit 100489, nat_lit 340729, nat_lit 460849, nat_lit 701089, nat_lit 1181569, nat_lit 1301689, nat_lit 1782169, nat_lit 2022409, nat_lit 229849, nat_lit 710329, nat_lit 830449, nat_lit 1310929,
  nat_lit 1551169, nat_lit 1671289, nat_lit 1911529, nat_lit 2031649]
theorem salez6L2C5_open : opens 120120 salez6L2C5P salez6L2C5G = salez6L2C5O := by
  decide +kernel

