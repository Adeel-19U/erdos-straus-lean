module

public import ErdosStraus.Big.Base

@[expose] public section

noncomputable def bigSC0P : List Nat := [
  2614921, 1432201, 1359121, 103321, 510721, 871081, 991201, 1711921, 658561, 1979881, 2460361, 233521,
  1554841, 2035321, 77281, 317521, 798001, 1158361, 1278481, 1758961, 1879081, 2119321, 605641]
noncomputable def bigSC0G : List (List Nat) := [
  [nat_lit 203964481, nat_lit 289844326597, nat_lit 203964481, nat_lit 70877329, nat_lit 203964481, nat_lit 116097169],
  [nat_lit 2637890, nat_lit 48988306, nat_lit 2637890, nat_lit 3768466, nat_lit 2637890, nat_lit 2609126666437],
  [nat_lit 116097169, nat_lit 203964481, nat_lit 289844326597, nat_lit 203964481, nat_lit 70877329, nat_lit 203964481],
  [nat_lit 203964481, nat_lit 116097169, nat_lit 203964481, nat_lit 289844326597, nat_lit 203964481, nat_lit 70877329],
  [nat_lit 15502426533, nat_lit 336101393, nat_lit 275, nat_lit 753938, nat_lit 557074, nat_lit 7986495511, nat_lit 7986004009, nat_lit 62747213977, nat_lit 3692937238, nat_lit 1177293866069, nat_lit 7986004057, nat_lit 402931729, nat_lit 62746804649, nat_lit 7986495514, nat_lit 7986004150, nat_lit 278546, nat_lit 7986495511],
  [nat_lit 1802386, nat_lit 86369484921, nat_lit 13891551414],
  [nat_lit 6643859834, nat_lit 1802386, nat_lit 86369484921],
  [nat_lit 13891715114, nat_lit 1802386, nat_lit 86369484921],
  [nat_lit 134430865, nat_lit 1802386, nat_lit 13891715098],
  [nat_lit 1802386, nat_lit 13891715095, nat_lit 134430865],
  [nat_lit 134430865, nat_lit 1802386, nat_lit 13891715095],
  [nat_lit 213138, nat_lit 13891715098, nat_lit 4228284442],
  [nat_lit 13891715095, nat_lit 4228284442, nat_lit 213138],
  [nat_lit 213138, nat_lit 13891715095, nat_lit 1543520406],
  [nat_lit 738214042, nat_lit 86369484841, nat_lit 68911249],
  [nat_lit 86369484841, nat_lit 68911249, nat_lit 738214042],
  [nat_lit 738214042, nat_lit 86369484841, nat_lit 68911249],
  [nat_lit 738214042, nat_lit 86369484841, nat_lit 68911249],
  [nat_lit 68911249, nat_lit 738214042, nat_lit 86369484841],
  [nat_lit 86369484841, nat_lit 68911249, nat_lit 738214042],
  [nat_lit 738214042, nat_lit 86369484841, nat_lit 68911249],
  [nat_lit 86369484841, nat_lit 68911249, nat_lit 738214042],
  [nat_lit 203964481, nat_lit 70877329, nat_lit 203964481, nat_lit 116097169, nat_lit 203964481, nat_lit 289844326597]]
theorem bigSC0_ok : splitOK 2762760 bigQ bigSC0P bigSC0G = true := by
  decide +kernel

theorem bigSC0_cov3 : Covers 2762760 2762760 (fun _ => True)
    bigSC0P
    ([] : List Nat) :=
  (splitOK_covers (by decide) bigSC0_ok)

noncomputable def bigSC1P : List Nat := [
  2363761, 90721, 451081, 811441, 1412041, 1532161, 1892521, 2252881, 2493121, 1969081, 786361, 2220241,
  964441]
noncomputable def bigSC1G : List (List Nat) := [
  [nat_lit 289844326597, nat_lit 203964481, nat_lit 70877329, nat_lit 203964481, nat_lit 116097169, nat_lit 203964481],
  [nat_lit 67961009, nat_lit 2617278506],
  [nat_lit 203964481, nat_lit 67961009],
  [nat_lit 67961009, nat_lit 2617278506],
  [nat_lit 86704305, nat_lit 67961009],
  [nat_lit 67961009, nat_lit 2617278506],
  [nat_lit 2617278506, nat_lit 67961009],
  [nat_lit 67961009, nat_lit 2617278506],
  [nat_lit 67961009, nat_lit 2617278506],
  [nat_lit 70877329, nat_lit 289844326597, nat_lit 116097169, nat_lit 70877329, nat_lit 1543520330, nat_lit 116097169],
  [nat_lit 3768466, nat_lit 48988306, nat_lit 1543536682, nat_lit 3768466, nat_lit 48988306, nat_lit 2609126666437],
  [nat_lit 116097169, nat_lit 70877329, nat_lit 289844326597, nat_lit 116097169, nat_lit 70877329, nat_lit 1543520330],
  [nat_lit 1543520330, nat_lit 116097169, nat_lit 70877329, nat_lit 289844326597, nat_lit 116097169, nat_lit 70877329]]
theorem bigSC1_ok : splitOK 2762760 bigQ bigSC1P bigSC1G = true := by
  decide +kernel

theorem bigSC1_cov3 : Covers 2762760 2762760 (fun _ => True)
    bigSC1P
    ([] : List Nat) :=
  (splitOK_covers (by decide) bigSC1_ok)

noncomputable def bigSC2P : List Nat := [
  2471401, 1160161, 1520521, 1640641, 2001001, 2601601, 2721721, 688921, 2010241, 2490721, 1811209, 1598689,
  323569, 1173649]
noncomputable def bigSC2G : List (List Nat) := [
  [nat_lit 1543520330, nat_lit 116097169, nat_lit 70877329, nat_lit 289844326597, nat_lit 116097169, nat_lit 70877329],
  [nat_lit 213138, nat_lit 4228284438, nat_lit 4227891414],
  [nat_lit 213138, nat_lit 4228284438, nat_lit 3768466],
  [nat_lit 1543520406, nat_lit 213138, nat_lit 4228284438],
  [nat_lit 4227891414, nat_lit 213138, nat_lit 4228284438],
  [nat_lit 213138, nat_lit 4228284438, nat_lit 4227891414],
  [nat_lit 4227891414, nat_lit 213138, nat_lit 4228284438],
  [nat_lit 1802386, nat_lit 13891715098, nat_lit 13891551414],
  [nat_lit 9597698118, nat_lit 3691003978],
  [nat_lit 1802386, nat_lit 13891715095, nat_lit 1543520406],
  [nat_lit 203964481, nat_lit 18186882501],
  [nat_lit 18186882501, nat_lit 203964481],
  [nat_lit 18186882501, nat_lit 203964481],
  [nat_lit 18186882501, nat_lit 203964481]]
theorem bigSC2_ok : splitOK 2762760 bigQ bigSC2P bigSC2G = true := by
  decide +kernel

theorem bigSC2_cov3 : Covers 2762760 2762760 (fun _ => True)
    bigSC2P
    ([] : List Nat) :=
  (splitOK_covers (by decide) bigSC2_ok)

noncomputable def bigSC3P : List Nat := [
  2081689, 169009, 1675969, 1238449, 2088529]
noncomputable def bigSC3G : List (List Nat) := [
  [nat_lit 1813430552, nat_lit 557074, nat_lit 12812306, nat_lit 134496337, nat_lit 26239598810, nat_lit 26239746166, nat_lit 26240827482, nat_lit 278610, nat_lit 402931729, nat_lit 26239648102, nat_lit 203277025, nat_lit 26241368086, nat_lit 278546, nat_lit 26239778854, nat_lit 1491218, nat_lit 336101393, nat_lit 275],
  [nat_lit 13891567833, nat_lit 456541991733, nat_lit 1543520406],
  [nat_lit 13891567833, nat_lit 456541991733, nat_lit 1543520406],
  [nat_lit 1102666124741, nat_lit 1543536682],
  [nat_lit 1102666124741, nat_lit 1543536682]]
theorem bigSC3_ok : splitOK 2762760 bigQ bigSC3P bigSC3G = true := by
  decide +kernel

theorem bigSC3_cov3 : Covers 2762760 2762760 (fun _ => True)
    bigSC3P
    ([] : List Nat) :=
  (splitOK_covers (by decide) bigSC3_ok)

noncomputable def bigSC4P : List Nat := [
  813409, 1663489]
noncomputable def bigSC4G : List (List Nat) := [
  [nat_lit 1102666124741, nat_lit 1543536682],
  [nat_lit 1102666124741, nat_lit 1543536682]]
theorem bigSC4_ok : splitOK 2762760 bigQ bigSC4P bigSC4G = true := by
  decide +kernel

theorem bigSC4_cov3 : Covers 2762760 2762760 (fun _ => True)
    bigSC4P
    ([] : List Nat) :=
  (splitOK_covers (by decide) bigSC4_ok)

noncomputable def bigSC5P : List Nat := [
  1682041, 2184361, 1179721, 248161]
noncomputable def bigSC5G : List (List Nat) := [
  [nat_lit 116097169, nat_lit 70877329, nat_lit 1543520330, nat_lit 116097169, nat_lit 70877329, nat_lit 289844326597],
  [nat_lit 70877329, nat_lit 289844326597, nat_lit 116097169, nat_lit 70877329, nat_lit 1543520330, nat_lit 116097169],
  [nat_lit 1543520330, nat_lit 116097169, nat_lit 70877329, nat_lit 289844326597, nat_lit 116097169, nat_lit 70877329],
  [nat_lit 3768466, nat_lit 48988306, nat_lit 2609126666437, nat_lit 3768466, nat_lit 48988306, nat_lit 1543536682]]
theorem bigSC5_ok : splitOK 2762760 bigQ bigSC5P bigSC5G = true := by
  decide +kernel

theorem bigSC5_cov3 : Covers 2762760 2762760 (fun _ => True)
    bigSC5P
    ([] : List Nat) :=
  (splitOK_covers (by decide) bigSC5_ok)

noncomputable def bigSC6P : List Nat := [
  175081]
noncomputable def bigSC6G : List (List Nat) := [
  [nat_lit 1543520330, nat_lit 72159921]]
theorem bigSC6_ok : splitOK 2762760 bigQ bigSC6P bigSC6G = true := by
  decide +kernel

theorem bigSC6_cov3 : Covers 2762760 2762760 (fun _ => True)
    bigSC6P
    ([] : List Nat) :=
  (splitOK_covers (by decide) bigSC6_ok)

noncomputable def bigSC7P : List Nat := [
  2752369]
noncomputable def bigSC7G : List (List Nat) := [
  [nat_lit 18186882501, nat_lit 1543520330]]
theorem bigSC7_ok : splitOK 2762760 bigQ bigSC7P bigSC7G = true := by
  decide +kernel

theorem bigSC7_cov3 : Covers 2762760 2762760 (fun _ => True)
    bigSC7P
    ([] : List Nat) :=
  (splitOK_covers (by decide) bigSC7_ok)

