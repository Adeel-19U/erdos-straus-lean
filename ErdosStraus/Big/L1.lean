module

public import ErdosStraus.Big.Base

@[expose] public section

noncomputable def bigL2C6S : List Nat := [
  nat_lit 102601, nat_lit 28681, nat_lit 65641, nat_lit 19441, nat_lit 111841, nat_lit 74881, nat_lit 15577, nat_lit 52537, nat_lit 6337, nat_lit 98737, nat_lit 61777, nat_lit 89497,
  nat_lit 87817, nat_lit 50857, nat_lit 78577, nat_lit 4657, nat_lit 41617, nat_lit 115537, nat_lit 2137, nat_lit 48337, nat_lit 85297, nat_lit 39097, nat_lit 11377, nat_lit 94537,
  nat_lit 34897, nat_lit 81097]
noncomputable def bigL2C6P : List Nat := [
  8761, 18001, 36481, 54961, 73441, 82681, 529, 19009, 37489, 55969, 65209, 111409,
  1369, 10609, 56809, 66049, 84529, 103009, 2209, 11449, 29929, 48409, 66889, 76129,
  24049, 33289]
noncomputable def bigL2C6G : List (List Nat) := [
  [nat_lit 135348241, nat_lit 160, nat_lit 352, nat_lit 1543520361, nat_lit 112, nat_lit 753682, nat_lit 64, nat_lit 16, nat_lit 80, nat_lit 48, nat_lit 371, nat_lit 3691741207, nat_lit 30535663655, nat_lit 1543520281, nat_lit 1884210, nat_lit 96, nat_lit 1543536665, nat_lit 32, nat_lit 376850, nat_lit 1130514, nat_lit 144, nat_lit 128, nat_lit 1884194],
  [nat_lit 1543536665, nat_lit 160, nat_lit 376850, nat_lit 1130514, nat_lit 48, nat_lit 64, nat_lit 1884194, nat_lit 135348241, nat_lit 32, nat_lit 192, nat_lit 1543520361, nat_lit 80, nat_lit 753682, nat_lit 128, nat_lit 176, nat_lit 112, nat_lit 144, nat_lit 371, nat_lit 139870417, nat_lit 0, nat_lit 1543520281, nat_lit 1884210, nat_lit 96],
  [nat_lit 272, nat_lit 4898834, nat_lit 32, nat_lit 753682, nat_lit 208, nat_lit 256, nat_lit 192, nat_lit 224, nat_lit 371, nat_lit 1543520474, nat_lit 5652690, nat_lit 1543520281, nat_lit 1884210, nat_lit 16, nat_lit 68239777, nat_lit 240, nat_lit 376850, nat_lit 1130514, nat_lit 64, nat_lit 48, nat_lit 1884194, nat_lit 135348241, nat_lit 80],
  [nat_lit 3695886373, nat_lit 15, nat_lit 1543520281, nat_lit 1884210, nat_lit 192, nat_lit 1543536665, nat_lit 48, nat_lit 376850, nat_lit 1130514, nat_lit 240, nat_lit 224, nat_lit 1884194, nat_lit 135348241, nat_lit 256, nat_lit 80, nat_lit 1543520361, nat_lit 208, nat_lit 753682, nat_lit 16, nat_lit 64, nat_lit 176, nat_lit 32, nat_lit 371],
  [nat_lit 256, nat_lit 240, nat_lit 1884194, nat_lit 135348241, nat_lit 272, nat_lit 96, nat_lit 1543520361, nat_lit 224, nat_lit 753682, nat_lit 32, nat_lit 80, nat_lit 16, nat_lit 48, nat_lit 371, nat_lit 3691741207, nat_lit 2638034, nat_lit 1543520281, nat_lit 1884210, nat_lit 208, nat_lit 1543536665, nat_lit 64, nat_lit 376850, nat_lit 1130514],
  [nat_lit 1543520281, nat_lit 1884210, nat_lit 128, nat_lit 1543536665, nat_lit 64, nat_lit 376850, nat_lit 1130514, nat_lit 176, nat_lit 160, nat_lit 1884194, nat_lit 135348241, nat_lit 192, nat_lit 16, nat_lit 1543520361, nat_lit 144, nat_lit 753682, nat_lit 96, nat_lit 48, nat_lit 112, nat_lit 80, nat_lit 371, nat_lit 3691741207, nat_lit 30535663655],
  [nat_lit 371, nat_lit 53085373301, nat_lit 5838850469, nat_lit 1543520281, nat_lit 1543520313, nat_lit 192, nat_lit 13189138, nat_lit 48, nat_lit 376850, nat_lit 1130514, nat_lit 240, nat_lit 224, nat_lit 1543520297, nat_lit 135348241, nat_lit 256, nat_lit 80, nat_lit 1543520361, nat_lit 208, nat_lit 753682, nat_lit 16, nat_lit 64, nat_lit 176, nat_lit 32],
  [nat_lit 1130514, nat_lit 16, nat_lit 32, nat_lit 1543520297, nat_lit 135348241, nat_lit 336, nat_lit 160, nat_lit 4898834, nat_lit 48, nat_lit 753682, nat_lit 96, nat_lit 144, nat_lit 80, nat_lit 112, nat_lit 371, nat_lit 1543520474, nat_lit 1543536858, nat_lit 1543520281, nat_lit 1543520313, nat_lit 64, nat_lit 13189138, nat_lit 128, nat_lit 376850],
  [nat_lit 753682, nat_lit 48, nat_lit 320, nat_lit 64, nat_lit 32, nat_lit 371, nat_lit 479559857, nat_lit 5838850469, nat_lit 1543520281, nat_lit 1543520313, nat_lit 80, nat_lit 13189138, nat_lit 16, nat_lit 376850, nat_lit 1130514, nat_lit 128, nat_lit 112, nat_lit 1543520297, nat_lit 135348241, nat_lit 144, nat_lit 336, nat_lit 1543520361, nat_lit 96],
  [nat_lit 1543520313, nat_lit 96, nat_lit 13189138, nat_lit 32, nat_lit 376850, nat_lit 1130514, nat_lit 144, nat_lit 128, nat_lit 1543520297, nat_lit 135348241, nat_lit 160, nat_lit 352, nat_lit 1543520361, nat_lit 112, nat_lit 753682, nat_lit 64, nat_lit 16, nat_lit 80, nat_lit 48, nat_lit 371, nat_lit 53085373301, nat_lit 2638034, nat_lit 1543520281],
  [nat_lit 256, nat_lit 192, nat_lit 224, nat_lit 371, nat_lit 53085373301, nat_lit 5838850469, nat_lit 1543520281, nat_lit 1543520313, nat_lit 16, nat_lit 13189138, nat_lit 240, nat_lit 376850, nat_lit 1130514, nat_lit 64, nat_lit 48, nat_lit 1543520297, nat_lit 135348241, nat_lit 80, nat_lit 272, nat_lit 1543520361, nat_lit 32, nat_lit 753682, nat_lit 208],
  [nat_lit 376850, nat_lit 1130514, nat_lit 32, nat_lit 16, nat_lit 1543520297, nat_lit 135348241, nat_lit 48, nat_lit 240, nat_lit 1543520361, nat_lit 128, nat_lit 753682, nat_lit 176, nat_lit 224, nat_lit 160, nat_lit 192, nat_lit 371, nat_lit 53085373301, nat_lit 5838850469, nat_lit 1543520281, nat_lit 1543520313, nat_lit 144, nat_lit 13189138, nat_lit 208],
  [nat_lit 128, nat_lit 320, nat_lit 423378961, nat_lit 80, nat_lit 753682, nat_lit 32, nat_lit 304, nat_lit 48, nat_lit 16, nat_lit 371, nat_lit 3691741207, nat_lit 2638034, nat_lit 1543520281, nat_lit 1543520313, nat_lit 64, nat_lit 13189138, nat_lit 288, nat_lit 376850, nat_lit 1130514, nat_lit 112, nat_lit 96, nat_lit 8290322, nat_lit 135348241],
  [nat_lit 208, nat_lit 376850, nat_lit 1130514, nat_lit 32, nat_lit 16, nat_lit 8290322, nat_lit 135348241, nat_lit 48, nat_lit 240, nat_lit 423378961, nat_lit 128, nat_lit 753682, nat_lit 176, nat_lit 224, nat_lit 160, nat_lit 192, nat_lit 371, nat_lit 3691741207, nat_lit 30534910006, nat_lit 1543520281, nat_lit 1543520313, nat_lit 144, nat_lit 13189138],
  [nat_lit 753682, nat_lit 144, nat_lit 192, nat_lit 128, nat_lit 160, nat_lit 371, nat_lit 3691741207, nat_lit 30535663655, nat_lit 1543520281, nat_lit 1543520313, nat_lit 112, nat_lit 13189138, nat_lit 176, nat_lit 376850, nat_lit 1130514, nat_lit 64, nat_lit 80, nat_lit 8290322, nat_lit 135348241, nat_lit 16, nat_lit 208, nat_lit 423378961, nat_lit 96],
  [nat_lit 192, nat_lit 8290322, nat_lit 135348241, nat_lit 224, nat_lit 48, nat_lit 423378961, nat_lit 176, nat_lit 753682, nat_lit 128, nat_lit 32, nat_lit 144, nat_lit 112, nat_lit 371, nat_lit 3691741207, nat_lit 0, nat_lit 1543520281, nat_lit 1543520313, nat_lit 160, nat_lit 13189138, nat_lit 16, nat_lit 376850, nat_lit 1130514, nat_lit 208],
  [nat_lit 112, nat_lit 48, nat_lit 80, nat_lit 371, nat_lit 1543520474, nat_lit 1543536858, nat_lit 1543520281, nat_lit 1543520313, nat_lit 32, nat_lit 13189138, nat_lit 96, nat_lit 376850, nat_lit 1130514, nat_lit 288, nat_lit 272, nat_lit 8290322, nat_lit 135348241, nat_lit 304, nat_lit 128, nat_lit 4898834, nat_lit 16, nat_lit 753682, nat_lit 64],
  [nat_lit 13189138, nat_lit 256, nat_lit 376850, nat_lit 1130514, nat_lit 80, nat_lit 64, nat_lit 8290322, nat_lit 135348241, nat_lit 96, nat_lit 288, nat_lit 423378961, nat_lit 48, nat_lit 753682, nat_lit 224, nat_lit 272, nat_lit 16, nat_lit 240, nat_lit 371, nat_lit 3695886373, nat_lit 30535663642, nat_lit 1543520281, nat_lit 1543520313, nat_lit 32],
  [nat_lit 96, nat_lit 13189138, nat_lit 32, nat_lit 376850, nat_lit 1130514, nat_lit 144, nat_lit 128, nat_lit 1543520297, nat_lit 135348241, nat_lit 160, nat_lit 352, nat_lit 1543520361, nat_lit 112, nat_lit 753682, nat_lit 64, nat_lit 16, nat_lit 80, nat_lit 48, nat_lit 371, nat_lit 3691741206, nat_lit 30535663655, nat_lit 20725778, nat_lit 880705553],
  [nat_lit 96, nat_lit 128, nat_lit 371, nat_lit 3691741206, nat_lit 0, nat_lit 20725778, nat_lit 880705553, nat_lit 80, nat_lit 13189138, nat_lit 144, nat_lit 376850, nat_lit 1130514, nat_lit 32, nat_lit 48, nat_lit 1543520297, nat_lit 135348241, nat_lit 16, nat_lit 176, nat_lit 1543520361, nat_lit 64, nat_lit 753682, nat_lit 112, nat_lit 160],
  [nat_lit 224, nat_lit 376850, nat_lit 1130514, nat_lit 48, nat_lit 32, nat_lit 1543520297, nat_lit 135348241, nat_lit 64, nat_lit 256, nat_lit 4898834, nat_lit 16, nat_lit 753682, nat_lit 192, nat_lit 240, nat_lit 176, nat_lit 208, nat_lit 371, nat_lit 1543520474, nat_lit 1543536858, nat_lit 20725778, nat_lit 880705553, nat_lit 160, nat_lit 13189138],
  [nat_lit 1543520361, nat_lit 192, nat_lit 753682, nat_lit 144, nat_lit 48, nat_lit 160, nat_lit 16, nat_lit 371, nat_lit 3695886373, nat_lit 30535663642, nat_lit 20725778, nat_lit 880705553, nat_lit 176, nat_lit 13189138, nat_lit 32, nat_lit 376850, nat_lit 1130514, nat_lit 224, nat_lit 208, nat_lit 1543520297, nat_lit 135348241, nat_lit 240, nat_lit 64],
  [nat_lit 2638034, nat_lit 20725778, nat_lit 880705553, nat_lit 208, nat_lit 13189138, nat_lit 64, nat_lit 376850, nat_lit 1130514, nat_lit 256, nat_lit 240, nat_lit 1543520297, nat_lit 135348241, nat_lit 272, nat_lit 96, nat_lit 1543520361, nat_lit 224, nat_lit 753682, nat_lit 32, nat_lit 80, nat_lit 16, nat_lit 48, nat_lit 371, nat_lit 3691741206],
  [nat_lit 753682, nat_lit 80, nat_lit 32, nat_lit 96, nat_lit 64, nat_lit 371, nat_lit 3691741206, nat_lit 30534910006, nat_lit 20725778, nat_lit 880705553, nat_lit 112, nat_lit 13189138, nat_lit 48, nat_lit 376850, nat_lit 1130514, nat_lit 160, nat_lit 144, nat_lit 1543520297, nat_lit 135348241, nat_lit 176, nat_lit 16, nat_lit 1543520361, nat_lit 128],
  [nat_lit 69748449, nat_lit 30535663655, nat_lit 1543520281, nat_lit 1543520313, nat_lit 192, nat_lit 13189138, nat_lit 48, nat_lit 376850, nat_lit 1130514, nat_lit 240, nat_lit 224, nat_lit 29016098, nat_lit 135348241, nat_lit 256, nat_lit 80, nat_lit 1543520361, nat_lit 208, nat_lit 753682, nat_lit 16, nat_lit 64, nat_lit 176, nat_lit 32, nat_lit 371],
  [nat_lit 32, nat_lit 753682, nat_lit 208, nat_lit 256, nat_lit 192, nat_lit 224, nat_lit 371, nat_lit 69748449, nat_lit 0, nat_lit 1543520281, nat_lit 1543520313, nat_lit 16, nat_lit 13189138, nat_lit 240, nat_lit 376850, nat_lit 1130514, nat_lit 64, nat_lit 48, nat_lit 29016098, nat_lit 135348241, nat_lit 80, nat_lit 272, nat_lit 1543520361]]
theorem bigL2C6_ok : levelOK 120120 23 bigListedT bigQ true bigL2C6P bigL2C6S bigL2C6G = true := by
  decide +kernel
noncomputable def bigL2C6O : List Nat := [
  nat_lit 175081]
theorem bigL2C6_open : opens 120120 bigL2C6P bigL2C6G = bigL2C6O := by
  decide +kernel

noncomputable def bigL2C7S : List Nat := [
  nat_lit 118057, nat_lit 71857, nat_lit 44137, nat_lit 7177, nat_lit 8857, nat_lit 82777, nat_lit 55057, nat_lit 18097, nat_lit 45817, nat_lit 92017]
noncomputable def bigL2C7P : List Nat := [
  51769, 70249, 88729, 97969, 8089, 26569, 45049, 54289, 100489, 109729]
noncomputable def bigL2C7G : List (List Nat) := [
  [nat_lit 1543520281, nat_lit 1543520313, nat_lit 96, nat_lit 13189138, nat_lit 32, nat_lit 376850, nat_lit 1130514, nat_lit 144, nat_lit 128, nat_lit 29016098, nat_lit 135348241, nat_lit 160, nat_lit 352, nat_lit 4898834, nat_lit 112, nat_lit 753682, nat_lit 64, nat_lit 16, nat_lit 80, nat_lit 48, nat_lit 371, nat_lit 69748449, nat_lit 1543536858],
  [nat_lit 29016098, nat_lit 135348241, nat_lit 336, nat_lit 160, nat_lit 1543520361, nat_lit 48, nat_lit 753682, nat_lit 96, nat_lit 144, nat_lit 80, nat_lit 112, nat_lit 371, nat_lit 69748449, nat_lit 30535663642, nat_lit 1543520281, nat_lit 1543520313, nat_lit 64, nat_lit 13189138, nat_lit 128, nat_lit 376850, nat_lit 1130514, nat_lit 16, nat_lit 32],
  [nat_lit 112, nat_lit 144, nat_lit 371, nat_lit 69748449, nat_lit 2638034, nat_lit 1543520281, nat_lit 1543520313, nat_lit 96, nat_lit 13189138, nat_lit 160, nat_lit 376850, nat_lit 1130514, nat_lit 48, nat_lit 64, nat_lit 29016098, nat_lit 135348241, nat_lit 32, nat_lit 192, nat_lit 1543520361, nat_lit 80, nat_lit 753682, nat_lit 128, nat_lit 176],
  [nat_lit 288, nat_lit 112, nat_lit 1543520361, nat_lit 240, nat_lit 753682, nat_lit 48, nat_lit 96, nat_lit 32, nat_lit 64, nat_lit 371, nat_lit 69748449, nat_lit 30534910006, nat_lit 1543520281, nat_lit 1543520313, nat_lit 16, nat_lit 13189138, nat_lit 80, nat_lit 376850, nat_lit 1130514, nat_lit 272, nat_lit 256, nat_lit 29016098, nat_lit 135348241],
  [nat_lit 176, nat_lit 1543520297, nat_lit 135348241, nat_lit 208, nat_lit 32, nat_lit 4898834, nat_lit 160, nat_lit 753682, nat_lit 112, nat_lit 16, nat_lit 128, nat_lit 96, nat_lit 371, nat_lit 1543520474, nat_lit 1543536858, nat_lit 1543520281, nat_lit 1543520313, nat_lit 144, nat_lit 13189138, nat_lit 80, nat_lit 376850, nat_lit 1130514, nat_lit 192],
  [nat_lit 176, nat_lit 112, nat_lit 144, nat_lit 371, nat_lit 3695886373, nat_lit 30535663642, nat_lit 1543520281, nat_lit 1543520313, nat_lit 96, nat_lit 13189138, nat_lit 160, nat_lit 376850, nat_lit 1130514, nat_lit 48, nat_lit 64, nat_lit 1543520297, nat_lit 135348241, nat_lit 32, nat_lit 192, nat_lit 1543520361, nat_lit 80, nat_lit 753682, nat_lit 128],
  [nat_lit 13189138, nat_lit 192, nat_lit 376850, nat_lit 1130514, nat_lit 16, nat_lit 96, nat_lit 1543520297, nat_lit 135348241, nat_lit 32, nat_lit 224, nat_lit 1543520361, nat_lit 112, nat_lit 753682, nat_lit 160, nat_lit 208, nat_lit 144, nat_lit 176, nat_lit 371, nat_lit 0, nat_lit 2638034, nat_lit 1543520281, nat_lit 1543520313, nat_lit 128],
  [nat_lit 96, nat_lit 371, nat_lit 0, nat_lit 30534910006, nat_lit 1543520281, nat_lit 1543520313, nat_lit 48, nat_lit 13189138, nat_lit 112, nat_lit 376850, nat_lit 1130514, nat_lit 304, nat_lit 16, nat_lit 1543520297, nat_lit 135348241, nat_lit 320, nat_lit 144, nat_lit 1543520361, nat_lit 32, nat_lit 753682, nat_lit 80, nat_lit 128, nat_lit 64],
  [nat_lit 272, nat_lit 256, nat_lit 1543520297, nat_lit 135348241, nat_lit 288, nat_lit 112, nat_lit 1543520361, nat_lit 240, nat_lit 753682, nat_lit 48, nat_lit 96, nat_lit 32, nat_lit 64, nat_lit 371, nat_lit 0, nat_lit 30535663655, nat_lit 1543520281, nat_lit 1543520313, nat_lit 16, nat_lit 13189138, nat_lit 80, nat_lit 376850, nat_lit 1130514],
  [nat_lit 1543520281, nat_lit 1543520313, nat_lit 48, nat_lit 13189138, nat_lit 272, nat_lit 376850, nat_lit 1130514, nat_lit 96, nat_lit 80, nat_lit 1543520297, nat_lit 135348241, nat_lit 112, nat_lit 304, nat_lit 1543520361, nat_lit 64, nat_lit 753682, nat_lit 16, nat_lit 288, nat_lit 32, nat_lit 256, nat_lit 371, nat_lit 0, nat_lit 15]]
theorem bigL2C7_ok : levelOK 120120 23 bigListedT bigQ true bigL2C7P bigL2C7S bigL2C7G = true := by
  decide +kernel
noncomputable def bigL2C7O : List Nat := [
  nat_lit 2752369]
theorem bigL2C7_open : opens 120120 bigL2C7P bigL2C7G = bigL2C7O := by
  decide +kernel

noncomputable def bigSC0P : List Nat := [
  2614921, 1432201, 1359121, 103321, 510721, 871081, 991201, 1711921, 658561, 1979881, 2460361, 233521,
  1554841, 2035321, 77281, 317521, 798001, 1158361, 1278481, 1758961, 1879081, 2119321, 605641, 2363761,
  90721, 451081, 811441, 1412041, 1532161, 1892521, 2252881, 2493121, 1969081, 786361, 2220241, 964441,
  2471401, 1160161, 1520521, 1640641, 2001001, 2601601, 2721721, 688921, 2010241, 2490721, 1811209, 1598689,
  323569, 1173649, 2081689, 169009, 1675969, 1238449, 2088529, 813409, 1663489, 1682041, 2184361, 1179721,
  248161, 175081, 2752369]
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
  [nat_lit 203964481, nat_lit 70877329, nat_lit 203964481, nat_lit 116097169, nat_lit 203964481, nat_lit 289844326597],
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
  [nat_lit 1543520330, nat_lit 116097169, nat_lit 70877329, nat_lit 289844326597, nat_lit 116097169, nat_lit 70877329],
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
  [nat_lit 18186882501, nat_lit 203964481],
  [nat_lit 1813430552, nat_lit 557074, nat_lit 12812306, nat_lit 134496337, nat_lit 26239598810, nat_lit 26239746166, nat_lit 26240827482, nat_lit 278610, nat_lit 402931729, nat_lit 26239648102, nat_lit 203277025, nat_lit 26241368086, nat_lit 278546, nat_lit 26239778854, nat_lit 1491218, nat_lit 336101393, nat_lit 275],
  [nat_lit 13891567833, nat_lit 456541991733, nat_lit 1543520406],
  [nat_lit 13891567833, nat_lit 456541991733, nat_lit 1543520406],
  [nat_lit 1102666124741, nat_lit 1543536682],
  [nat_lit 1102666124741, nat_lit 1543536682],
  [nat_lit 1102666124741, nat_lit 1543536682],
  [nat_lit 1102666124741, nat_lit 1543536682],
  [nat_lit 116097169, nat_lit 70877329, nat_lit 1543520330, nat_lit 116097169, nat_lit 70877329, nat_lit 289844326597],
  [nat_lit 70877329, nat_lit 289844326597, nat_lit 116097169, nat_lit 70877329, nat_lit 1543520330, nat_lit 116097169],
  [nat_lit 1543520330, nat_lit 116097169, nat_lit 70877329, nat_lit 289844326597, nat_lit 116097169, nat_lit 70877329],
  [nat_lit 3768466, nat_lit 48988306, nat_lit 2609126666437, nat_lit 3768466, nat_lit 48988306, nat_lit 1543536682],
  [nat_lit 1543520330, nat_lit 72159921],
  [nat_lit 18186882501, nat_lit 1543520330]]
theorem bigSC0_ok : splitOK 2762760 bigQ bigSC0P bigSC0G = true := by
  decide +kernel

