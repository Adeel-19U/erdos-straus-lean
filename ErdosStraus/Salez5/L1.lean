module

public import ErdosStraus.Salez5.Base

@[expose] public section

noncomputable def salez5SC0P : List Nat := [
  1073521, 1204561, 557761, 798001, 918121, 1518721, 1999201, 90721, 330961, 571201, 691321, 1171801,
  1412041, 1532161, 1892521, 799801, 1040041, 621121]
noncomputable def salez5SC0G : List (List Nat) := [
  [nat_lit 17112765126, nat_lit 2617253930],
  [nat_lit 155666, nat_lit 336011281, nat_lit 1275121687, nat_lit 1089746, nat_lit 1275089114, nat_lit 437487743253, nat_lit 26776506410, nat_lit 1275121687, nat_lit 156178, nat_lit 16575897786, nat_lit 1275072726, nat_lit 77858, nat_lit 77874, nat_lit 1275089110, nat_lit 307, nat_lit 466962, nat_lit 856178, nat_lit 1275121751, nat_lit 26776457770],
  [nat_lit 67559569, nat_lit 738201754, nat_lit 86369202217],
  [nat_lit 738201754, nat_lit 86369202217, nat_lit 67559569],
  [nat_lit 67559569, nat_lit 738201754, nat_lit 86369202217],
  [nat_lit 738201754, nat_lit 86369202217, nat_lit 67559569],
  [nat_lit 67559569, nat_lit 738201754, nat_lit 86369202217],
  [nat_lit 67322033, nat_lit 2617253930],
  [nat_lit 67322033, nat_lit 2617253930],
  [nat_lit 67322033, nat_lit 2617253930],
  [nat_lit 2617253930, nat_lit 67322033],
  [nat_lit 2617253930, nat_lit 67322033],
  [nat_lit 2617253930, nat_lit 67322033],
  [nat_lit 67322033, nat_lit 2617253930],
  [nat_lit 2617253930, nat_lit 67322033],
  [nat_lit 53394, nat_lit 4227964950, nat_lit 4227866838],
  [nat_lit 4227964950, nat_lit 4227866838, nat_lit 53394],
  [nat_lit 1812795413, nat_lit 1275121751, nat_lit 2348814646, nat_lit 155666, nat_lit 336011281, nat_lit 1275121687, nat_lit 1275121686, nat_lit 1144119313, nat_lit 437487743253, nat_lit 26776457305, nat_lit 1275121687, nat_lit 156178, nat_lit 16575897786, nat_lit 1275072726, nat_lit 77858, nat_lit 77874, nat_lit 1275089110, nat_lit 307, nat_lit 466962]]
theorem salez5SC0_ok : splitOK 2042040 salez5Q salez5SC0P salez5SC0G = true := by
  decide +kernel

