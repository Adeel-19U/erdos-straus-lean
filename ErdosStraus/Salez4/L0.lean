module

public import ErdosStraus.Salez4.Base

@[expose] public section

noncomputable def salez4SC0P : List Nat := [
  77281, 90721, 79081]
noncomputable def salez4SC0G : List (List Nat) := [
  [nat_lit 46139546, nat_lit 4419729, nat_lit 5398116393],
  [nat_lit 4300977, nat_lit 163581994],
  [nat_lit 26770, nat_lit 264245462, nat_lit 264294422]]
theorem salez4SC0_ok : splitOK 120120 salez4Q salez4SC0P salez4SC0G = true := by
  decide +kernel

theorem salez4SC0_cov2 : Covers 120120 120120 (fun _ => True)
    salez4SC0P
    ([] : List Nat) :=
  (splitOK_covers (by decide) salez4SC0_ok)

