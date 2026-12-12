module

public import ErdosStraus.Salez7.Base

@[expose] public section

def salez7SC16P : List Nat := [
  469538689, 102091609, 336926209]
def salez7SC16G : List (List Nat) := [
  [4986836247905221, 12644384243754],
  [12644384243754, 4986836247905221],
  [113799453999145, 434856963342485, 3469508959536741]]
theorem salez7SC16_ok : splitOK 892371480 salez7Q salez7SC16P salez7SC16G = true := by
  decide +kernel

