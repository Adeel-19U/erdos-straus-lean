module

public import ErdosStraus.Salez7.Base

@[expose] public section

theorem salez7ListedT_toList : salez7ListedT.toList = salez7Listed := by
  decide +kernel
