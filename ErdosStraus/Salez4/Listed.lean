module

public import ErdosStraus.Salez4.Base

@[expose] public section

theorem salez4ListedT_toList : salez4ListedT.toList = salez4Listed := by
  decide +kernel
