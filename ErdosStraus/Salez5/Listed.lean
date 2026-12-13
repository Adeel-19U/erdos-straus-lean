module

public import ErdosStraus.Salez5.Base

@[expose] public section

theorem salez5ListedT_toList : salez5ListedT.toList = salez5Listed := by
  decide +kernel
