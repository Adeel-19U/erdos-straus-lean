module

public import ErdosStraus.Salez6.Base

@[expose] public section

theorem salez6ListedT_toList : salez6ListedT.toList = salez6Listed := by
  decide +kernel
