module

public import ErdosStraus.Big.Base

@[expose] public section

theorem bigListedT_toList : bigListedT.toList = bigListed := by
  decide +kernel
