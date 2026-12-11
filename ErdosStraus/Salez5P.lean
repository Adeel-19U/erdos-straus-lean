module

public import ErdosStraus.Salez5P.Part0
public import ErdosStraus.Salez5P.Part1
public import ErdosStraus.IonascuWilson

@[expose] public section

/-! Packed cover mod 2,042,040 (test). -/

theorem salez5p_cover (i t : Nat) (hi : i = t / 100) (ht : t < 2431) (e : Nat) (he : e ∈ EXC) :
    ∃ w, entryOK2 2042040 salez5pExtra salez5pDivs (840 * t + e) w = true := by
  if h2 : i < 12 then
    if h4 : i < 6 then
      if h6 : i < 3 then
        if h8 : i < 1 then
          obtain rfl : i = 0 := by omega
          have := chunkOK2_sound salez5pChunk0_ok (t - 0) (by omega) e he
          rwa [show 0 + (t - 0) = t by omega] at this
        else
          if h10 : i < 2 then
            obtain rfl : i = 1 := by omega
            have := chunkOK2_sound salez5pChunk1_ok (t - 100) (by omega) e he
            rwa [show 100 + (t - 100) = t by omega] at this
          else
            obtain rfl : i = 2 := by omega
            have := chunkOK2_sound salez5pChunk2_ok (t - 200) (by omega) e he
            rwa [show 200 + (t - 200) = t by omega] at this
      else
        if h8 : i < 4 then
          obtain rfl : i = 3 := by omega
          have := chunkOK2_sound salez5pChunk3_ok (t - 300) (by omega) e he
          rwa [show 300 + (t - 300) = t by omega] at this
        else
          if h10 : i < 5 then
            obtain rfl : i = 4 := by omega
            have := chunkOK2_sound salez5pChunk4_ok (t - 400) (by omega) e he
            rwa [show 400 + (t - 400) = t by omega] at this
          else
            obtain rfl : i = 5 := by omega
            have := chunkOK2_sound salez5pChunk5_ok (t - 500) (by omega) e he
            rwa [show 500 + (t - 500) = t by omega] at this
    else
      if h6 : i < 9 then
        if h8 : i < 7 then
          obtain rfl : i = 6 := by omega
          have := chunkOK2_sound salez5pChunk6_ok (t - 600) (by omega) e he
          rwa [show 600 + (t - 600) = t by omega] at this
        else
          if h10 : i < 8 then
            obtain rfl : i = 7 := by omega
            have := chunkOK2_sound salez5pChunk7_ok (t - 700) (by omega) e he
            rwa [show 700 + (t - 700) = t by omega] at this
          else
            obtain rfl : i = 8 := by omega
            have := chunkOK2_sound salez5pChunk8_ok (t - 800) (by omega) e he
            rwa [show 800 + (t - 800) = t by omega] at this
      else
        if h8 : i < 10 then
          obtain rfl : i = 9 := by omega
          have := chunkOK2_sound salez5pChunk9_ok (t - 900) (by omega) e he
          rwa [show 900 + (t - 900) = t by omega] at this
        else
          if h10 : i < 11 then
            obtain rfl : i = 10 := by omega
            have := chunkOK2_sound salez5pChunk10_ok (t - 1000) (by omega) e he
            rwa [show 1000 + (t - 1000) = t by omega] at this
          else
            obtain rfl : i = 11 := by omega
            have := chunkOK2_sound salez5pChunk11_ok (t - 1100) (by omega) e he
            rwa [show 1100 + (t - 1100) = t by omega] at this
  else
    if h4 : i < 18 then
      if h6 : i < 15 then
        if h8 : i < 13 then
          obtain rfl : i = 12 := by omega
          have := chunkOK2_sound salez5pChunk12_ok (t - 1200) (by omega) e he
          rwa [show 1200 + (t - 1200) = t by omega] at this
        else
          if h10 : i < 14 then
            obtain rfl : i = 13 := by omega
            have := chunkOK2_sound salez5pChunk13_ok (t - 1300) (by omega) e he
            rwa [show 1300 + (t - 1300) = t by omega] at this
          else
            obtain rfl : i = 14 := by omega
            have := chunkOK2_sound salez5pChunk14_ok (t - 1400) (by omega) e he
            rwa [show 1400 + (t - 1400) = t by omega] at this
      else
        if h8 : i < 16 then
          obtain rfl : i = 15 := by omega
          have := chunkOK2_sound salez5pChunk15_ok (t - 1500) (by omega) e he
          rwa [show 1500 + (t - 1500) = t by omega] at this
        else
          if h10 : i < 17 then
            obtain rfl : i = 16 := by omega
            have := chunkOK2_sound salez5pChunk16_ok (t - 1600) (by omega) e he
            rwa [show 1600 + (t - 1600) = t by omega] at this
          else
            obtain rfl : i = 17 := by omega
            have := chunkOK2_sound salez5pChunk17_ok (t - 1700) (by omega) e he
            rwa [show 1700 + (t - 1700) = t by omega] at this
    else
      if h6 : i < 21 then
        if h8 : i < 19 then
          obtain rfl : i = 18 := by omega
          have := chunkOK2_sound salez5pChunk18_ok (t - 1800) (by omega) e he
          rwa [show 1800 + (t - 1800) = t by omega] at this
        else
          if h10 : i < 20 then
            obtain rfl : i = 19 := by omega
            have := chunkOK2_sound salez5pChunk19_ok (t - 1900) (by omega) e he
            rwa [show 1900 + (t - 1900) = t by omega] at this
          else
            obtain rfl : i = 20 := by omega
            have := chunkOK2_sound salez5pChunk20_ok (t - 2000) (by omega) e he
            rwa [show 2000 + (t - 2000) = t by omega] at this
      else
        if h8 : i < 23 then
          if h10 : i < 22 then
            obtain rfl : i = 21 := by omega
            have := chunkOK2_sound salez5pChunk21_ok (t - 2100) (by omega) e he
            rwa [show 2100 + (t - 2100) = t by omega] at this
          else
            obtain rfl : i = 22 := by omega
            have := chunkOK2_sound salez5pChunk22_ok (t - 2200) (by omega) e he
            rwa [show 2200 + (t - 2200) = t by omega] at this
        else
          if h10 : i < 24 then
            obtain rfl : i = 23 := by omega
            have := chunkOK2_sound salez5pChunk23_ok (t - 2300) (by omega) e he
            rwa [show 2300 + (t - 2300) = t by omega] at this
          else
            obtain rfl : i = 24 := by omega
            have := chunkOK2_sound salez5pChunk24_ok (t - 2400) (by omega) e he
            rwa [show 2400 + (t - 2400) = t by omega] at this

/-- Every n ≥ 2 that is not the square of a unit mod 2042040 and not in `salez5pExtra` has a solution. -/
theorem ES_salez5p (n : Nat) (h2 : 2 ≤ n) (hsq : ∀ a, Nat.gcd a 2042040 = 1 → a * a % 2042040 ≠ n % 2042040)
    (h : n % 2042040 ∉ salez5pExtra) : ES n := by
  have hn : 0 < n := by omega
  if he : n % 840 ∈ EXC then
    have key : n % 2042040 = 840 * (n % 2042040 / 840) + n % 840 := by omega
    obtain ⟨w, hw⟩ := salez5p_cover _ (n % 2042040 / 840) rfl (by omega) _ he
    rw [← key] at hw
    exact entryOK2_sound hn (by decide) h hsq hw
  else exact mordell n h2 he
