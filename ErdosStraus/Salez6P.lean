module

public import ErdosStraus.Salez6P.Part0
public import ErdosStraus.Salez6P.Part1
public import ErdosStraus.Salez6P.Part2
public import ErdosStraus.Salez6P.Part3
public import ErdosStraus.Salez6P.Part4
public import ErdosStraus.Salez6P.Part5
public import ErdosStraus.Salez6P.Part6
public import ErdosStraus.Salez6P.Part7
public import ErdosStraus.Salez6P.Part8
public import ErdosStraus.Salez6P.Part9
public import ErdosStraus.Salez6P.Part10
public import ErdosStraus.Salez6P.Part11
public import ErdosStraus.Salez6P.Part12
public import ErdosStraus.Salez6P.Part13
public import ErdosStraus.Salez6P.Part14
public import ErdosStraus.Salez6P.Part15
public import ErdosStraus.Salez6P.Part16
public import ErdosStraus.Salez6P.Part17
public import ErdosStraus.Salez6P.Part18
public import ErdosStraus.Salez6P.Part19
public import ErdosStraus.Salez6P.Part20
public import ErdosStraus.Salez6P.Part21
public import ErdosStraus.Salez6P.Part22
public import ErdosStraus.Salez6P.Part23
public import ErdosStraus.IonascuWilson

@[expose] public section

/-! Packed cover mod 38,798,760 (test). -/

theorem salez6p_cover (i t : Nat) (hi : i = t / 100) (ht : t < 46189) (e : Nat) (he : e ∈ EXC) :
    ∃ w, entryOK2 38798760 salez6pExtra salez6pDivs (840 * t + e) w = true := by
  if h2 : i < 231 then
    if h4 : i < 115 then
      if h6 : i < 57 then
        if h8 : i < 28 then
          if h10 : i < 14 then
            if h12 : i < 7 then
              if h14 : i < 3 then
                if h16 : i < 1 then
                  obtain rfl : i = 0 := by omega
                  have := chunkOK2_sound salez6pChunk0_ok (t - 0) (by omega) e he
                  rwa [show 0 + (t - 0) = t by omega] at this
                else
                  if h18 : i < 2 then
                    obtain rfl : i = 1 := by omega
                    have := chunkOK2_sound salez6pChunk1_ok (t - 100) (by omega) e he
                    rwa [show 100 + (t - 100) = t by omega] at this
                  else
                    obtain rfl : i = 2 := by omega
                    have := chunkOK2_sound salez6pChunk2_ok (t - 200) (by omega) e he
                    rwa [show 200 + (t - 200) = t by omega] at this
              else
                if h16 : i < 5 then
                  if h18 : i < 4 then
                    obtain rfl : i = 3 := by omega
                    have := chunkOK2_sound salez6pChunk3_ok (t - 300) (by omega) e he
                    rwa [show 300 + (t - 300) = t by omega] at this
                  else
                    obtain rfl : i = 4 := by omega
                    have := chunkOK2_sound salez6pChunk4_ok (t - 400) (by omega) e he
                    rwa [show 400 + (t - 400) = t by omega] at this
                else
                  if h18 : i < 6 then
                    obtain rfl : i = 5 := by omega
                    have := chunkOK2_sound salez6pChunk5_ok (t - 500) (by omega) e he
                    rwa [show 500 + (t - 500) = t by omega] at this
                  else
                    obtain rfl : i = 6 := by omega
                    have := chunkOK2_sound salez6pChunk6_ok (t - 600) (by omega) e he
                    rwa [show 600 + (t - 600) = t by omega] at this
            else
              if h14 : i < 10 then
                if h16 : i < 8 then
                  obtain rfl : i = 7 := by omega
                  have := chunkOK2_sound salez6pChunk7_ok (t - 700) (by omega) e he
                  rwa [show 700 + (t - 700) = t by omega] at this
                else
                  if h18 : i < 9 then
                    obtain rfl : i = 8 := by omega
                    have := chunkOK2_sound salez6pChunk8_ok (t - 800) (by omega) e he
                    rwa [show 800 + (t - 800) = t by omega] at this
                  else
                    obtain rfl : i = 9 := by omega
                    have := chunkOK2_sound salez6pChunk9_ok (t - 900) (by omega) e he
                    rwa [show 900 + (t - 900) = t by omega] at this
              else
                if h16 : i < 12 then
                  if h18 : i < 11 then
                    obtain rfl : i = 10 := by omega
                    have := chunkOK2_sound salez6pChunk10_ok (t - 1000) (by omega) e he
                    rwa [show 1000 + (t - 1000) = t by omega] at this
                  else
                    obtain rfl : i = 11 := by omega
                    have := chunkOK2_sound salez6pChunk11_ok (t - 1100) (by omega) e he
                    rwa [show 1100 + (t - 1100) = t by omega] at this
                else
                  if h18 : i < 13 then
                    obtain rfl : i = 12 := by omega
                    have := chunkOK2_sound salez6pChunk12_ok (t - 1200) (by omega) e he
                    rwa [show 1200 + (t - 1200) = t by omega] at this
                  else
                    obtain rfl : i = 13 := by omega
                    have := chunkOK2_sound salez6pChunk13_ok (t - 1300) (by omega) e he
                    rwa [show 1300 + (t - 1300) = t by omega] at this
          else
            if h12 : i < 21 then
              if h14 : i < 17 then
                if h16 : i < 15 then
                  obtain rfl : i = 14 := by omega
                  have := chunkOK2_sound salez6pChunk14_ok (t - 1400) (by omega) e he
                  rwa [show 1400 + (t - 1400) = t by omega] at this
                else
                  if h18 : i < 16 then
                    obtain rfl : i = 15 := by omega
                    have := chunkOK2_sound salez6pChunk15_ok (t - 1500) (by omega) e he
                    rwa [show 1500 + (t - 1500) = t by omega] at this
                  else
                    obtain rfl : i = 16 := by omega
                    have := chunkOK2_sound salez6pChunk16_ok (t - 1600) (by omega) e he
                    rwa [show 1600 + (t - 1600) = t by omega] at this
              else
                if h16 : i < 19 then
                  if h18 : i < 18 then
                    obtain rfl : i = 17 := by omega
                    have := chunkOK2_sound salez6pChunk17_ok (t - 1700) (by omega) e he
                    rwa [show 1700 + (t - 1700) = t by omega] at this
                  else
                    obtain rfl : i = 18 := by omega
                    have := chunkOK2_sound salez6pChunk18_ok (t - 1800) (by omega) e he
                    rwa [show 1800 + (t - 1800) = t by omega] at this
                else
                  if h18 : i < 20 then
                    obtain rfl : i = 19 := by omega
                    have := chunkOK2_sound salez6pChunk19_ok (t - 1900) (by omega) e he
                    rwa [show 1900 + (t - 1900) = t by omega] at this
                  else
                    obtain rfl : i = 20 := by omega
                    have := chunkOK2_sound salez6pChunk20_ok (t - 2000) (by omega) e he
                    rwa [show 2000 + (t - 2000) = t by omega] at this
            else
              if h14 : i < 24 then
                if h16 : i < 22 then
                  obtain rfl : i = 21 := by omega
                  have := chunkOK2_sound salez6pChunk21_ok (t - 2100) (by omega) e he
                  rwa [show 2100 + (t - 2100) = t by omega] at this
                else
                  if h18 : i < 23 then
                    obtain rfl : i = 22 := by omega
                    have := chunkOK2_sound salez6pChunk22_ok (t - 2200) (by omega) e he
                    rwa [show 2200 + (t - 2200) = t by omega] at this
                  else
                    obtain rfl : i = 23 := by omega
                    have := chunkOK2_sound salez6pChunk23_ok (t - 2300) (by omega) e he
                    rwa [show 2300 + (t - 2300) = t by omega] at this
              else
                if h16 : i < 26 then
                  if h18 : i < 25 then
                    obtain rfl : i = 24 := by omega
                    have := chunkOK2_sound salez6pChunk24_ok (t - 2400) (by omega) e he
                    rwa [show 2400 + (t - 2400) = t by omega] at this
                  else
                    obtain rfl : i = 25 := by omega
                    have := chunkOK2_sound salez6pChunk25_ok (t - 2500) (by omega) e he
                    rwa [show 2500 + (t - 2500) = t by omega] at this
                else
                  if h18 : i < 27 then
                    obtain rfl : i = 26 := by omega
                    have := chunkOK2_sound salez6pChunk26_ok (t - 2600) (by omega) e he
                    rwa [show 2600 + (t - 2600) = t by omega] at this
                  else
                    obtain rfl : i = 27 := by omega
                    have := chunkOK2_sound salez6pChunk27_ok (t - 2700) (by omega) e he
                    rwa [show 2700 + (t - 2700) = t by omega] at this
        else
          if h10 : i < 42 then
            if h12 : i < 35 then
              if h14 : i < 31 then
                if h16 : i < 29 then
                  obtain rfl : i = 28 := by omega
                  have := chunkOK2_sound salez6pChunk28_ok (t - 2800) (by omega) e he
                  rwa [show 2800 + (t - 2800) = t by omega] at this
                else
                  if h18 : i < 30 then
                    obtain rfl : i = 29 := by omega
                    have := chunkOK2_sound salez6pChunk29_ok (t - 2900) (by omega) e he
                    rwa [show 2900 + (t - 2900) = t by omega] at this
                  else
                    obtain rfl : i = 30 := by omega
                    have := chunkOK2_sound salez6pChunk30_ok (t - 3000) (by omega) e he
                    rwa [show 3000 + (t - 3000) = t by omega] at this
              else
                if h16 : i < 33 then
                  if h18 : i < 32 then
                    obtain rfl : i = 31 := by omega
                    have := chunkOK2_sound salez6pChunk31_ok (t - 3100) (by omega) e he
                    rwa [show 3100 + (t - 3100) = t by omega] at this
                  else
                    obtain rfl : i = 32 := by omega
                    have := chunkOK2_sound salez6pChunk32_ok (t - 3200) (by omega) e he
                    rwa [show 3200 + (t - 3200) = t by omega] at this
                else
                  if h18 : i < 34 then
                    obtain rfl : i = 33 := by omega
                    have := chunkOK2_sound salez6pChunk33_ok (t - 3300) (by omega) e he
                    rwa [show 3300 + (t - 3300) = t by omega] at this
                  else
                    obtain rfl : i = 34 := by omega
                    have := chunkOK2_sound salez6pChunk34_ok (t - 3400) (by omega) e he
                    rwa [show 3400 + (t - 3400) = t by omega] at this
            else
              if h14 : i < 38 then
                if h16 : i < 36 then
                  obtain rfl : i = 35 := by omega
                  have := chunkOK2_sound salez6pChunk35_ok (t - 3500) (by omega) e he
                  rwa [show 3500 + (t - 3500) = t by omega] at this
                else
                  if h18 : i < 37 then
                    obtain rfl : i = 36 := by omega
                    have := chunkOK2_sound salez6pChunk36_ok (t - 3600) (by omega) e he
                    rwa [show 3600 + (t - 3600) = t by omega] at this
                  else
                    obtain rfl : i = 37 := by omega
                    have := chunkOK2_sound salez6pChunk37_ok (t - 3700) (by omega) e he
                    rwa [show 3700 + (t - 3700) = t by omega] at this
              else
                if h16 : i < 40 then
                  if h18 : i < 39 then
                    obtain rfl : i = 38 := by omega
                    have := chunkOK2_sound salez6pChunk38_ok (t - 3800) (by omega) e he
                    rwa [show 3800 + (t - 3800) = t by omega] at this
                  else
                    obtain rfl : i = 39 := by omega
                    have := chunkOK2_sound salez6pChunk39_ok (t - 3900) (by omega) e he
                    rwa [show 3900 + (t - 3900) = t by omega] at this
                else
                  if h18 : i < 41 then
                    obtain rfl : i = 40 := by omega
                    have := chunkOK2_sound salez6pChunk40_ok (t - 4000) (by omega) e he
                    rwa [show 4000 + (t - 4000) = t by omega] at this
                  else
                    obtain rfl : i = 41 := by omega
                    have := chunkOK2_sound salez6pChunk41_ok (t - 4100) (by omega) e he
                    rwa [show 4100 + (t - 4100) = t by omega] at this
          else
            if h12 : i < 49 then
              if h14 : i < 45 then
                if h16 : i < 43 then
                  obtain rfl : i = 42 := by omega
                  have := chunkOK2_sound salez6pChunk42_ok (t - 4200) (by omega) e he
                  rwa [show 4200 + (t - 4200) = t by omega] at this
                else
                  if h18 : i < 44 then
                    obtain rfl : i = 43 := by omega
                    have := chunkOK2_sound salez6pChunk43_ok (t - 4300) (by omega) e he
                    rwa [show 4300 + (t - 4300) = t by omega] at this
                  else
                    obtain rfl : i = 44 := by omega
                    have := chunkOK2_sound salez6pChunk44_ok (t - 4400) (by omega) e he
                    rwa [show 4400 + (t - 4400) = t by omega] at this
              else
                if h16 : i < 47 then
                  if h18 : i < 46 then
                    obtain rfl : i = 45 := by omega
                    have := chunkOK2_sound salez6pChunk45_ok (t - 4500) (by omega) e he
                    rwa [show 4500 + (t - 4500) = t by omega] at this
                  else
                    obtain rfl : i = 46 := by omega
                    have := chunkOK2_sound salez6pChunk46_ok (t - 4600) (by omega) e he
                    rwa [show 4600 + (t - 4600) = t by omega] at this
                else
                  if h18 : i < 48 then
                    obtain rfl : i = 47 := by omega
                    have := chunkOK2_sound salez6pChunk47_ok (t - 4700) (by omega) e he
                    rwa [show 4700 + (t - 4700) = t by omega] at this
                  else
                    obtain rfl : i = 48 := by omega
                    have := chunkOK2_sound salez6pChunk48_ok (t - 4800) (by omega) e he
                    rwa [show 4800 + (t - 4800) = t by omega] at this
            else
              if h14 : i < 53 then
                if h16 : i < 51 then
                  if h18 : i < 50 then
                    obtain rfl : i = 49 := by omega
                    have := chunkOK2_sound salez6pChunk49_ok (t - 4900) (by omega) e he
                    rwa [show 4900 + (t - 4900) = t by omega] at this
                  else
                    obtain rfl : i = 50 := by omega
                    have := chunkOK2_sound salez6pChunk50_ok (t - 5000) (by omega) e he
                    rwa [show 5000 + (t - 5000) = t by omega] at this
                else
                  if h18 : i < 52 then
                    obtain rfl : i = 51 := by omega
                    have := chunkOK2_sound salez6pChunk51_ok (t - 5100) (by omega) e he
                    rwa [show 5100 + (t - 5100) = t by omega] at this
                  else
                    obtain rfl : i = 52 := by omega
                    have := chunkOK2_sound salez6pChunk52_ok (t - 5200) (by omega) e he
                    rwa [show 5200 + (t - 5200) = t by omega] at this
              else
                if h16 : i < 55 then
                  if h18 : i < 54 then
                    obtain rfl : i = 53 := by omega
                    have := chunkOK2_sound salez6pChunk53_ok (t - 5300) (by omega) e he
                    rwa [show 5300 + (t - 5300) = t by omega] at this
                  else
                    obtain rfl : i = 54 := by omega
                    have := chunkOK2_sound salez6pChunk54_ok (t - 5400) (by omega) e he
                    rwa [show 5400 + (t - 5400) = t by omega] at this
                else
                  if h18 : i < 56 then
                    obtain rfl : i = 55 := by omega
                    have := chunkOK2_sound salez6pChunk55_ok (t - 5500) (by omega) e he
                    rwa [show 5500 + (t - 5500) = t by omega] at this
                  else
                    obtain rfl : i = 56 := by omega
                    have := chunkOK2_sound salez6pChunk56_ok (t - 5600) (by omega) e he
                    rwa [show 5600 + (t - 5600) = t by omega] at this
      else
        if h8 : i < 86 then
          if h10 : i < 71 then
            if h12 : i < 64 then
              if h14 : i < 60 then
                if h16 : i < 58 then
                  obtain rfl : i = 57 := by omega
                  have := chunkOK2_sound salez6pChunk57_ok (t - 5700) (by omega) e he
                  rwa [show 5700 + (t - 5700) = t by omega] at this
                else
                  if h18 : i < 59 then
                    obtain rfl : i = 58 := by omega
                    have := chunkOK2_sound salez6pChunk58_ok (t - 5800) (by omega) e he
                    rwa [show 5800 + (t - 5800) = t by omega] at this
                  else
                    obtain rfl : i = 59 := by omega
                    have := chunkOK2_sound salez6pChunk59_ok (t - 5900) (by omega) e he
                    rwa [show 5900 + (t - 5900) = t by omega] at this
              else
                if h16 : i < 62 then
                  if h18 : i < 61 then
                    obtain rfl : i = 60 := by omega
                    have := chunkOK2_sound salez6pChunk60_ok (t - 6000) (by omega) e he
                    rwa [show 6000 + (t - 6000) = t by omega] at this
                  else
                    obtain rfl : i = 61 := by omega
                    have := chunkOK2_sound salez6pChunk61_ok (t - 6100) (by omega) e he
                    rwa [show 6100 + (t - 6100) = t by omega] at this
                else
                  if h18 : i < 63 then
                    obtain rfl : i = 62 := by omega
                    have := chunkOK2_sound salez6pChunk62_ok (t - 6200) (by omega) e he
                    rwa [show 6200 + (t - 6200) = t by omega] at this
                  else
                    obtain rfl : i = 63 := by omega
                    have := chunkOK2_sound salez6pChunk63_ok (t - 6300) (by omega) e he
                    rwa [show 6300 + (t - 6300) = t by omega] at this
            else
              if h14 : i < 67 then
                if h16 : i < 65 then
                  obtain rfl : i = 64 := by omega
                  have := chunkOK2_sound salez6pChunk64_ok (t - 6400) (by omega) e he
                  rwa [show 6400 + (t - 6400) = t by omega] at this
                else
                  if h18 : i < 66 then
                    obtain rfl : i = 65 := by omega
                    have := chunkOK2_sound salez6pChunk65_ok (t - 6500) (by omega) e he
                    rwa [show 6500 + (t - 6500) = t by omega] at this
                  else
                    obtain rfl : i = 66 := by omega
                    have := chunkOK2_sound salez6pChunk66_ok (t - 6600) (by omega) e he
                    rwa [show 6600 + (t - 6600) = t by omega] at this
              else
                if h16 : i < 69 then
                  if h18 : i < 68 then
                    obtain rfl : i = 67 := by omega
                    have := chunkOK2_sound salez6pChunk67_ok (t - 6700) (by omega) e he
                    rwa [show 6700 + (t - 6700) = t by omega] at this
                  else
                    obtain rfl : i = 68 := by omega
                    have := chunkOK2_sound salez6pChunk68_ok (t - 6800) (by omega) e he
                    rwa [show 6800 + (t - 6800) = t by omega] at this
                else
                  if h18 : i < 70 then
                    obtain rfl : i = 69 := by omega
                    have := chunkOK2_sound salez6pChunk69_ok (t - 6900) (by omega) e he
                    rwa [show 6900 + (t - 6900) = t by omega] at this
                  else
                    obtain rfl : i = 70 := by omega
                    have := chunkOK2_sound salez6pChunk70_ok (t - 7000) (by omega) e he
                    rwa [show 7000 + (t - 7000) = t by omega] at this
          else
            if h12 : i < 78 then
              if h14 : i < 74 then
                if h16 : i < 72 then
                  obtain rfl : i = 71 := by omega
                  have := chunkOK2_sound salez6pChunk71_ok (t - 7100) (by omega) e he
                  rwa [show 7100 + (t - 7100) = t by omega] at this
                else
                  if h18 : i < 73 then
                    obtain rfl : i = 72 := by omega
                    have := chunkOK2_sound salez6pChunk72_ok (t - 7200) (by omega) e he
                    rwa [show 7200 + (t - 7200) = t by omega] at this
                  else
                    obtain rfl : i = 73 := by omega
                    have := chunkOK2_sound salez6pChunk73_ok (t - 7300) (by omega) e he
                    rwa [show 7300 + (t - 7300) = t by omega] at this
              else
                if h16 : i < 76 then
                  if h18 : i < 75 then
                    obtain rfl : i = 74 := by omega
                    have := chunkOK2_sound salez6pChunk74_ok (t - 7400) (by omega) e he
                    rwa [show 7400 + (t - 7400) = t by omega] at this
                  else
                    obtain rfl : i = 75 := by omega
                    have := chunkOK2_sound salez6pChunk75_ok (t - 7500) (by omega) e he
                    rwa [show 7500 + (t - 7500) = t by omega] at this
                else
                  if h18 : i < 77 then
                    obtain rfl : i = 76 := by omega
                    have := chunkOK2_sound salez6pChunk76_ok (t - 7600) (by omega) e he
                    rwa [show 7600 + (t - 7600) = t by omega] at this
                  else
                    obtain rfl : i = 77 := by omega
                    have := chunkOK2_sound salez6pChunk77_ok (t - 7700) (by omega) e he
                    rwa [show 7700 + (t - 7700) = t by omega] at this
            else
              if h14 : i < 82 then
                if h16 : i < 80 then
                  if h18 : i < 79 then
                    obtain rfl : i = 78 := by omega
                    have := chunkOK2_sound salez6pChunk78_ok (t - 7800) (by omega) e he
                    rwa [show 7800 + (t - 7800) = t by omega] at this
                  else
                    obtain rfl : i = 79 := by omega
                    have := chunkOK2_sound salez6pChunk79_ok (t - 7900) (by omega) e he
                    rwa [show 7900 + (t - 7900) = t by omega] at this
                else
                  if h18 : i < 81 then
                    obtain rfl : i = 80 := by omega
                    have := chunkOK2_sound salez6pChunk80_ok (t - 8000) (by omega) e he
                    rwa [show 8000 + (t - 8000) = t by omega] at this
                  else
                    obtain rfl : i = 81 := by omega
                    have := chunkOK2_sound salez6pChunk81_ok (t - 8100) (by omega) e he
                    rwa [show 8100 + (t - 8100) = t by omega] at this
              else
                if h16 : i < 84 then
                  if h18 : i < 83 then
                    obtain rfl : i = 82 := by omega
                    have := chunkOK2_sound salez6pChunk82_ok (t - 8200) (by omega) e he
                    rwa [show 8200 + (t - 8200) = t by omega] at this
                  else
                    obtain rfl : i = 83 := by omega
                    have := chunkOK2_sound salez6pChunk83_ok (t - 8300) (by omega) e he
                    rwa [show 8300 + (t - 8300) = t by omega] at this
                else
                  if h18 : i < 85 then
                    obtain rfl : i = 84 := by omega
                    have := chunkOK2_sound salez6pChunk84_ok (t - 8400) (by omega) e he
                    rwa [show 8400 + (t - 8400) = t by omega] at this
                  else
                    obtain rfl : i = 85 := by omega
                    have := chunkOK2_sound salez6pChunk85_ok (t - 8500) (by omega) e he
                    rwa [show 8500 + (t - 8500) = t by omega] at this
        else
          if h10 : i < 100 then
            if h12 : i < 93 then
              if h14 : i < 89 then
                if h16 : i < 87 then
                  obtain rfl : i = 86 := by omega
                  have := chunkOK2_sound salez6pChunk86_ok (t - 8600) (by omega) e he
                  rwa [show 8600 + (t - 8600) = t by omega] at this
                else
                  if h18 : i < 88 then
                    obtain rfl : i = 87 := by omega
                    have := chunkOK2_sound salez6pChunk87_ok (t - 8700) (by omega) e he
                    rwa [show 8700 + (t - 8700) = t by omega] at this
                  else
                    obtain rfl : i = 88 := by omega
                    have := chunkOK2_sound salez6pChunk88_ok (t - 8800) (by omega) e he
                    rwa [show 8800 + (t - 8800) = t by omega] at this
              else
                if h16 : i < 91 then
                  if h18 : i < 90 then
                    obtain rfl : i = 89 := by omega
                    have := chunkOK2_sound salez6pChunk89_ok (t - 8900) (by omega) e he
                    rwa [show 8900 + (t - 8900) = t by omega] at this
                  else
                    obtain rfl : i = 90 := by omega
                    have := chunkOK2_sound salez6pChunk90_ok (t - 9000) (by omega) e he
                    rwa [show 9000 + (t - 9000) = t by omega] at this
                else
                  if h18 : i < 92 then
                    obtain rfl : i = 91 := by omega
                    have := chunkOK2_sound salez6pChunk91_ok (t - 9100) (by omega) e he
                    rwa [show 9100 + (t - 9100) = t by omega] at this
                  else
                    obtain rfl : i = 92 := by omega
                    have := chunkOK2_sound salez6pChunk92_ok (t - 9200) (by omega) e he
                    rwa [show 9200 + (t - 9200) = t by omega] at this
            else
              if h14 : i < 96 then
                if h16 : i < 94 then
                  obtain rfl : i = 93 := by omega
                  have := chunkOK2_sound salez6pChunk93_ok (t - 9300) (by omega) e he
                  rwa [show 9300 + (t - 9300) = t by omega] at this
                else
                  if h18 : i < 95 then
                    obtain rfl : i = 94 := by omega
                    have := chunkOK2_sound salez6pChunk94_ok (t - 9400) (by omega) e he
                    rwa [show 9400 + (t - 9400) = t by omega] at this
                  else
                    obtain rfl : i = 95 := by omega
                    have := chunkOK2_sound salez6pChunk95_ok (t - 9500) (by omega) e he
                    rwa [show 9500 + (t - 9500) = t by omega] at this
              else
                if h16 : i < 98 then
                  if h18 : i < 97 then
                    obtain rfl : i = 96 := by omega
                    have := chunkOK2_sound salez6pChunk96_ok (t - 9600) (by omega) e he
                    rwa [show 9600 + (t - 9600) = t by omega] at this
                  else
                    obtain rfl : i = 97 := by omega
                    have := chunkOK2_sound salez6pChunk97_ok (t - 9700) (by omega) e he
                    rwa [show 9700 + (t - 9700) = t by omega] at this
                else
                  if h18 : i < 99 then
                    obtain rfl : i = 98 := by omega
                    have := chunkOK2_sound salez6pChunk98_ok (t - 9800) (by omega) e he
                    rwa [show 9800 + (t - 9800) = t by omega] at this
                  else
                    obtain rfl : i = 99 := by omega
                    have := chunkOK2_sound salez6pChunk99_ok (t - 9900) (by omega) e he
                    rwa [show 9900 + (t - 9900) = t by omega] at this
          else
            if h12 : i < 107 then
              if h14 : i < 103 then
                if h16 : i < 101 then
                  obtain rfl : i = 100 := by omega
                  have := chunkOK2_sound salez6pChunk100_ok (t - 10000) (by omega) e he
                  rwa [show 10000 + (t - 10000) = t by omega] at this
                else
                  if h18 : i < 102 then
                    obtain rfl : i = 101 := by omega
                    have := chunkOK2_sound salez6pChunk101_ok (t - 10100) (by omega) e he
                    rwa [show 10100 + (t - 10100) = t by omega] at this
                  else
                    obtain rfl : i = 102 := by omega
                    have := chunkOK2_sound salez6pChunk102_ok (t - 10200) (by omega) e he
                    rwa [show 10200 + (t - 10200) = t by omega] at this
              else
                if h16 : i < 105 then
                  if h18 : i < 104 then
                    obtain rfl : i = 103 := by omega
                    have := chunkOK2_sound salez6pChunk103_ok (t - 10300) (by omega) e he
                    rwa [show 10300 + (t - 10300) = t by omega] at this
                  else
                    obtain rfl : i = 104 := by omega
                    have := chunkOK2_sound salez6pChunk104_ok (t - 10400) (by omega) e he
                    rwa [show 10400 + (t - 10400) = t by omega] at this
                else
                  if h18 : i < 106 then
                    obtain rfl : i = 105 := by omega
                    have := chunkOK2_sound salez6pChunk105_ok (t - 10500) (by omega) e he
                    rwa [show 10500 + (t - 10500) = t by omega] at this
                  else
                    obtain rfl : i = 106 := by omega
                    have := chunkOK2_sound salez6pChunk106_ok (t - 10600) (by omega) e he
                    rwa [show 10600 + (t - 10600) = t by omega] at this
            else
              if h14 : i < 111 then
                if h16 : i < 109 then
                  if h18 : i < 108 then
                    obtain rfl : i = 107 := by omega
                    have := chunkOK2_sound salez6pChunk107_ok (t - 10700) (by omega) e he
                    rwa [show 10700 + (t - 10700) = t by omega] at this
                  else
                    obtain rfl : i = 108 := by omega
                    have := chunkOK2_sound salez6pChunk108_ok (t - 10800) (by omega) e he
                    rwa [show 10800 + (t - 10800) = t by omega] at this
                else
                  if h18 : i < 110 then
                    obtain rfl : i = 109 := by omega
                    have := chunkOK2_sound salez6pChunk109_ok (t - 10900) (by omega) e he
                    rwa [show 10900 + (t - 10900) = t by omega] at this
                  else
                    obtain rfl : i = 110 := by omega
                    have := chunkOK2_sound salez6pChunk110_ok (t - 11000) (by omega) e he
                    rwa [show 11000 + (t - 11000) = t by omega] at this
              else
                if h16 : i < 113 then
                  if h18 : i < 112 then
                    obtain rfl : i = 111 := by omega
                    have := chunkOK2_sound salez6pChunk111_ok (t - 11100) (by omega) e he
                    rwa [show 11100 + (t - 11100) = t by omega] at this
                  else
                    obtain rfl : i = 112 := by omega
                    have := chunkOK2_sound salez6pChunk112_ok (t - 11200) (by omega) e he
                    rwa [show 11200 + (t - 11200) = t by omega] at this
                else
                  if h18 : i < 114 then
                    obtain rfl : i = 113 := by omega
                    have := chunkOK2_sound salez6pChunk113_ok (t - 11300) (by omega) e he
                    rwa [show 11300 + (t - 11300) = t by omega] at this
                  else
                    obtain rfl : i = 114 := by omega
                    have := chunkOK2_sound salez6pChunk114_ok (t - 11400) (by omega) e he
                    rwa [show 11400 + (t - 11400) = t by omega] at this
    else
      if h6 : i < 173 then
        if h8 : i < 144 then
          if h10 : i < 129 then
            if h12 : i < 122 then
              if h14 : i < 118 then
                if h16 : i < 116 then
                  obtain rfl : i = 115 := by omega
                  have := chunkOK2_sound salez6pChunk115_ok (t - 11500) (by omega) e he
                  rwa [show 11500 + (t - 11500) = t by omega] at this
                else
                  if h18 : i < 117 then
                    obtain rfl : i = 116 := by omega
                    have := chunkOK2_sound salez6pChunk116_ok (t - 11600) (by omega) e he
                    rwa [show 11600 + (t - 11600) = t by omega] at this
                  else
                    obtain rfl : i = 117 := by omega
                    have := chunkOK2_sound salez6pChunk117_ok (t - 11700) (by omega) e he
                    rwa [show 11700 + (t - 11700) = t by omega] at this
              else
                if h16 : i < 120 then
                  if h18 : i < 119 then
                    obtain rfl : i = 118 := by omega
                    have := chunkOK2_sound salez6pChunk118_ok (t - 11800) (by omega) e he
                    rwa [show 11800 + (t - 11800) = t by omega] at this
                  else
                    obtain rfl : i = 119 := by omega
                    have := chunkOK2_sound salez6pChunk119_ok (t - 11900) (by omega) e he
                    rwa [show 11900 + (t - 11900) = t by omega] at this
                else
                  if h18 : i < 121 then
                    obtain rfl : i = 120 := by omega
                    have := chunkOK2_sound salez6pChunk120_ok (t - 12000) (by omega) e he
                    rwa [show 12000 + (t - 12000) = t by omega] at this
                  else
                    obtain rfl : i = 121 := by omega
                    have := chunkOK2_sound salez6pChunk121_ok (t - 12100) (by omega) e he
                    rwa [show 12100 + (t - 12100) = t by omega] at this
            else
              if h14 : i < 125 then
                if h16 : i < 123 then
                  obtain rfl : i = 122 := by omega
                  have := chunkOK2_sound salez6pChunk122_ok (t - 12200) (by omega) e he
                  rwa [show 12200 + (t - 12200) = t by omega] at this
                else
                  if h18 : i < 124 then
                    obtain rfl : i = 123 := by omega
                    have := chunkOK2_sound salez6pChunk123_ok (t - 12300) (by omega) e he
                    rwa [show 12300 + (t - 12300) = t by omega] at this
                  else
                    obtain rfl : i = 124 := by omega
                    have := chunkOK2_sound salez6pChunk124_ok (t - 12400) (by omega) e he
                    rwa [show 12400 + (t - 12400) = t by omega] at this
              else
                if h16 : i < 127 then
                  if h18 : i < 126 then
                    obtain rfl : i = 125 := by omega
                    have := chunkOK2_sound salez6pChunk125_ok (t - 12500) (by omega) e he
                    rwa [show 12500 + (t - 12500) = t by omega] at this
                  else
                    obtain rfl : i = 126 := by omega
                    have := chunkOK2_sound salez6pChunk126_ok (t - 12600) (by omega) e he
                    rwa [show 12600 + (t - 12600) = t by omega] at this
                else
                  if h18 : i < 128 then
                    obtain rfl : i = 127 := by omega
                    have := chunkOK2_sound salez6pChunk127_ok (t - 12700) (by omega) e he
                    rwa [show 12700 + (t - 12700) = t by omega] at this
                  else
                    obtain rfl : i = 128 := by omega
                    have := chunkOK2_sound salez6pChunk128_ok (t - 12800) (by omega) e he
                    rwa [show 12800 + (t - 12800) = t by omega] at this
          else
            if h12 : i < 136 then
              if h14 : i < 132 then
                if h16 : i < 130 then
                  obtain rfl : i = 129 := by omega
                  have := chunkOK2_sound salez6pChunk129_ok (t - 12900) (by omega) e he
                  rwa [show 12900 + (t - 12900) = t by omega] at this
                else
                  if h18 : i < 131 then
                    obtain rfl : i = 130 := by omega
                    have := chunkOK2_sound salez6pChunk130_ok (t - 13000) (by omega) e he
                    rwa [show 13000 + (t - 13000) = t by omega] at this
                  else
                    obtain rfl : i = 131 := by omega
                    have := chunkOK2_sound salez6pChunk131_ok (t - 13100) (by omega) e he
                    rwa [show 13100 + (t - 13100) = t by omega] at this
              else
                if h16 : i < 134 then
                  if h18 : i < 133 then
                    obtain rfl : i = 132 := by omega
                    have := chunkOK2_sound salez6pChunk132_ok (t - 13200) (by omega) e he
                    rwa [show 13200 + (t - 13200) = t by omega] at this
                  else
                    obtain rfl : i = 133 := by omega
                    have := chunkOK2_sound salez6pChunk133_ok (t - 13300) (by omega) e he
                    rwa [show 13300 + (t - 13300) = t by omega] at this
                else
                  if h18 : i < 135 then
                    obtain rfl : i = 134 := by omega
                    have := chunkOK2_sound salez6pChunk134_ok (t - 13400) (by omega) e he
                    rwa [show 13400 + (t - 13400) = t by omega] at this
                  else
                    obtain rfl : i = 135 := by omega
                    have := chunkOK2_sound salez6pChunk135_ok (t - 13500) (by omega) e he
                    rwa [show 13500 + (t - 13500) = t by omega] at this
            else
              if h14 : i < 140 then
                if h16 : i < 138 then
                  if h18 : i < 137 then
                    obtain rfl : i = 136 := by omega
                    have := chunkOK2_sound salez6pChunk136_ok (t - 13600) (by omega) e he
                    rwa [show 13600 + (t - 13600) = t by omega] at this
                  else
                    obtain rfl : i = 137 := by omega
                    have := chunkOK2_sound salez6pChunk137_ok (t - 13700) (by omega) e he
                    rwa [show 13700 + (t - 13700) = t by omega] at this
                else
                  if h18 : i < 139 then
                    obtain rfl : i = 138 := by omega
                    have := chunkOK2_sound salez6pChunk138_ok (t - 13800) (by omega) e he
                    rwa [show 13800 + (t - 13800) = t by omega] at this
                  else
                    obtain rfl : i = 139 := by omega
                    have := chunkOK2_sound salez6pChunk139_ok (t - 13900) (by omega) e he
                    rwa [show 13900 + (t - 13900) = t by omega] at this
              else
                if h16 : i < 142 then
                  if h18 : i < 141 then
                    obtain rfl : i = 140 := by omega
                    have := chunkOK2_sound salez6pChunk140_ok (t - 14000) (by omega) e he
                    rwa [show 14000 + (t - 14000) = t by omega] at this
                  else
                    obtain rfl : i = 141 := by omega
                    have := chunkOK2_sound salez6pChunk141_ok (t - 14100) (by omega) e he
                    rwa [show 14100 + (t - 14100) = t by omega] at this
                else
                  if h18 : i < 143 then
                    obtain rfl : i = 142 := by omega
                    have := chunkOK2_sound salez6pChunk142_ok (t - 14200) (by omega) e he
                    rwa [show 14200 + (t - 14200) = t by omega] at this
                  else
                    obtain rfl : i = 143 := by omega
                    have := chunkOK2_sound salez6pChunk143_ok (t - 14300) (by omega) e he
                    rwa [show 14300 + (t - 14300) = t by omega] at this
        else
          if h10 : i < 158 then
            if h12 : i < 151 then
              if h14 : i < 147 then
                if h16 : i < 145 then
                  obtain rfl : i = 144 := by omega
                  have := chunkOK2_sound salez6pChunk144_ok (t - 14400) (by omega) e he
                  rwa [show 14400 + (t - 14400) = t by omega] at this
                else
                  if h18 : i < 146 then
                    obtain rfl : i = 145 := by omega
                    have := chunkOK2_sound salez6pChunk145_ok (t - 14500) (by omega) e he
                    rwa [show 14500 + (t - 14500) = t by omega] at this
                  else
                    obtain rfl : i = 146 := by omega
                    have := chunkOK2_sound salez6pChunk146_ok (t - 14600) (by omega) e he
                    rwa [show 14600 + (t - 14600) = t by omega] at this
              else
                if h16 : i < 149 then
                  if h18 : i < 148 then
                    obtain rfl : i = 147 := by omega
                    have := chunkOK2_sound salez6pChunk147_ok (t - 14700) (by omega) e he
                    rwa [show 14700 + (t - 14700) = t by omega] at this
                  else
                    obtain rfl : i = 148 := by omega
                    have := chunkOK2_sound salez6pChunk148_ok (t - 14800) (by omega) e he
                    rwa [show 14800 + (t - 14800) = t by omega] at this
                else
                  if h18 : i < 150 then
                    obtain rfl : i = 149 := by omega
                    have := chunkOK2_sound salez6pChunk149_ok (t - 14900) (by omega) e he
                    rwa [show 14900 + (t - 14900) = t by omega] at this
                  else
                    obtain rfl : i = 150 := by omega
                    have := chunkOK2_sound salez6pChunk150_ok (t - 15000) (by omega) e he
                    rwa [show 15000 + (t - 15000) = t by omega] at this
            else
              if h14 : i < 154 then
                if h16 : i < 152 then
                  obtain rfl : i = 151 := by omega
                  have := chunkOK2_sound salez6pChunk151_ok (t - 15100) (by omega) e he
                  rwa [show 15100 + (t - 15100) = t by omega] at this
                else
                  if h18 : i < 153 then
                    obtain rfl : i = 152 := by omega
                    have := chunkOK2_sound salez6pChunk152_ok (t - 15200) (by omega) e he
                    rwa [show 15200 + (t - 15200) = t by omega] at this
                  else
                    obtain rfl : i = 153 := by omega
                    have := chunkOK2_sound salez6pChunk153_ok (t - 15300) (by omega) e he
                    rwa [show 15300 + (t - 15300) = t by omega] at this
              else
                if h16 : i < 156 then
                  if h18 : i < 155 then
                    obtain rfl : i = 154 := by omega
                    have := chunkOK2_sound salez6pChunk154_ok (t - 15400) (by omega) e he
                    rwa [show 15400 + (t - 15400) = t by omega] at this
                  else
                    obtain rfl : i = 155 := by omega
                    have := chunkOK2_sound salez6pChunk155_ok (t - 15500) (by omega) e he
                    rwa [show 15500 + (t - 15500) = t by omega] at this
                else
                  if h18 : i < 157 then
                    obtain rfl : i = 156 := by omega
                    have := chunkOK2_sound salez6pChunk156_ok (t - 15600) (by omega) e he
                    rwa [show 15600 + (t - 15600) = t by omega] at this
                  else
                    obtain rfl : i = 157 := by omega
                    have := chunkOK2_sound salez6pChunk157_ok (t - 15700) (by omega) e he
                    rwa [show 15700 + (t - 15700) = t by omega] at this
          else
            if h12 : i < 165 then
              if h14 : i < 161 then
                if h16 : i < 159 then
                  obtain rfl : i = 158 := by omega
                  have := chunkOK2_sound salez6pChunk158_ok (t - 15800) (by omega) e he
                  rwa [show 15800 + (t - 15800) = t by omega] at this
                else
                  if h18 : i < 160 then
                    obtain rfl : i = 159 := by omega
                    have := chunkOK2_sound salez6pChunk159_ok (t - 15900) (by omega) e he
                    rwa [show 15900 + (t - 15900) = t by omega] at this
                  else
                    obtain rfl : i = 160 := by omega
                    have := chunkOK2_sound salez6pChunk160_ok (t - 16000) (by omega) e he
                    rwa [show 16000 + (t - 16000) = t by omega] at this
              else
                if h16 : i < 163 then
                  if h18 : i < 162 then
                    obtain rfl : i = 161 := by omega
                    have := chunkOK2_sound salez6pChunk161_ok (t - 16100) (by omega) e he
                    rwa [show 16100 + (t - 16100) = t by omega] at this
                  else
                    obtain rfl : i = 162 := by omega
                    have := chunkOK2_sound salez6pChunk162_ok (t - 16200) (by omega) e he
                    rwa [show 16200 + (t - 16200) = t by omega] at this
                else
                  if h18 : i < 164 then
                    obtain rfl : i = 163 := by omega
                    have := chunkOK2_sound salez6pChunk163_ok (t - 16300) (by omega) e he
                    rwa [show 16300 + (t - 16300) = t by omega] at this
                  else
                    obtain rfl : i = 164 := by omega
                    have := chunkOK2_sound salez6pChunk164_ok (t - 16400) (by omega) e he
                    rwa [show 16400 + (t - 16400) = t by omega] at this
            else
              if h14 : i < 169 then
                if h16 : i < 167 then
                  if h18 : i < 166 then
                    obtain rfl : i = 165 := by omega
                    have := chunkOK2_sound salez6pChunk165_ok (t - 16500) (by omega) e he
                    rwa [show 16500 + (t - 16500) = t by omega] at this
                  else
                    obtain rfl : i = 166 := by omega
                    have := chunkOK2_sound salez6pChunk166_ok (t - 16600) (by omega) e he
                    rwa [show 16600 + (t - 16600) = t by omega] at this
                else
                  if h18 : i < 168 then
                    obtain rfl : i = 167 := by omega
                    have := chunkOK2_sound salez6pChunk167_ok (t - 16700) (by omega) e he
                    rwa [show 16700 + (t - 16700) = t by omega] at this
                  else
                    obtain rfl : i = 168 := by omega
                    have := chunkOK2_sound salez6pChunk168_ok (t - 16800) (by omega) e he
                    rwa [show 16800 + (t - 16800) = t by omega] at this
              else
                if h16 : i < 171 then
                  if h18 : i < 170 then
                    obtain rfl : i = 169 := by omega
                    have := chunkOK2_sound salez6pChunk169_ok (t - 16900) (by omega) e he
                    rwa [show 16900 + (t - 16900) = t by omega] at this
                  else
                    obtain rfl : i = 170 := by omega
                    have := chunkOK2_sound salez6pChunk170_ok (t - 17000) (by omega) e he
                    rwa [show 17000 + (t - 17000) = t by omega] at this
                else
                  if h18 : i < 172 then
                    obtain rfl : i = 171 := by omega
                    have := chunkOK2_sound salez6pChunk171_ok (t - 17100) (by omega) e he
                    rwa [show 17100 + (t - 17100) = t by omega] at this
                  else
                    obtain rfl : i = 172 := by omega
                    have := chunkOK2_sound salez6pChunk172_ok (t - 17200) (by omega) e he
                    rwa [show 17200 + (t - 17200) = t by omega] at this
      else
        if h8 : i < 202 then
          if h10 : i < 187 then
            if h12 : i < 180 then
              if h14 : i < 176 then
                if h16 : i < 174 then
                  obtain rfl : i = 173 := by omega
                  have := chunkOK2_sound salez6pChunk173_ok (t - 17300) (by omega) e he
                  rwa [show 17300 + (t - 17300) = t by omega] at this
                else
                  if h18 : i < 175 then
                    obtain rfl : i = 174 := by omega
                    have := chunkOK2_sound salez6pChunk174_ok (t - 17400) (by omega) e he
                    rwa [show 17400 + (t - 17400) = t by omega] at this
                  else
                    obtain rfl : i = 175 := by omega
                    have := chunkOK2_sound salez6pChunk175_ok (t - 17500) (by omega) e he
                    rwa [show 17500 + (t - 17500) = t by omega] at this
              else
                if h16 : i < 178 then
                  if h18 : i < 177 then
                    obtain rfl : i = 176 := by omega
                    have := chunkOK2_sound salez6pChunk176_ok (t - 17600) (by omega) e he
                    rwa [show 17600 + (t - 17600) = t by omega] at this
                  else
                    obtain rfl : i = 177 := by omega
                    have := chunkOK2_sound salez6pChunk177_ok (t - 17700) (by omega) e he
                    rwa [show 17700 + (t - 17700) = t by omega] at this
                else
                  if h18 : i < 179 then
                    obtain rfl : i = 178 := by omega
                    have := chunkOK2_sound salez6pChunk178_ok (t - 17800) (by omega) e he
                    rwa [show 17800 + (t - 17800) = t by omega] at this
                  else
                    obtain rfl : i = 179 := by omega
                    have := chunkOK2_sound salez6pChunk179_ok (t - 17900) (by omega) e he
                    rwa [show 17900 + (t - 17900) = t by omega] at this
            else
              if h14 : i < 183 then
                if h16 : i < 181 then
                  obtain rfl : i = 180 := by omega
                  have := chunkOK2_sound salez6pChunk180_ok (t - 18000) (by omega) e he
                  rwa [show 18000 + (t - 18000) = t by omega] at this
                else
                  if h18 : i < 182 then
                    obtain rfl : i = 181 := by omega
                    have := chunkOK2_sound salez6pChunk181_ok (t - 18100) (by omega) e he
                    rwa [show 18100 + (t - 18100) = t by omega] at this
                  else
                    obtain rfl : i = 182 := by omega
                    have := chunkOK2_sound salez6pChunk182_ok (t - 18200) (by omega) e he
                    rwa [show 18200 + (t - 18200) = t by omega] at this
              else
                if h16 : i < 185 then
                  if h18 : i < 184 then
                    obtain rfl : i = 183 := by omega
                    have := chunkOK2_sound salez6pChunk183_ok (t - 18300) (by omega) e he
                    rwa [show 18300 + (t - 18300) = t by omega] at this
                  else
                    obtain rfl : i = 184 := by omega
                    have := chunkOK2_sound salez6pChunk184_ok (t - 18400) (by omega) e he
                    rwa [show 18400 + (t - 18400) = t by omega] at this
                else
                  if h18 : i < 186 then
                    obtain rfl : i = 185 := by omega
                    have := chunkOK2_sound salez6pChunk185_ok (t - 18500) (by omega) e he
                    rwa [show 18500 + (t - 18500) = t by omega] at this
                  else
                    obtain rfl : i = 186 := by omega
                    have := chunkOK2_sound salez6pChunk186_ok (t - 18600) (by omega) e he
                    rwa [show 18600 + (t - 18600) = t by omega] at this
          else
            if h12 : i < 194 then
              if h14 : i < 190 then
                if h16 : i < 188 then
                  obtain rfl : i = 187 := by omega
                  have := chunkOK2_sound salez6pChunk187_ok (t - 18700) (by omega) e he
                  rwa [show 18700 + (t - 18700) = t by omega] at this
                else
                  if h18 : i < 189 then
                    obtain rfl : i = 188 := by omega
                    have := chunkOK2_sound salez6pChunk188_ok (t - 18800) (by omega) e he
                    rwa [show 18800 + (t - 18800) = t by omega] at this
                  else
                    obtain rfl : i = 189 := by omega
                    have := chunkOK2_sound salez6pChunk189_ok (t - 18900) (by omega) e he
                    rwa [show 18900 + (t - 18900) = t by omega] at this
              else
                if h16 : i < 192 then
                  if h18 : i < 191 then
                    obtain rfl : i = 190 := by omega
                    have := chunkOK2_sound salez6pChunk190_ok (t - 19000) (by omega) e he
                    rwa [show 19000 + (t - 19000) = t by omega] at this
                  else
                    obtain rfl : i = 191 := by omega
                    have := chunkOK2_sound salez6pChunk191_ok (t - 19100) (by omega) e he
                    rwa [show 19100 + (t - 19100) = t by omega] at this
                else
                  if h18 : i < 193 then
                    obtain rfl : i = 192 := by omega
                    have := chunkOK2_sound salez6pChunk192_ok (t - 19200) (by omega) e he
                    rwa [show 19200 + (t - 19200) = t by omega] at this
                  else
                    obtain rfl : i = 193 := by omega
                    have := chunkOK2_sound salez6pChunk193_ok (t - 19300) (by omega) e he
                    rwa [show 19300 + (t - 19300) = t by omega] at this
            else
              if h14 : i < 198 then
                if h16 : i < 196 then
                  if h18 : i < 195 then
                    obtain rfl : i = 194 := by omega
                    have := chunkOK2_sound salez6pChunk194_ok (t - 19400) (by omega) e he
                    rwa [show 19400 + (t - 19400) = t by omega] at this
                  else
                    obtain rfl : i = 195 := by omega
                    have := chunkOK2_sound salez6pChunk195_ok (t - 19500) (by omega) e he
                    rwa [show 19500 + (t - 19500) = t by omega] at this
                else
                  if h18 : i < 197 then
                    obtain rfl : i = 196 := by omega
                    have := chunkOK2_sound salez6pChunk196_ok (t - 19600) (by omega) e he
                    rwa [show 19600 + (t - 19600) = t by omega] at this
                  else
                    obtain rfl : i = 197 := by omega
                    have := chunkOK2_sound salez6pChunk197_ok (t - 19700) (by omega) e he
                    rwa [show 19700 + (t - 19700) = t by omega] at this
              else
                if h16 : i < 200 then
                  if h18 : i < 199 then
                    obtain rfl : i = 198 := by omega
                    have := chunkOK2_sound salez6pChunk198_ok (t - 19800) (by omega) e he
                    rwa [show 19800 + (t - 19800) = t by omega] at this
                  else
                    obtain rfl : i = 199 := by omega
                    have := chunkOK2_sound salez6pChunk199_ok (t - 19900) (by omega) e he
                    rwa [show 19900 + (t - 19900) = t by omega] at this
                else
                  if h18 : i < 201 then
                    obtain rfl : i = 200 := by omega
                    have := chunkOK2_sound salez6pChunk200_ok (t - 20000) (by omega) e he
                    rwa [show 20000 + (t - 20000) = t by omega] at this
                  else
                    obtain rfl : i = 201 := by omega
                    have := chunkOK2_sound salez6pChunk201_ok (t - 20100) (by omega) e he
                    rwa [show 20100 + (t - 20100) = t by omega] at this
        else
          if h10 : i < 216 then
            if h12 : i < 209 then
              if h14 : i < 205 then
                if h16 : i < 203 then
                  obtain rfl : i = 202 := by omega
                  have := chunkOK2_sound salez6pChunk202_ok (t - 20200) (by omega) e he
                  rwa [show 20200 + (t - 20200) = t by omega] at this
                else
                  if h18 : i < 204 then
                    obtain rfl : i = 203 := by omega
                    have := chunkOK2_sound salez6pChunk203_ok (t - 20300) (by omega) e he
                    rwa [show 20300 + (t - 20300) = t by omega] at this
                  else
                    obtain rfl : i = 204 := by omega
                    have := chunkOK2_sound salez6pChunk204_ok (t - 20400) (by omega) e he
                    rwa [show 20400 + (t - 20400) = t by omega] at this
              else
                if h16 : i < 207 then
                  if h18 : i < 206 then
                    obtain rfl : i = 205 := by omega
                    have := chunkOK2_sound salez6pChunk205_ok (t - 20500) (by omega) e he
                    rwa [show 20500 + (t - 20500) = t by omega] at this
                  else
                    obtain rfl : i = 206 := by omega
                    have := chunkOK2_sound salez6pChunk206_ok (t - 20600) (by omega) e he
                    rwa [show 20600 + (t - 20600) = t by omega] at this
                else
                  if h18 : i < 208 then
                    obtain rfl : i = 207 := by omega
                    have := chunkOK2_sound salez6pChunk207_ok (t - 20700) (by omega) e he
                    rwa [show 20700 + (t - 20700) = t by omega] at this
                  else
                    obtain rfl : i = 208 := by omega
                    have := chunkOK2_sound salez6pChunk208_ok (t - 20800) (by omega) e he
                    rwa [show 20800 + (t - 20800) = t by omega] at this
            else
              if h14 : i < 212 then
                if h16 : i < 210 then
                  obtain rfl : i = 209 := by omega
                  have := chunkOK2_sound salez6pChunk209_ok (t - 20900) (by omega) e he
                  rwa [show 20900 + (t - 20900) = t by omega] at this
                else
                  if h18 : i < 211 then
                    obtain rfl : i = 210 := by omega
                    have := chunkOK2_sound salez6pChunk210_ok (t - 21000) (by omega) e he
                    rwa [show 21000 + (t - 21000) = t by omega] at this
                  else
                    obtain rfl : i = 211 := by omega
                    have := chunkOK2_sound salez6pChunk211_ok (t - 21100) (by omega) e he
                    rwa [show 21100 + (t - 21100) = t by omega] at this
              else
                if h16 : i < 214 then
                  if h18 : i < 213 then
                    obtain rfl : i = 212 := by omega
                    have := chunkOK2_sound salez6pChunk212_ok (t - 21200) (by omega) e he
                    rwa [show 21200 + (t - 21200) = t by omega] at this
                  else
                    obtain rfl : i = 213 := by omega
                    have := chunkOK2_sound salez6pChunk213_ok (t - 21300) (by omega) e he
                    rwa [show 21300 + (t - 21300) = t by omega] at this
                else
                  if h18 : i < 215 then
                    obtain rfl : i = 214 := by omega
                    have := chunkOK2_sound salez6pChunk214_ok (t - 21400) (by omega) e he
                    rwa [show 21400 + (t - 21400) = t by omega] at this
                  else
                    obtain rfl : i = 215 := by omega
                    have := chunkOK2_sound salez6pChunk215_ok (t - 21500) (by omega) e he
                    rwa [show 21500 + (t - 21500) = t by omega] at this
          else
            if h12 : i < 223 then
              if h14 : i < 219 then
                if h16 : i < 217 then
                  obtain rfl : i = 216 := by omega
                  have := chunkOK2_sound salez6pChunk216_ok (t - 21600) (by omega) e he
                  rwa [show 21600 + (t - 21600) = t by omega] at this
                else
                  if h18 : i < 218 then
                    obtain rfl : i = 217 := by omega
                    have := chunkOK2_sound salez6pChunk217_ok (t - 21700) (by omega) e he
                    rwa [show 21700 + (t - 21700) = t by omega] at this
                  else
                    obtain rfl : i = 218 := by omega
                    have := chunkOK2_sound salez6pChunk218_ok (t - 21800) (by omega) e he
                    rwa [show 21800 + (t - 21800) = t by omega] at this
              else
                if h16 : i < 221 then
                  if h18 : i < 220 then
                    obtain rfl : i = 219 := by omega
                    have := chunkOK2_sound salez6pChunk219_ok (t - 21900) (by omega) e he
                    rwa [show 21900 + (t - 21900) = t by omega] at this
                  else
                    obtain rfl : i = 220 := by omega
                    have := chunkOK2_sound salez6pChunk220_ok (t - 22000) (by omega) e he
                    rwa [show 22000 + (t - 22000) = t by omega] at this
                else
                  if h18 : i < 222 then
                    obtain rfl : i = 221 := by omega
                    have := chunkOK2_sound salez6pChunk221_ok (t - 22100) (by omega) e he
                    rwa [show 22100 + (t - 22100) = t by omega] at this
                  else
                    obtain rfl : i = 222 := by omega
                    have := chunkOK2_sound salez6pChunk222_ok (t - 22200) (by omega) e he
                    rwa [show 22200 + (t - 22200) = t by omega] at this
            else
              if h14 : i < 227 then
                if h16 : i < 225 then
                  if h18 : i < 224 then
                    obtain rfl : i = 223 := by omega
                    have := chunkOK2_sound salez6pChunk223_ok (t - 22300) (by omega) e he
                    rwa [show 22300 + (t - 22300) = t by omega] at this
                  else
                    obtain rfl : i = 224 := by omega
                    have := chunkOK2_sound salez6pChunk224_ok (t - 22400) (by omega) e he
                    rwa [show 22400 + (t - 22400) = t by omega] at this
                else
                  if h18 : i < 226 then
                    obtain rfl : i = 225 := by omega
                    have := chunkOK2_sound salez6pChunk225_ok (t - 22500) (by omega) e he
                    rwa [show 22500 + (t - 22500) = t by omega] at this
                  else
                    obtain rfl : i = 226 := by omega
                    have := chunkOK2_sound salez6pChunk226_ok (t - 22600) (by omega) e he
                    rwa [show 22600 + (t - 22600) = t by omega] at this
              else
                if h16 : i < 229 then
                  if h18 : i < 228 then
                    obtain rfl : i = 227 := by omega
                    have := chunkOK2_sound salez6pChunk227_ok (t - 22700) (by omega) e he
                    rwa [show 22700 + (t - 22700) = t by omega] at this
                  else
                    obtain rfl : i = 228 := by omega
                    have := chunkOK2_sound salez6pChunk228_ok (t - 22800) (by omega) e he
                    rwa [show 22800 + (t - 22800) = t by omega] at this
                else
                  if h18 : i < 230 then
                    obtain rfl : i = 229 := by omega
                    have := chunkOK2_sound salez6pChunk229_ok (t - 22900) (by omega) e he
                    rwa [show 22900 + (t - 22900) = t by omega] at this
                  else
                    obtain rfl : i = 230 := by omega
                    have := chunkOK2_sound salez6pChunk230_ok (t - 23000) (by omega) e he
                    rwa [show 23000 + (t - 23000) = t by omega] at this
  else
    if h4 : i < 346 then
      if h6 : i < 288 then
        if h8 : i < 259 then
          if h10 : i < 245 then
            if h12 : i < 238 then
              if h14 : i < 234 then
                if h16 : i < 232 then
                  obtain rfl : i = 231 := by omega
                  have := chunkOK2_sound salez6pChunk231_ok (t - 23100) (by omega) e he
                  rwa [show 23100 + (t - 23100) = t by omega] at this
                else
                  if h18 : i < 233 then
                    obtain rfl : i = 232 := by omega
                    have := chunkOK2_sound salez6pChunk232_ok (t - 23200) (by omega) e he
                    rwa [show 23200 + (t - 23200) = t by omega] at this
                  else
                    obtain rfl : i = 233 := by omega
                    have := chunkOK2_sound salez6pChunk233_ok (t - 23300) (by omega) e he
                    rwa [show 23300 + (t - 23300) = t by omega] at this
              else
                if h16 : i < 236 then
                  if h18 : i < 235 then
                    obtain rfl : i = 234 := by omega
                    have := chunkOK2_sound salez6pChunk234_ok (t - 23400) (by omega) e he
                    rwa [show 23400 + (t - 23400) = t by omega] at this
                  else
                    obtain rfl : i = 235 := by omega
                    have := chunkOK2_sound salez6pChunk235_ok (t - 23500) (by omega) e he
                    rwa [show 23500 + (t - 23500) = t by omega] at this
                else
                  if h18 : i < 237 then
                    obtain rfl : i = 236 := by omega
                    have := chunkOK2_sound salez6pChunk236_ok (t - 23600) (by omega) e he
                    rwa [show 23600 + (t - 23600) = t by omega] at this
                  else
                    obtain rfl : i = 237 := by omega
                    have := chunkOK2_sound salez6pChunk237_ok (t - 23700) (by omega) e he
                    rwa [show 23700 + (t - 23700) = t by omega] at this
            else
              if h14 : i < 241 then
                if h16 : i < 239 then
                  obtain rfl : i = 238 := by omega
                  have := chunkOK2_sound salez6pChunk238_ok (t - 23800) (by omega) e he
                  rwa [show 23800 + (t - 23800) = t by omega] at this
                else
                  if h18 : i < 240 then
                    obtain rfl : i = 239 := by omega
                    have := chunkOK2_sound salez6pChunk239_ok (t - 23900) (by omega) e he
                    rwa [show 23900 + (t - 23900) = t by omega] at this
                  else
                    obtain rfl : i = 240 := by omega
                    have := chunkOK2_sound salez6pChunk240_ok (t - 24000) (by omega) e he
                    rwa [show 24000 + (t - 24000) = t by omega] at this
              else
                if h16 : i < 243 then
                  if h18 : i < 242 then
                    obtain rfl : i = 241 := by omega
                    have := chunkOK2_sound salez6pChunk241_ok (t - 24100) (by omega) e he
                    rwa [show 24100 + (t - 24100) = t by omega] at this
                  else
                    obtain rfl : i = 242 := by omega
                    have := chunkOK2_sound salez6pChunk242_ok (t - 24200) (by omega) e he
                    rwa [show 24200 + (t - 24200) = t by omega] at this
                else
                  if h18 : i < 244 then
                    obtain rfl : i = 243 := by omega
                    have := chunkOK2_sound salez6pChunk243_ok (t - 24300) (by omega) e he
                    rwa [show 24300 + (t - 24300) = t by omega] at this
                  else
                    obtain rfl : i = 244 := by omega
                    have := chunkOK2_sound salez6pChunk244_ok (t - 24400) (by omega) e he
                    rwa [show 24400 + (t - 24400) = t by omega] at this
          else
            if h12 : i < 252 then
              if h14 : i < 248 then
                if h16 : i < 246 then
                  obtain rfl : i = 245 := by omega
                  have := chunkOK2_sound salez6pChunk245_ok (t - 24500) (by omega) e he
                  rwa [show 24500 + (t - 24500) = t by omega] at this
                else
                  if h18 : i < 247 then
                    obtain rfl : i = 246 := by omega
                    have := chunkOK2_sound salez6pChunk246_ok (t - 24600) (by omega) e he
                    rwa [show 24600 + (t - 24600) = t by omega] at this
                  else
                    obtain rfl : i = 247 := by omega
                    have := chunkOK2_sound salez6pChunk247_ok (t - 24700) (by omega) e he
                    rwa [show 24700 + (t - 24700) = t by omega] at this
              else
                if h16 : i < 250 then
                  if h18 : i < 249 then
                    obtain rfl : i = 248 := by omega
                    have := chunkOK2_sound salez6pChunk248_ok (t - 24800) (by omega) e he
                    rwa [show 24800 + (t - 24800) = t by omega] at this
                  else
                    obtain rfl : i = 249 := by omega
                    have := chunkOK2_sound salez6pChunk249_ok (t - 24900) (by omega) e he
                    rwa [show 24900 + (t - 24900) = t by omega] at this
                else
                  if h18 : i < 251 then
                    obtain rfl : i = 250 := by omega
                    have := chunkOK2_sound salez6pChunk250_ok (t - 25000) (by omega) e he
                    rwa [show 25000 + (t - 25000) = t by omega] at this
                  else
                    obtain rfl : i = 251 := by omega
                    have := chunkOK2_sound salez6pChunk251_ok (t - 25100) (by omega) e he
                    rwa [show 25100 + (t - 25100) = t by omega] at this
            else
              if h14 : i < 255 then
                if h16 : i < 253 then
                  obtain rfl : i = 252 := by omega
                  have := chunkOK2_sound salez6pChunk252_ok (t - 25200) (by omega) e he
                  rwa [show 25200 + (t - 25200) = t by omega] at this
                else
                  if h18 : i < 254 then
                    obtain rfl : i = 253 := by omega
                    have := chunkOK2_sound salez6pChunk253_ok (t - 25300) (by omega) e he
                    rwa [show 25300 + (t - 25300) = t by omega] at this
                  else
                    obtain rfl : i = 254 := by omega
                    have := chunkOK2_sound salez6pChunk254_ok (t - 25400) (by omega) e he
                    rwa [show 25400 + (t - 25400) = t by omega] at this
              else
                if h16 : i < 257 then
                  if h18 : i < 256 then
                    obtain rfl : i = 255 := by omega
                    have := chunkOK2_sound salez6pChunk255_ok (t - 25500) (by omega) e he
                    rwa [show 25500 + (t - 25500) = t by omega] at this
                  else
                    obtain rfl : i = 256 := by omega
                    have := chunkOK2_sound salez6pChunk256_ok (t - 25600) (by omega) e he
                    rwa [show 25600 + (t - 25600) = t by omega] at this
                else
                  if h18 : i < 258 then
                    obtain rfl : i = 257 := by omega
                    have := chunkOK2_sound salez6pChunk257_ok (t - 25700) (by omega) e he
                    rwa [show 25700 + (t - 25700) = t by omega] at this
                  else
                    obtain rfl : i = 258 := by omega
                    have := chunkOK2_sound salez6pChunk258_ok (t - 25800) (by omega) e he
                    rwa [show 25800 + (t - 25800) = t by omega] at this
        else
          if h10 : i < 273 then
            if h12 : i < 266 then
              if h14 : i < 262 then
                if h16 : i < 260 then
                  obtain rfl : i = 259 := by omega
                  have := chunkOK2_sound salez6pChunk259_ok (t - 25900) (by omega) e he
                  rwa [show 25900 + (t - 25900) = t by omega] at this
                else
                  if h18 : i < 261 then
                    obtain rfl : i = 260 := by omega
                    have := chunkOK2_sound salez6pChunk260_ok (t - 26000) (by omega) e he
                    rwa [show 26000 + (t - 26000) = t by omega] at this
                  else
                    obtain rfl : i = 261 := by omega
                    have := chunkOK2_sound salez6pChunk261_ok (t - 26100) (by omega) e he
                    rwa [show 26100 + (t - 26100) = t by omega] at this
              else
                if h16 : i < 264 then
                  if h18 : i < 263 then
                    obtain rfl : i = 262 := by omega
                    have := chunkOK2_sound salez6pChunk262_ok (t - 26200) (by omega) e he
                    rwa [show 26200 + (t - 26200) = t by omega] at this
                  else
                    obtain rfl : i = 263 := by omega
                    have := chunkOK2_sound salez6pChunk263_ok (t - 26300) (by omega) e he
                    rwa [show 26300 + (t - 26300) = t by omega] at this
                else
                  if h18 : i < 265 then
                    obtain rfl : i = 264 := by omega
                    have := chunkOK2_sound salez6pChunk264_ok (t - 26400) (by omega) e he
                    rwa [show 26400 + (t - 26400) = t by omega] at this
                  else
                    obtain rfl : i = 265 := by omega
                    have := chunkOK2_sound salez6pChunk265_ok (t - 26500) (by omega) e he
                    rwa [show 26500 + (t - 26500) = t by omega] at this
            else
              if h14 : i < 269 then
                if h16 : i < 267 then
                  obtain rfl : i = 266 := by omega
                  have := chunkOK2_sound salez6pChunk266_ok (t - 26600) (by omega) e he
                  rwa [show 26600 + (t - 26600) = t by omega] at this
                else
                  if h18 : i < 268 then
                    obtain rfl : i = 267 := by omega
                    have := chunkOK2_sound salez6pChunk267_ok (t - 26700) (by omega) e he
                    rwa [show 26700 + (t - 26700) = t by omega] at this
                  else
                    obtain rfl : i = 268 := by omega
                    have := chunkOK2_sound salez6pChunk268_ok (t - 26800) (by omega) e he
                    rwa [show 26800 + (t - 26800) = t by omega] at this
              else
                if h16 : i < 271 then
                  if h18 : i < 270 then
                    obtain rfl : i = 269 := by omega
                    have := chunkOK2_sound salez6pChunk269_ok (t - 26900) (by omega) e he
                    rwa [show 26900 + (t - 26900) = t by omega] at this
                  else
                    obtain rfl : i = 270 := by omega
                    have := chunkOK2_sound salez6pChunk270_ok (t - 27000) (by omega) e he
                    rwa [show 27000 + (t - 27000) = t by omega] at this
                else
                  if h18 : i < 272 then
                    obtain rfl : i = 271 := by omega
                    have := chunkOK2_sound salez6pChunk271_ok (t - 27100) (by omega) e he
                    rwa [show 27100 + (t - 27100) = t by omega] at this
                  else
                    obtain rfl : i = 272 := by omega
                    have := chunkOK2_sound salez6pChunk272_ok (t - 27200) (by omega) e he
                    rwa [show 27200 + (t - 27200) = t by omega] at this
          else
            if h12 : i < 280 then
              if h14 : i < 276 then
                if h16 : i < 274 then
                  obtain rfl : i = 273 := by omega
                  have := chunkOK2_sound salez6pChunk273_ok (t - 27300) (by omega) e he
                  rwa [show 27300 + (t - 27300) = t by omega] at this
                else
                  if h18 : i < 275 then
                    obtain rfl : i = 274 := by omega
                    have := chunkOK2_sound salez6pChunk274_ok (t - 27400) (by omega) e he
                    rwa [show 27400 + (t - 27400) = t by omega] at this
                  else
                    obtain rfl : i = 275 := by omega
                    have := chunkOK2_sound salez6pChunk275_ok (t - 27500) (by omega) e he
                    rwa [show 27500 + (t - 27500) = t by omega] at this
              else
                if h16 : i < 278 then
                  if h18 : i < 277 then
                    obtain rfl : i = 276 := by omega
                    have := chunkOK2_sound salez6pChunk276_ok (t - 27600) (by omega) e he
                    rwa [show 27600 + (t - 27600) = t by omega] at this
                  else
                    obtain rfl : i = 277 := by omega
                    have := chunkOK2_sound salez6pChunk277_ok (t - 27700) (by omega) e he
                    rwa [show 27700 + (t - 27700) = t by omega] at this
                else
                  if h18 : i < 279 then
                    obtain rfl : i = 278 := by omega
                    have := chunkOK2_sound salez6pChunk278_ok (t - 27800) (by omega) e he
                    rwa [show 27800 + (t - 27800) = t by omega] at this
                  else
                    obtain rfl : i = 279 := by omega
                    have := chunkOK2_sound salez6pChunk279_ok (t - 27900) (by omega) e he
                    rwa [show 27900 + (t - 27900) = t by omega] at this
            else
              if h14 : i < 284 then
                if h16 : i < 282 then
                  if h18 : i < 281 then
                    obtain rfl : i = 280 := by omega
                    have := chunkOK2_sound salez6pChunk280_ok (t - 28000) (by omega) e he
                    rwa [show 28000 + (t - 28000) = t by omega] at this
                  else
                    obtain rfl : i = 281 := by omega
                    have := chunkOK2_sound salez6pChunk281_ok (t - 28100) (by omega) e he
                    rwa [show 28100 + (t - 28100) = t by omega] at this
                else
                  if h18 : i < 283 then
                    obtain rfl : i = 282 := by omega
                    have := chunkOK2_sound salez6pChunk282_ok (t - 28200) (by omega) e he
                    rwa [show 28200 + (t - 28200) = t by omega] at this
                  else
                    obtain rfl : i = 283 := by omega
                    have := chunkOK2_sound salez6pChunk283_ok (t - 28300) (by omega) e he
                    rwa [show 28300 + (t - 28300) = t by omega] at this
              else
                if h16 : i < 286 then
                  if h18 : i < 285 then
                    obtain rfl : i = 284 := by omega
                    have := chunkOK2_sound salez6pChunk284_ok (t - 28400) (by omega) e he
                    rwa [show 28400 + (t - 28400) = t by omega] at this
                  else
                    obtain rfl : i = 285 := by omega
                    have := chunkOK2_sound salez6pChunk285_ok (t - 28500) (by omega) e he
                    rwa [show 28500 + (t - 28500) = t by omega] at this
                else
                  if h18 : i < 287 then
                    obtain rfl : i = 286 := by omega
                    have := chunkOK2_sound salez6pChunk286_ok (t - 28600) (by omega) e he
                    rwa [show 28600 + (t - 28600) = t by omega] at this
                  else
                    obtain rfl : i = 287 := by omega
                    have := chunkOK2_sound salez6pChunk287_ok (t - 28700) (by omega) e he
                    rwa [show 28700 + (t - 28700) = t by omega] at this
      else
        if h8 : i < 317 then
          if h10 : i < 302 then
            if h12 : i < 295 then
              if h14 : i < 291 then
                if h16 : i < 289 then
                  obtain rfl : i = 288 := by omega
                  have := chunkOK2_sound salez6pChunk288_ok (t - 28800) (by omega) e he
                  rwa [show 28800 + (t - 28800) = t by omega] at this
                else
                  if h18 : i < 290 then
                    obtain rfl : i = 289 := by omega
                    have := chunkOK2_sound salez6pChunk289_ok (t - 28900) (by omega) e he
                    rwa [show 28900 + (t - 28900) = t by omega] at this
                  else
                    obtain rfl : i = 290 := by omega
                    have := chunkOK2_sound salez6pChunk290_ok (t - 29000) (by omega) e he
                    rwa [show 29000 + (t - 29000) = t by omega] at this
              else
                if h16 : i < 293 then
                  if h18 : i < 292 then
                    obtain rfl : i = 291 := by omega
                    have := chunkOK2_sound salez6pChunk291_ok (t - 29100) (by omega) e he
                    rwa [show 29100 + (t - 29100) = t by omega] at this
                  else
                    obtain rfl : i = 292 := by omega
                    have := chunkOK2_sound salez6pChunk292_ok (t - 29200) (by omega) e he
                    rwa [show 29200 + (t - 29200) = t by omega] at this
                else
                  if h18 : i < 294 then
                    obtain rfl : i = 293 := by omega
                    have := chunkOK2_sound salez6pChunk293_ok (t - 29300) (by omega) e he
                    rwa [show 29300 + (t - 29300) = t by omega] at this
                  else
                    obtain rfl : i = 294 := by omega
                    have := chunkOK2_sound salez6pChunk294_ok (t - 29400) (by omega) e he
                    rwa [show 29400 + (t - 29400) = t by omega] at this
            else
              if h14 : i < 298 then
                if h16 : i < 296 then
                  obtain rfl : i = 295 := by omega
                  have := chunkOK2_sound salez6pChunk295_ok (t - 29500) (by omega) e he
                  rwa [show 29500 + (t - 29500) = t by omega] at this
                else
                  if h18 : i < 297 then
                    obtain rfl : i = 296 := by omega
                    have := chunkOK2_sound salez6pChunk296_ok (t - 29600) (by omega) e he
                    rwa [show 29600 + (t - 29600) = t by omega] at this
                  else
                    obtain rfl : i = 297 := by omega
                    have := chunkOK2_sound salez6pChunk297_ok (t - 29700) (by omega) e he
                    rwa [show 29700 + (t - 29700) = t by omega] at this
              else
                if h16 : i < 300 then
                  if h18 : i < 299 then
                    obtain rfl : i = 298 := by omega
                    have := chunkOK2_sound salez6pChunk298_ok (t - 29800) (by omega) e he
                    rwa [show 29800 + (t - 29800) = t by omega] at this
                  else
                    obtain rfl : i = 299 := by omega
                    have := chunkOK2_sound salez6pChunk299_ok (t - 29900) (by omega) e he
                    rwa [show 29900 + (t - 29900) = t by omega] at this
                else
                  if h18 : i < 301 then
                    obtain rfl : i = 300 := by omega
                    have := chunkOK2_sound salez6pChunk300_ok (t - 30000) (by omega) e he
                    rwa [show 30000 + (t - 30000) = t by omega] at this
                  else
                    obtain rfl : i = 301 := by omega
                    have := chunkOK2_sound salez6pChunk301_ok (t - 30100) (by omega) e he
                    rwa [show 30100 + (t - 30100) = t by omega] at this
          else
            if h12 : i < 309 then
              if h14 : i < 305 then
                if h16 : i < 303 then
                  obtain rfl : i = 302 := by omega
                  have := chunkOK2_sound salez6pChunk302_ok (t - 30200) (by omega) e he
                  rwa [show 30200 + (t - 30200) = t by omega] at this
                else
                  if h18 : i < 304 then
                    obtain rfl : i = 303 := by omega
                    have := chunkOK2_sound salez6pChunk303_ok (t - 30300) (by omega) e he
                    rwa [show 30300 + (t - 30300) = t by omega] at this
                  else
                    obtain rfl : i = 304 := by omega
                    have := chunkOK2_sound salez6pChunk304_ok (t - 30400) (by omega) e he
                    rwa [show 30400 + (t - 30400) = t by omega] at this
              else
                if h16 : i < 307 then
                  if h18 : i < 306 then
                    obtain rfl : i = 305 := by omega
                    have := chunkOK2_sound salez6pChunk305_ok (t - 30500) (by omega) e he
                    rwa [show 30500 + (t - 30500) = t by omega] at this
                  else
                    obtain rfl : i = 306 := by omega
                    have := chunkOK2_sound salez6pChunk306_ok (t - 30600) (by omega) e he
                    rwa [show 30600 + (t - 30600) = t by omega] at this
                else
                  if h18 : i < 308 then
                    obtain rfl : i = 307 := by omega
                    have := chunkOK2_sound salez6pChunk307_ok (t - 30700) (by omega) e he
                    rwa [show 30700 + (t - 30700) = t by omega] at this
                  else
                    obtain rfl : i = 308 := by omega
                    have := chunkOK2_sound salez6pChunk308_ok (t - 30800) (by omega) e he
                    rwa [show 30800 + (t - 30800) = t by omega] at this
            else
              if h14 : i < 313 then
                if h16 : i < 311 then
                  if h18 : i < 310 then
                    obtain rfl : i = 309 := by omega
                    have := chunkOK2_sound salez6pChunk309_ok (t - 30900) (by omega) e he
                    rwa [show 30900 + (t - 30900) = t by omega] at this
                  else
                    obtain rfl : i = 310 := by omega
                    have := chunkOK2_sound salez6pChunk310_ok (t - 31000) (by omega) e he
                    rwa [show 31000 + (t - 31000) = t by omega] at this
                else
                  if h18 : i < 312 then
                    obtain rfl : i = 311 := by omega
                    have := chunkOK2_sound salez6pChunk311_ok (t - 31100) (by omega) e he
                    rwa [show 31100 + (t - 31100) = t by omega] at this
                  else
                    obtain rfl : i = 312 := by omega
                    have := chunkOK2_sound salez6pChunk312_ok (t - 31200) (by omega) e he
                    rwa [show 31200 + (t - 31200) = t by omega] at this
              else
                if h16 : i < 315 then
                  if h18 : i < 314 then
                    obtain rfl : i = 313 := by omega
                    have := chunkOK2_sound salez6pChunk313_ok (t - 31300) (by omega) e he
                    rwa [show 31300 + (t - 31300) = t by omega] at this
                  else
                    obtain rfl : i = 314 := by omega
                    have := chunkOK2_sound salez6pChunk314_ok (t - 31400) (by omega) e he
                    rwa [show 31400 + (t - 31400) = t by omega] at this
                else
                  if h18 : i < 316 then
                    obtain rfl : i = 315 := by omega
                    have := chunkOK2_sound salez6pChunk315_ok (t - 31500) (by omega) e he
                    rwa [show 31500 + (t - 31500) = t by omega] at this
                  else
                    obtain rfl : i = 316 := by omega
                    have := chunkOK2_sound salez6pChunk316_ok (t - 31600) (by omega) e he
                    rwa [show 31600 + (t - 31600) = t by omega] at this
        else
          if h10 : i < 331 then
            if h12 : i < 324 then
              if h14 : i < 320 then
                if h16 : i < 318 then
                  obtain rfl : i = 317 := by omega
                  have := chunkOK2_sound salez6pChunk317_ok (t - 31700) (by omega) e he
                  rwa [show 31700 + (t - 31700) = t by omega] at this
                else
                  if h18 : i < 319 then
                    obtain rfl : i = 318 := by omega
                    have := chunkOK2_sound salez6pChunk318_ok (t - 31800) (by omega) e he
                    rwa [show 31800 + (t - 31800) = t by omega] at this
                  else
                    obtain rfl : i = 319 := by omega
                    have := chunkOK2_sound salez6pChunk319_ok (t - 31900) (by omega) e he
                    rwa [show 31900 + (t - 31900) = t by omega] at this
              else
                if h16 : i < 322 then
                  if h18 : i < 321 then
                    obtain rfl : i = 320 := by omega
                    have := chunkOK2_sound salez6pChunk320_ok (t - 32000) (by omega) e he
                    rwa [show 32000 + (t - 32000) = t by omega] at this
                  else
                    obtain rfl : i = 321 := by omega
                    have := chunkOK2_sound salez6pChunk321_ok (t - 32100) (by omega) e he
                    rwa [show 32100 + (t - 32100) = t by omega] at this
                else
                  if h18 : i < 323 then
                    obtain rfl : i = 322 := by omega
                    have := chunkOK2_sound salez6pChunk322_ok (t - 32200) (by omega) e he
                    rwa [show 32200 + (t - 32200) = t by omega] at this
                  else
                    obtain rfl : i = 323 := by omega
                    have := chunkOK2_sound salez6pChunk323_ok (t - 32300) (by omega) e he
                    rwa [show 32300 + (t - 32300) = t by omega] at this
            else
              if h14 : i < 327 then
                if h16 : i < 325 then
                  obtain rfl : i = 324 := by omega
                  have := chunkOK2_sound salez6pChunk324_ok (t - 32400) (by omega) e he
                  rwa [show 32400 + (t - 32400) = t by omega] at this
                else
                  if h18 : i < 326 then
                    obtain rfl : i = 325 := by omega
                    have := chunkOK2_sound salez6pChunk325_ok (t - 32500) (by omega) e he
                    rwa [show 32500 + (t - 32500) = t by omega] at this
                  else
                    obtain rfl : i = 326 := by omega
                    have := chunkOK2_sound salez6pChunk326_ok (t - 32600) (by omega) e he
                    rwa [show 32600 + (t - 32600) = t by omega] at this
              else
                if h16 : i < 329 then
                  if h18 : i < 328 then
                    obtain rfl : i = 327 := by omega
                    have := chunkOK2_sound salez6pChunk327_ok (t - 32700) (by omega) e he
                    rwa [show 32700 + (t - 32700) = t by omega] at this
                  else
                    obtain rfl : i = 328 := by omega
                    have := chunkOK2_sound salez6pChunk328_ok (t - 32800) (by omega) e he
                    rwa [show 32800 + (t - 32800) = t by omega] at this
                else
                  if h18 : i < 330 then
                    obtain rfl : i = 329 := by omega
                    have := chunkOK2_sound salez6pChunk329_ok (t - 32900) (by omega) e he
                    rwa [show 32900 + (t - 32900) = t by omega] at this
                  else
                    obtain rfl : i = 330 := by omega
                    have := chunkOK2_sound salez6pChunk330_ok (t - 33000) (by omega) e he
                    rwa [show 33000 + (t - 33000) = t by omega] at this
          else
            if h12 : i < 338 then
              if h14 : i < 334 then
                if h16 : i < 332 then
                  obtain rfl : i = 331 := by omega
                  have := chunkOK2_sound salez6pChunk331_ok (t - 33100) (by omega) e he
                  rwa [show 33100 + (t - 33100) = t by omega] at this
                else
                  if h18 : i < 333 then
                    obtain rfl : i = 332 := by omega
                    have := chunkOK2_sound salez6pChunk332_ok (t - 33200) (by omega) e he
                    rwa [show 33200 + (t - 33200) = t by omega] at this
                  else
                    obtain rfl : i = 333 := by omega
                    have := chunkOK2_sound salez6pChunk333_ok (t - 33300) (by omega) e he
                    rwa [show 33300 + (t - 33300) = t by omega] at this
              else
                if h16 : i < 336 then
                  if h18 : i < 335 then
                    obtain rfl : i = 334 := by omega
                    have := chunkOK2_sound salez6pChunk334_ok (t - 33400) (by omega) e he
                    rwa [show 33400 + (t - 33400) = t by omega] at this
                  else
                    obtain rfl : i = 335 := by omega
                    have := chunkOK2_sound salez6pChunk335_ok (t - 33500) (by omega) e he
                    rwa [show 33500 + (t - 33500) = t by omega] at this
                else
                  if h18 : i < 337 then
                    obtain rfl : i = 336 := by omega
                    have := chunkOK2_sound salez6pChunk336_ok (t - 33600) (by omega) e he
                    rwa [show 33600 + (t - 33600) = t by omega] at this
                  else
                    obtain rfl : i = 337 := by omega
                    have := chunkOK2_sound salez6pChunk337_ok (t - 33700) (by omega) e he
                    rwa [show 33700 + (t - 33700) = t by omega] at this
            else
              if h14 : i < 342 then
                if h16 : i < 340 then
                  if h18 : i < 339 then
                    obtain rfl : i = 338 := by omega
                    have := chunkOK2_sound salez6pChunk338_ok (t - 33800) (by omega) e he
                    rwa [show 33800 + (t - 33800) = t by omega] at this
                  else
                    obtain rfl : i = 339 := by omega
                    have := chunkOK2_sound salez6pChunk339_ok (t - 33900) (by omega) e he
                    rwa [show 33900 + (t - 33900) = t by omega] at this
                else
                  if h18 : i < 341 then
                    obtain rfl : i = 340 := by omega
                    have := chunkOK2_sound salez6pChunk340_ok (t - 34000) (by omega) e he
                    rwa [show 34000 + (t - 34000) = t by omega] at this
                  else
                    obtain rfl : i = 341 := by omega
                    have := chunkOK2_sound salez6pChunk341_ok (t - 34100) (by omega) e he
                    rwa [show 34100 + (t - 34100) = t by omega] at this
              else
                if h16 : i < 344 then
                  if h18 : i < 343 then
                    obtain rfl : i = 342 := by omega
                    have := chunkOK2_sound salez6pChunk342_ok (t - 34200) (by omega) e he
                    rwa [show 34200 + (t - 34200) = t by omega] at this
                  else
                    obtain rfl : i = 343 := by omega
                    have := chunkOK2_sound salez6pChunk343_ok (t - 34300) (by omega) e he
                    rwa [show 34300 + (t - 34300) = t by omega] at this
                else
                  if h18 : i < 345 then
                    obtain rfl : i = 344 := by omega
                    have := chunkOK2_sound salez6pChunk344_ok (t - 34400) (by omega) e he
                    rwa [show 34400 + (t - 34400) = t by omega] at this
                  else
                    obtain rfl : i = 345 := by omega
                    have := chunkOK2_sound salez6pChunk345_ok (t - 34500) (by omega) e he
                    rwa [show 34500 + (t - 34500) = t by omega] at this
    else
      if h6 : i < 404 then
        if h8 : i < 375 then
          if h10 : i < 360 then
            if h12 : i < 353 then
              if h14 : i < 349 then
                if h16 : i < 347 then
                  obtain rfl : i = 346 := by omega
                  have := chunkOK2_sound salez6pChunk346_ok (t - 34600) (by omega) e he
                  rwa [show 34600 + (t - 34600) = t by omega] at this
                else
                  if h18 : i < 348 then
                    obtain rfl : i = 347 := by omega
                    have := chunkOK2_sound salez6pChunk347_ok (t - 34700) (by omega) e he
                    rwa [show 34700 + (t - 34700) = t by omega] at this
                  else
                    obtain rfl : i = 348 := by omega
                    have := chunkOK2_sound salez6pChunk348_ok (t - 34800) (by omega) e he
                    rwa [show 34800 + (t - 34800) = t by omega] at this
              else
                if h16 : i < 351 then
                  if h18 : i < 350 then
                    obtain rfl : i = 349 := by omega
                    have := chunkOK2_sound salez6pChunk349_ok (t - 34900) (by omega) e he
                    rwa [show 34900 + (t - 34900) = t by omega] at this
                  else
                    obtain rfl : i = 350 := by omega
                    have := chunkOK2_sound salez6pChunk350_ok (t - 35000) (by omega) e he
                    rwa [show 35000 + (t - 35000) = t by omega] at this
                else
                  if h18 : i < 352 then
                    obtain rfl : i = 351 := by omega
                    have := chunkOK2_sound salez6pChunk351_ok (t - 35100) (by omega) e he
                    rwa [show 35100 + (t - 35100) = t by omega] at this
                  else
                    obtain rfl : i = 352 := by omega
                    have := chunkOK2_sound salez6pChunk352_ok (t - 35200) (by omega) e he
                    rwa [show 35200 + (t - 35200) = t by omega] at this
            else
              if h14 : i < 356 then
                if h16 : i < 354 then
                  obtain rfl : i = 353 := by omega
                  have := chunkOK2_sound salez6pChunk353_ok (t - 35300) (by omega) e he
                  rwa [show 35300 + (t - 35300) = t by omega] at this
                else
                  if h18 : i < 355 then
                    obtain rfl : i = 354 := by omega
                    have := chunkOK2_sound salez6pChunk354_ok (t - 35400) (by omega) e he
                    rwa [show 35400 + (t - 35400) = t by omega] at this
                  else
                    obtain rfl : i = 355 := by omega
                    have := chunkOK2_sound salez6pChunk355_ok (t - 35500) (by omega) e he
                    rwa [show 35500 + (t - 35500) = t by omega] at this
              else
                if h16 : i < 358 then
                  if h18 : i < 357 then
                    obtain rfl : i = 356 := by omega
                    have := chunkOK2_sound salez6pChunk356_ok (t - 35600) (by omega) e he
                    rwa [show 35600 + (t - 35600) = t by omega] at this
                  else
                    obtain rfl : i = 357 := by omega
                    have := chunkOK2_sound salez6pChunk357_ok (t - 35700) (by omega) e he
                    rwa [show 35700 + (t - 35700) = t by omega] at this
                else
                  if h18 : i < 359 then
                    obtain rfl : i = 358 := by omega
                    have := chunkOK2_sound salez6pChunk358_ok (t - 35800) (by omega) e he
                    rwa [show 35800 + (t - 35800) = t by omega] at this
                  else
                    obtain rfl : i = 359 := by omega
                    have := chunkOK2_sound salez6pChunk359_ok (t - 35900) (by omega) e he
                    rwa [show 35900 + (t - 35900) = t by omega] at this
          else
            if h12 : i < 367 then
              if h14 : i < 363 then
                if h16 : i < 361 then
                  obtain rfl : i = 360 := by omega
                  have := chunkOK2_sound salez6pChunk360_ok (t - 36000) (by omega) e he
                  rwa [show 36000 + (t - 36000) = t by omega] at this
                else
                  if h18 : i < 362 then
                    obtain rfl : i = 361 := by omega
                    have := chunkOK2_sound salez6pChunk361_ok (t - 36100) (by omega) e he
                    rwa [show 36100 + (t - 36100) = t by omega] at this
                  else
                    obtain rfl : i = 362 := by omega
                    have := chunkOK2_sound salez6pChunk362_ok (t - 36200) (by omega) e he
                    rwa [show 36200 + (t - 36200) = t by omega] at this
              else
                if h16 : i < 365 then
                  if h18 : i < 364 then
                    obtain rfl : i = 363 := by omega
                    have := chunkOK2_sound salez6pChunk363_ok (t - 36300) (by omega) e he
                    rwa [show 36300 + (t - 36300) = t by omega] at this
                  else
                    obtain rfl : i = 364 := by omega
                    have := chunkOK2_sound salez6pChunk364_ok (t - 36400) (by omega) e he
                    rwa [show 36400 + (t - 36400) = t by omega] at this
                else
                  if h18 : i < 366 then
                    obtain rfl : i = 365 := by omega
                    have := chunkOK2_sound salez6pChunk365_ok (t - 36500) (by omega) e he
                    rwa [show 36500 + (t - 36500) = t by omega] at this
                  else
                    obtain rfl : i = 366 := by omega
                    have := chunkOK2_sound salez6pChunk366_ok (t - 36600) (by omega) e he
                    rwa [show 36600 + (t - 36600) = t by omega] at this
            else
              if h14 : i < 371 then
                if h16 : i < 369 then
                  if h18 : i < 368 then
                    obtain rfl : i = 367 := by omega
                    have := chunkOK2_sound salez6pChunk367_ok (t - 36700) (by omega) e he
                    rwa [show 36700 + (t - 36700) = t by omega] at this
                  else
                    obtain rfl : i = 368 := by omega
                    have := chunkOK2_sound salez6pChunk368_ok (t - 36800) (by omega) e he
                    rwa [show 36800 + (t - 36800) = t by omega] at this
                else
                  if h18 : i < 370 then
                    obtain rfl : i = 369 := by omega
                    have := chunkOK2_sound salez6pChunk369_ok (t - 36900) (by omega) e he
                    rwa [show 36900 + (t - 36900) = t by omega] at this
                  else
                    obtain rfl : i = 370 := by omega
                    have := chunkOK2_sound salez6pChunk370_ok (t - 37000) (by omega) e he
                    rwa [show 37000 + (t - 37000) = t by omega] at this
              else
                if h16 : i < 373 then
                  if h18 : i < 372 then
                    obtain rfl : i = 371 := by omega
                    have := chunkOK2_sound salez6pChunk371_ok (t - 37100) (by omega) e he
                    rwa [show 37100 + (t - 37100) = t by omega] at this
                  else
                    obtain rfl : i = 372 := by omega
                    have := chunkOK2_sound salez6pChunk372_ok (t - 37200) (by omega) e he
                    rwa [show 37200 + (t - 37200) = t by omega] at this
                else
                  if h18 : i < 374 then
                    obtain rfl : i = 373 := by omega
                    have := chunkOK2_sound salez6pChunk373_ok (t - 37300) (by omega) e he
                    rwa [show 37300 + (t - 37300) = t by omega] at this
                  else
                    obtain rfl : i = 374 := by omega
                    have := chunkOK2_sound salez6pChunk374_ok (t - 37400) (by omega) e he
                    rwa [show 37400 + (t - 37400) = t by omega] at this
        else
          if h10 : i < 389 then
            if h12 : i < 382 then
              if h14 : i < 378 then
                if h16 : i < 376 then
                  obtain rfl : i = 375 := by omega
                  have := chunkOK2_sound salez6pChunk375_ok (t - 37500) (by omega) e he
                  rwa [show 37500 + (t - 37500) = t by omega] at this
                else
                  if h18 : i < 377 then
                    obtain rfl : i = 376 := by omega
                    have := chunkOK2_sound salez6pChunk376_ok (t - 37600) (by omega) e he
                    rwa [show 37600 + (t - 37600) = t by omega] at this
                  else
                    obtain rfl : i = 377 := by omega
                    have := chunkOK2_sound salez6pChunk377_ok (t - 37700) (by omega) e he
                    rwa [show 37700 + (t - 37700) = t by omega] at this
              else
                if h16 : i < 380 then
                  if h18 : i < 379 then
                    obtain rfl : i = 378 := by omega
                    have := chunkOK2_sound salez6pChunk378_ok (t - 37800) (by omega) e he
                    rwa [show 37800 + (t - 37800) = t by omega] at this
                  else
                    obtain rfl : i = 379 := by omega
                    have := chunkOK2_sound salez6pChunk379_ok (t - 37900) (by omega) e he
                    rwa [show 37900 + (t - 37900) = t by omega] at this
                else
                  if h18 : i < 381 then
                    obtain rfl : i = 380 := by omega
                    have := chunkOK2_sound salez6pChunk380_ok (t - 38000) (by omega) e he
                    rwa [show 38000 + (t - 38000) = t by omega] at this
                  else
                    obtain rfl : i = 381 := by omega
                    have := chunkOK2_sound salez6pChunk381_ok (t - 38100) (by omega) e he
                    rwa [show 38100 + (t - 38100) = t by omega] at this
            else
              if h14 : i < 385 then
                if h16 : i < 383 then
                  obtain rfl : i = 382 := by omega
                  have := chunkOK2_sound salez6pChunk382_ok (t - 38200) (by omega) e he
                  rwa [show 38200 + (t - 38200) = t by omega] at this
                else
                  if h18 : i < 384 then
                    obtain rfl : i = 383 := by omega
                    have := chunkOK2_sound salez6pChunk383_ok (t - 38300) (by omega) e he
                    rwa [show 38300 + (t - 38300) = t by omega] at this
                  else
                    obtain rfl : i = 384 := by omega
                    have := chunkOK2_sound salez6pChunk384_ok (t - 38400) (by omega) e he
                    rwa [show 38400 + (t - 38400) = t by omega] at this
              else
                if h16 : i < 387 then
                  if h18 : i < 386 then
                    obtain rfl : i = 385 := by omega
                    have := chunkOK2_sound salez6pChunk385_ok (t - 38500) (by omega) e he
                    rwa [show 38500 + (t - 38500) = t by omega] at this
                  else
                    obtain rfl : i = 386 := by omega
                    have := chunkOK2_sound salez6pChunk386_ok (t - 38600) (by omega) e he
                    rwa [show 38600 + (t - 38600) = t by omega] at this
                else
                  if h18 : i < 388 then
                    obtain rfl : i = 387 := by omega
                    have := chunkOK2_sound salez6pChunk387_ok (t - 38700) (by omega) e he
                    rwa [show 38700 + (t - 38700) = t by omega] at this
                  else
                    obtain rfl : i = 388 := by omega
                    have := chunkOK2_sound salez6pChunk388_ok (t - 38800) (by omega) e he
                    rwa [show 38800 + (t - 38800) = t by omega] at this
          else
            if h12 : i < 396 then
              if h14 : i < 392 then
                if h16 : i < 390 then
                  obtain rfl : i = 389 := by omega
                  have := chunkOK2_sound salez6pChunk389_ok (t - 38900) (by omega) e he
                  rwa [show 38900 + (t - 38900) = t by omega] at this
                else
                  if h18 : i < 391 then
                    obtain rfl : i = 390 := by omega
                    have := chunkOK2_sound salez6pChunk390_ok (t - 39000) (by omega) e he
                    rwa [show 39000 + (t - 39000) = t by omega] at this
                  else
                    obtain rfl : i = 391 := by omega
                    have := chunkOK2_sound salez6pChunk391_ok (t - 39100) (by omega) e he
                    rwa [show 39100 + (t - 39100) = t by omega] at this
              else
                if h16 : i < 394 then
                  if h18 : i < 393 then
                    obtain rfl : i = 392 := by omega
                    have := chunkOK2_sound salez6pChunk392_ok (t - 39200) (by omega) e he
                    rwa [show 39200 + (t - 39200) = t by omega] at this
                  else
                    obtain rfl : i = 393 := by omega
                    have := chunkOK2_sound salez6pChunk393_ok (t - 39300) (by omega) e he
                    rwa [show 39300 + (t - 39300) = t by omega] at this
                else
                  if h18 : i < 395 then
                    obtain rfl : i = 394 := by omega
                    have := chunkOK2_sound salez6pChunk394_ok (t - 39400) (by omega) e he
                    rwa [show 39400 + (t - 39400) = t by omega] at this
                  else
                    obtain rfl : i = 395 := by omega
                    have := chunkOK2_sound salez6pChunk395_ok (t - 39500) (by omega) e he
                    rwa [show 39500 + (t - 39500) = t by omega] at this
            else
              if h14 : i < 400 then
                if h16 : i < 398 then
                  if h18 : i < 397 then
                    obtain rfl : i = 396 := by omega
                    have := chunkOK2_sound salez6pChunk396_ok (t - 39600) (by omega) e he
                    rwa [show 39600 + (t - 39600) = t by omega] at this
                  else
                    obtain rfl : i = 397 := by omega
                    have := chunkOK2_sound salez6pChunk397_ok (t - 39700) (by omega) e he
                    rwa [show 39700 + (t - 39700) = t by omega] at this
                else
                  if h18 : i < 399 then
                    obtain rfl : i = 398 := by omega
                    have := chunkOK2_sound salez6pChunk398_ok (t - 39800) (by omega) e he
                    rwa [show 39800 + (t - 39800) = t by omega] at this
                  else
                    obtain rfl : i = 399 := by omega
                    have := chunkOK2_sound salez6pChunk399_ok (t - 39900) (by omega) e he
                    rwa [show 39900 + (t - 39900) = t by omega] at this
              else
                if h16 : i < 402 then
                  if h18 : i < 401 then
                    obtain rfl : i = 400 := by omega
                    have := chunkOK2_sound salez6pChunk400_ok (t - 40000) (by omega) e he
                    rwa [show 40000 + (t - 40000) = t by omega] at this
                  else
                    obtain rfl : i = 401 := by omega
                    have := chunkOK2_sound salez6pChunk401_ok (t - 40100) (by omega) e he
                    rwa [show 40100 + (t - 40100) = t by omega] at this
                else
                  if h18 : i < 403 then
                    obtain rfl : i = 402 := by omega
                    have := chunkOK2_sound salez6pChunk402_ok (t - 40200) (by omega) e he
                    rwa [show 40200 + (t - 40200) = t by omega] at this
                  else
                    obtain rfl : i = 403 := by omega
                    have := chunkOK2_sound salez6pChunk403_ok (t - 40300) (by omega) e he
                    rwa [show 40300 + (t - 40300) = t by omega] at this
      else
        if h8 : i < 433 then
          if h10 : i < 418 then
            if h12 : i < 411 then
              if h14 : i < 407 then
                if h16 : i < 405 then
                  obtain rfl : i = 404 := by omega
                  have := chunkOK2_sound salez6pChunk404_ok (t - 40400) (by omega) e he
                  rwa [show 40400 + (t - 40400) = t by omega] at this
                else
                  if h18 : i < 406 then
                    obtain rfl : i = 405 := by omega
                    have := chunkOK2_sound salez6pChunk405_ok (t - 40500) (by omega) e he
                    rwa [show 40500 + (t - 40500) = t by omega] at this
                  else
                    obtain rfl : i = 406 := by omega
                    have := chunkOK2_sound salez6pChunk406_ok (t - 40600) (by omega) e he
                    rwa [show 40600 + (t - 40600) = t by omega] at this
              else
                if h16 : i < 409 then
                  if h18 : i < 408 then
                    obtain rfl : i = 407 := by omega
                    have := chunkOK2_sound salez6pChunk407_ok (t - 40700) (by omega) e he
                    rwa [show 40700 + (t - 40700) = t by omega] at this
                  else
                    obtain rfl : i = 408 := by omega
                    have := chunkOK2_sound salez6pChunk408_ok (t - 40800) (by omega) e he
                    rwa [show 40800 + (t - 40800) = t by omega] at this
                else
                  if h18 : i < 410 then
                    obtain rfl : i = 409 := by omega
                    have := chunkOK2_sound salez6pChunk409_ok (t - 40900) (by omega) e he
                    rwa [show 40900 + (t - 40900) = t by omega] at this
                  else
                    obtain rfl : i = 410 := by omega
                    have := chunkOK2_sound salez6pChunk410_ok (t - 41000) (by omega) e he
                    rwa [show 41000 + (t - 41000) = t by omega] at this
            else
              if h14 : i < 414 then
                if h16 : i < 412 then
                  obtain rfl : i = 411 := by omega
                  have := chunkOK2_sound salez6pChunk411_ok (t - 41100) (by omega) e he
                  rwa [show 41100 + (t - 41100) = t by omega] at this
                else
                  if h18 : i < 413 then
                    obtain rfl : i = 412 := by omega
                    have := chunkOK2_sound salez6pChunk412_ok (t - 41200) (by omega) e he
                    rwa [show 41200 + (t - 41200) = t by omega] at this
                  else
                    obtain rfl : i = 413 := by omega
                    have := chunkOK2_sound salez6pChunk413_ok (t - 41300) (by omega) e he
                    rwa [show 41300 + (t - 41300) = t by omega] at this
              else
                if h16 : i < 416 then
                  if h18 : i < 415 then
                    obtain rfl : i = 414 := by omega
                    have := chunkOK2_sound salez6pChunk414_ok (t - 41400) (by omega) e he
                    rwa [show 41400 + (t - 41400) = t by omega] at this
                  else
                    obtain rfl : i = 415 := by omega
                    have := chunkOK2_sound salez6pChunk415_ok (t - 41500) (by omega) e he
                    rwa [show 41500 + (t - 41500) = t by omega] at this
                else
                  if h18 : i < 417 then
                    obtain rfl : i = 416 := by omega
                    have := chunkOK2_sound salez6pChunk416_ok (t - 41600) (by omega) e he
                    rwa [show 41600 + (t - 41600) = t by omega] at this
                  else
                    obtain rfl : i = 417 := by omega
                    have := chunkOK2_sound salez6pChunk417_ok (t - 41700) (by omega) e he
                    rwa [show 41700 + (t - 41700) = t by omega] at this
          else
            if h12 : i < 425 then
              if h14 : i < 421 then
                if h16 : i < 419 then
                  obtain rfl : i = 418 := by omega
                  have := chunkOK2_sound salez6pChunk418_ok (t - 41800) (by omega) e he
                  rwa [show 41800 + (t - 41800) = t by omega] at this
                else
                  if h18 : i < 420 then
                    obtain rfl : i = 419 := by omega
                    have := chunkOK2_sound salez6pChunk419_ok (t - 41900) (by omega) e he
                    rwa [show 41900 + (t - 41900) = t by omega] at this
                  else
                    obtain rfl : i = 420 := by omega
                    have := chunkOK2_sound salez6pChunk420_ok (t - 42000) (by omega) e he
                    rwa [show 42000 + (t - 42000) = t by omega] at this
              else
                if h16 : i < 423 then
                  if h18 : i < 422 then
                    obtain rfl : i = 421 := by omega
                    have := chunkOK2_sound salez6pChunk421_ok (t - 42100) (by omega) e he
                    rwa [show 42100 + (t - 42100) = t by omega] at this
                  else
                    obtain rfl : i = 422 := by omega
                    have := chunkOK2_sound salez6pChunk422_ok (t - 42200) (by omega) e he
                    rwa [show 42200 + (t - 42200) = t by omega] at this
                else
                  if h18 : i < 424 then
                    obtain rfl : i = 423 := by omega
                    have := chunkOK2_sound salez6pChunk423_ok (t - 42300) (by omega) e he
                    rwa [show 42300 + (t - 42300) = t by omega] at this
                  else
                    obtain rfl : i = 424 := by omega
                    have := chunkOK2_sound salez6pChunk424_ok (t - 42400) (by omega) e he
                    rwa [show 42400 + (t - 42400) = t by omega] at this
            else
              if h14 : i < 429 then
                if h16 : i < 427 then
                  if h18 : i < 426 then
                    obtain rfl : i = 425 := by omega
                    have := chunkOK2_sound salez6pChunk425_ok (t - 42500) (by omega) e he
                    rwa [show 42500 + (t - 42500) = t by omega] at this
                  else
                    obtain rfl : i = 426 := by omega
                    have := chunkOK2_sound salez6pChunk426_ok (t - 42600) (by omega) e he
                    rwa [show 42600 + (t - 42600) = t by omega] at this
                else
                  if h18 : i < 428 then
                    obtain rfl : i = 427 := by omega
                    have := chunkOK2_sound salez6pChunk427_ok (t - 42700) (by omega) e he
                    rwa [show 42700 + (t - 42700) = t by omega] at this
                  else
                    obtain rfl : i = 428 := by omega
                    have := chunkOK2_sound salez6pChunk428_ok (t - 42800) (by omega) e he
                    rwa [show 42800 + (t - 42800) = t by omega] at this
              else
                if h16 : i < 431 then
                  if h18 : i < 430 then
                    obtain rfl : i = 429 := by omega
                    have := chunkOK2_sound salez6pChunk429_ok (t - 42900) (by omega) e he
                    rwa [show 42900 + (t - 42900) = t by omega] at this
                  else
                    obtain rfl : i = 430 := by omega
                    have := chunkOK2_sound salez6pChunk430_ok (t - 43000) (by omega) e he
                    rwa [show 43000 + (t - 43000) = t by omega] at this
                else
                  if h18 : i < 432 then
                    obtain rfl : i = 431 := by omega
                    have := chunkOK2_sound salez6pChunk431_ok (t - 43100) (by omega) e he
                    rwa [show 43100 + (t - 43100) = t by omega] at this
                  else
                    obtain rfl : i = 432 := by omega
                    have := chunkOK2_sound salez6pChunk432_ok (t - 43200) (by omega) e he
                    rwa [show 43200 + (t - 43200) = t by omega] at this
        else
          if h10 : i < 447 then
            if h12 : i < 440 then
              if h14 : i < 436 then
                if h16 : i < 434 then
                  obtain rfl : i = 433 := by omega
                  have := chunkOK2_sound salez6pChunk433_ok (t - 43300) (by omega) e he
                  rwa [show 43300 + (t - 43300) = t by omega] at this
                else
                  if h18 : i < 435 then
                    obtain rfl : i = 434 := by omega
                    have := chunkOK2_sound salez6pChunk434_ok (t - 43400) (by omega) e he
                    rwa [show 43400 + (t - 43400) = t by omega] at this
                  else
                    obtain rfl : i = 435 := by omega
                    have := chunkOK2_sound salez6pChunk435_ok (t - 43500) (by omega) e he
                    rwa [show 43500 + (t - 43500) = t by omega] at this
              else
                if h16 : i < 438 then
                  if h18 : i < 437 then
                    obtain rfl : i = 436 := by omega
                    have := chunkOK2_sound salez6pChunk436_ok (t - 43600) (by omega) e he
                    rwa [show 43600 + (t - 43600) = t by omega] at this
                  else
                    obtain rfl : i = 437 := by omega
                    have := chunkOK2_sound salez6pChunk437_ok (t - 43700) (by omega) e he
                    rwa [show 43700 + (t - 43700) = t by omega] at this
                else
                  if h18 : i < 439 then
                    obtain rfl : i = 438 := by omega
                    have := chunkOK2_sound salez6pChunk438_ok (t - 43800) (by omega) e he
                    rwa [show 43800 + (t - 43800) = t by omega] at this
                  else
                    obtain rfl : i = 439 := by omega
                    have := chunkOK2_sound salez6pChunk439_ok (t - 43900) (by omega) e he
                    rwa [show 43900 + (t - 43900) = t by omega] at this
            else
              if h14 : i < 443 then
                if h16 : i < 441 then
                  obtain rfl : i = 440 := by omega
                  have := chunkOK2_sound salez6pChunk440_ok (t - 44000) (by omega) e he
                  rwa [show 44000 + (t - 44000) = t by omega] at this
                else
                  if h18 : i < 442 then
                    obtain rfl : i = 441 := by omega
                    have := chunkOK2_sound salez6pChunk441_ok (t - 44100) (by omega) e he
                    rwa [show 44100 + (t - 44100) = t by omega] at this
                  else
                    obtain rfl : i = 442 := by omega
                    have := chunkOK2_sound salez6pChunk442_ok (t - 44200) (by omega) e he
                    rwa [show 44200 + (t - 44200) = t by omega] at this
              else
                if h16 : i < 445 then
                  if h18 : i < 444 then
                    obtain rfl : i = 443 := by omega
                    have := chunkOK2_sound salez6pChunk443_ok (t - 44300) (by omega) e he
                    rwa [show 44300 + (t - 44300) = t by omega] at this
                  else
                    obtain rfl : i = 444 := by omega
                    have := chunkOK2_sound salez6pChunk444_ok (t - 44400) (by omega) e he
                    rwa [show 44400 + (t - 44400) = t by omega] at this
                else
                  if h18 : i < 446 then
                    obtain rfl : i = 445 := by omega
                    have := chunkOK2_sound salez6pChunk445_ok (t - 44500) (by omega) e he
                    rwa [show 44500 + (t - 44500) = t by omega] at this
                  else
                    obtain rfl : i = 446 := by omega
                    have := chunkOK2_sound salez6pChunk446_ok (t - 44600) (by omega) e he
                    rwa [show 44600 + (t - 44600) = t by omega] at this
          else
            if h12 : i < 454 then
              if h14 : i < 450 then
                if h16 : i < 448 then
                  obtain rfl : i = 447 := by omega
                  have := chunkOK2_sound salez6pChunk447_ok (t - 44700) (by omega) e he
                  rwa [show 44700 + (t - 44700) = t by omega] at this
                else
                  if h18 : i < 449 then
                    obtain rfl : i = 448 := by omega
                    have := chunkOK2_sound salez6pChunk448_ok (t - 44800) (by omega) e he
                    rwa [show 44800 + (t - 44800) = t by omega] at this
                  else
                    obtain rfl : i = 449 := by omega
                    have := chunkOK2_sound salez6pChunk449_ok (t - 44900) (by omega) e he
                    rwa [show 44900 + (t - 44900) = t by omega] at this
              else
                if h16 : i < 452 then
                  if h18 : i < 451 then
                    obtain rfl : i = 450 := by omega
                    have := chunkOK2_sound salez6pChunk450_ok (t - 45000) (by omega) e he
                    rwa [show 45000 + (t - 45000) = t by omega] at this
                  else
                    obtain rfl : i = 451 := by omega
                    have := chunkOK2_sound salez6pChunk451_ok (t - 45100) (by omega) e he
                    rwa [show 45100 + (t - 45100) = t by omega] at this
                else
                  if h18 : i < 453 then
                    obtain rfl : i = 452 := by omega
                    have := chunkOK2_sound salez6pChunk452_ok (t - 45200) (by omega) e he
                    rwa [show 45200 + (t - 45200) = t by omega] at this
                  else
                    obtain rfl : i = 453 := by omega
                    have := chunkOK2_sound salez6pChunk453_ok (t - 45300) (by omega) e he
                    rwa [show 45300 + (t - 45300) = t by omega] at this
            else
              if h14 : i < 458 then
                if h16 : i < 456 then
                  if h18 : i < 455 then
                    obtain rfl : i = 454 := by omega
                    have := chunkOK2_sound salez6pChunk454_ok (t - 45400) (by omega) e he
                    rwa [show 45400 + (t - 45400) = t by omega] at this
                  else
                    obtain rfl : i = 455 := by omega
                    have := chunkOK2_sound salez6pChunk455_ok (t - 45500) (by omega) e he
                    rwa [show 45500 + (t - 45500) = t by omega] at this
                else
                  if h18 : i < 457 then
                    obtain rfl : i = 456 := by omega
                    have := chunkOK2_sound salez6pChunk456_ok (t - 45600) (by omega) e he
                    rwa [show 45600 + (t - 45600) = t by omega] at this
                  else
                    obtain rfl : i = 457 := by omega
                    have := chunkOK2_sound salez6pChunk457_ok (t - 45700) (by omega) e he
                    rwa [show 45700 + (t - 45700) = t by omega] at this
              else
                if h16 : i < 460 then
                  if h18 : i < 459 then
                    obtain rfl : i = 458 := by omega
                    have := chunkOK2_sound salez6pChunk458_ok (t - 45800) (by omega) e he
                    rwa [show 45800 + (t - 45800) = t by omega] at this
                  else
                    obtain rfl : i = 459 := by omega
                    have := chunkOK2_sound salez6pChunk459_ok (t - 45900) (by omega) e he
                    rwa [show 45900 + (t - 45900) = t by omega] at this
                else
                  if h18 : i < 461 then
                    obtain rfl : i = 460 := by omega
                    have := chunkOK2_sound salez6pChunk460_ok (t - 46000) (by omega) e he
                    rwa [show 46000 + (t - 46000) = t by omega] at this
                  else
                    obtain rfl : i = 461 := by omega
                    have := chunkOK2_sound salez6pChunk461_ok (t - 46100) (by omega) e he
                    rwa [show 46100 + (t - 46100) = t by omega] at this

/-- Every n ≥ 2 that is not the square of a unit mod 38798760 and not in `salez6pExtra` has a solution. -/
theorem ES_salez6p (n : Nat) (h2 : 2 ≤ n) (hsq : ∀ a, Nat.gcd a 38798760 = 1 → a * a % 38798760 ≠ n % 38798760)
    (h : n % 38798760 ∉ salez6pExtra) : ES n := by
  have hn : 0 < n := by omega
  if he : n % 840 ∈ EXC then
    have key : n % 38798760 = 840 * (n % 38798760 / 840) + n % 840 := by omega
    obtain ⟨w, hw⟩ := salez6p_cover _ (n % 38798760 / 840) rfl (by omega) _ he
    rw [← key] at hw
    exact entryOK2_sound hn (by decide) h hsq hw
  else exact mordell n h2 he
