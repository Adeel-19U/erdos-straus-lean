module

public import ErdosStraus.Range.Part0
public import ErdosStraus.Range.Part1
public import ErdosStraus.Range.Part2
public import ErdosStraus.Range.Part3
public import ErdosStraus.Range.Part4
public import ErdosStraus.Range.Part5
public import ErdosStraus.Range.Part6
public import ErdosStraus.Range.Part7
public import ErdosStraus.Range.Part8
public import ErdosStraus.Range.Part9
public import ErdosStraus.Range.Part10
public import ErdosStraus.Range.Part11

@[expose] public section

/-!
# Verified range

`ES_upto`: every n with 2 ≤ n < 100,380,000 satisfies `ES n`. The checks live in
`Range/Part*.lean` (5,947 certificates in all); see `Range/Base.lean` for `covB`.
-/

theorem hard_upto (i k r : Nat) (hi : i = k / 500) (hk : k < 119500) (hr : r ∈ EXC)
    (hn2 : 2 ≤ 840 * k + r) : ES (840 * k + r) := by
  if h2 : i < 119 then
    if h4 : i < 59 then
      if h6 : i < 29 then
        if h8 : i < 14 then
          if h10 : i < 7 then
            if h12 : i < 3 then
              if h14 : i < 1 then
                obtain rfl : i = 0 := by omega
                exact rangeOK_sound covB_sound chunk_0 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 2 then
                  obtain rfl : i = 1 := by omega
                  exact rangeOK_sound covB_sound chunk_1 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 2 := by omega
                  exact rangeOK_sound covB_sound chunk_2 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 5 then
                if h16 : i < 4 then
                  obtain rfl : i = 3 := by omega
                  exact rangeOK_sound covB_sound chunk_3 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 4 := by omega
                  exact rangeOK_sound covB_sound chunk_4 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 6 then
                  obtain rfl : i = 5 := by omega
                  exact rangeOK_sound covB_sound chunk_5 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 6 := by omega
                  exact rangeOK_sound covB_sound chunk_6 k (by omega) (by omega) r hr hn2
          else
            if h12 : i < 10 then
              if h14 : i < 8 then
                obtain rfl : i = 7 := by omega
                exact rangeOK_sound covB_sound chunk_7 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 9 then
                  obtain rfl : i = 8 := by omega
                  exact rangeOK_sound covB_sound chunk_8 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 9 := by omega
                  exact rangeOK_sound covB_sound chunk_9 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 12 then
                if h16 : i < 11 then
                  obtain rfl : i = 10 := by omega
                  exact rangeOK_sound covB_sound chunk_10 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 11 := by omega
                  exact rangeOK_sound covB_sound chunk_11 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 13 then
                  obtain rfl : i = 12 := by omega
                  exact rangeOK_sound covB_sound chunk_12 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 13 := by omega
                  exact rangeOK_sound covB_sound chunk_13 k (by omega) (by omega) r hr hn2
        else
          if h10 : i < 21 then
            if h12 : i < 17 then
              if h14 : i < 15 then
                obtain rfl : i = 14 := by omega
                exact rangeOK_sound covB_sound chunk_14 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 16 then
                  obtain rfl : i = 15 := by omega
                  exact rangeOK_sound covB_sound chunk_15 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 16 := by omega
                  exact rangeOK_sound covB_sound chunk_16 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 19 then
                if h16 : i < 18 then
                  obtain rfl : i = 17 := by omega
                  exact rangeOK_sound covB_sound chunk_17 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 18 := by omega
                  exact rangeOK_sound covB_sound chunk_18 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 20 then
                  obtain rfl : i = 19 := by omega
                  exact rangeOK_sound covB_sound chunk_19 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 20 := by omega
                  exact rangeOK_sound covB_sound chunk_20 k (by omega) (by omega) r hr hn2
          else
            if h12 : i < 25 then
              if h14 : i < 23 then
                if h16 : i < 22 then
                  obtain rfl : i = 21 := by omega
                  exact rangeOK_sound covB_sound chunk_21 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 22 := by omega
                  exact rangeOK_sound covB_sound chunk_22 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 24 then
                  obtain rfl : i = 23 := by omega
                  exact rangeOK_sound covB_sound chunk_23 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 24 := by omega
                  exact rangeOK_sound covB_sound chunk_24 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 27 then
                if h16 : i < 26 then
                  obtain rfl : i = 25 := by omega
                  exact rangeOK_sound covB_sound chunk_25 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 26 := by omega
                  exact rangeOK_sound covB_sound chunk_26 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 28 then
                  obtain rfl : i = 27 := by omega
                  exact rangeOK_sound covB_sound chunk_27 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 28 := by omega
                  exact rangeOK_sound covB_sound chunk_28 k (by omega) (by omega) r hr hn2
      else
        if h8 : i < 44 then
          if h10 : i < 36 then
            if h12 : i < 32 then
              if h14 : i < 30 then
                obtain rfl : i = 29 := by omega
                exact rangeOK_sound covB_sound chunk_29 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 31 then
                  obtain rfl : i = 30 := by omega
                  exact rangeOK_sound covB_sound chunk_30 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 31 := by omega
                  exact rangeOK_sound covB_sound chunk_31 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 34 then
                if h16 : i < 33 then
                  obtain rfl : i = 32 := by omega
                  exact rangeOK_sound covB_sound chunk_32 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 33 := by omega
                  exact rangeOK_sound covB_sound chunk_33 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 35 then
                  obtain rfl : i = 34 := by omega
                  exact rangeOK_sound covB_sound chunk_34 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 35 := by omega
                  exact rangeOK_sound covB_sound chunk_35 k (by omega) (by omega) r hr hn2
          else
            if h12 : i < 40 then
              if h14 : i < 38 then
                if h16 : i < 37 then
                  obtain rfl : i = 36 := by omega
                  exact rangeOK_sound covB_sound chunk_36 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 37 := by omega
                  exact rangeOK_sound covB_sound chunk_37 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 39 then
                  obtain rfl : i = 38 := by omega
                  exact rangeOK_sound covB_sound chunk_38 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 39 := by omega
                  exact rangeOK_sound covB_sound chunk_39 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 42 then
                if h16 : i < 41 then
                  obtain rfl : i = 40 := by omega
                  exact rangeOK_sound covB_sound chunk_40 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 41 := by omega
                  exact rangeOK_sound covB_sound chunk_41 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 43 then
                  obtain rfl : i = 42 := by omega
                  exact rangeOK_sound covB_sound chunk_42 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 43 := by omega
                  exact rangeOK_sound covB_sound chunk_43 k (by omega) (by omega) r hr hn2
        else
          if h10 : i < 51 then
            if h12 : i < 47 then
              if h14 : i < 45 then
                obtain rfl : i = 44 := by omega
                exact rangeOK_sound covB_sound chunk_44 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 46 then
                  obtain rfl : i = 45 := by omega
                  exact rangeOK_sound covB_sound chunk_45 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 46 := by omega
                  exact rangeOK_sound covB_sound chunk_46 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 49 then
                if h16 : i < 48 then
                  obtain rfl : i = 47 := by omega
                  exact rangeOK_sound covB_sound chunk_47 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 48 := by omega
                  exact rangeOK_sound covB_sound chunk_48 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 50 then
                  obtain rfl : i = 49 := by omega
                  exact rangeOK_sound covB_sound chunk_49 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 50 := by omega
                  exact rangeOK_sound covB_sound chunk_50 k (by omega) (by omega) r hr hn2
          else
            if h12 : i < 55 then
              if h14 : i < 53 then
                if h16 : i < 52 then
                  obtain rfl : i = 51 := by omega
                  exact rangeOK_sound covB_sound chunk_51 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 52 := by omega
                  exact rangeOK_sound covB_sound chunk_52 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 54 then
                  obtain rfl : i = 53 := by omega
                  exact rangeOK_sound covB_sound chunk_53 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 54 := by omega
                  exact rangeOK_sound covB_sound chunk_54 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 57 then
                if h16 : i < 56 then
                  obtain rfl : i = 55 := by omega
                  exact rangeOK_sound covB_sound chunk_55 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 56 := by omega
                  exact rangeOK_sound covB_sound chunk_56 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 58 then
                  obtain rfl : i = 57 := by omega
                  exact rangeOK_sound covB_sound chunk_57 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 58 := by omega
                  exact rangeOK_sound covB_sound chunk_58 k (by omega) (by omega) r hr hn2
    else
      if h6 : i < 89 then
        if h8 : i < 74 then
          if h10 : i < 66 then
            if h12 : i < 62 then
              if h14 : i < 60 then
                obtain rfl : i = 59 := by omega
                exact rangeOK_sound covB_sound chunk_59 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 61 then
                  obtain rfl : i = 60 := by omega
                  exact rangeOK_sound covB_sound chunk_60 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 61 := by omega
                  exact rangeOK_sound covB_sound chunk_61 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 64 then
                if h16 : i < 63 then
                  obtain rfl : i = 62 := by omega
                  exact rangeOK_sound covB_sound chunk_62 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 63 := by omega
                  exact rangeOK_sound covB_sound chunk_63 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 65 then
                  obtain rfl : i = 64 := by omega
                  exact rangeOK_sound covB_sound chunk_64 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 65 := by omega
                  exact rangeOK_sound covB_sound chunk_65 k (by omega) (by omega) r hr hn2
          else
            if h12 : i < 70 then
              if h14 : i < 68 then
                if h16 : i < 67 then
                  obtain rfl : i = 66 := by omega
                  exact rangeOK_sound covB_sound chunk_66 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 67 := by omega
                  exact rangeOK_sound covB_sound chunk_67 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 69 then
                  obtain rfl : i = 68 := by omega
                  exact rangeOK_sound covB_sound chunk_68 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 69 := by omega
                  exact rangeOK_sound covB_sound chunk_69 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 72 then
                if h16 : i < 71 then
                  obtain rfl : i = 70 := by omega
                  exact rangeOK_sound covB_sound chunk_70 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 71 := by omega
                  exact rangeOK_sound covB_sound chunk_71 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 73 then
                  obtain rfl : i = 72 := by omega
                  exact rangeOK_sound covB_sound chunk_72 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 73 := by omega
                  exact rangeOK_sound covB_sound chunk_73 k (by omega) (by omega) r hr hn2
        else
          if h10 : i < 81 then
            if h12 : i < 77 then
              if h14 : i < 75 then
                obtain rfl : i = 74 := by omega
                exact rangeOK_sound covB_sound chunk_74 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 76 then
                  obtain rfl : i = 75 := by omega
                  exact rangeOK_sound covB_sound chunk_75 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 76 := by omega
                  exact rangeOK_sound covB_sound chunk_76 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 79 then
                if h16 : i < 78 then
                  obtain rfl : i = 77 := by omega
                  exact rangeOK_sound covB_sound chunk_77 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 78 := by omega
                  exact rangeOK_sound covB_sound chunk_78 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 80 then
                  obtain rfl : i = 79 := by omega
                  exact rangeOK_sound covB_sound chunk_79 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 80 := by omega
                  exact rangeOK_sound covB_sound chunk_80 k (by omega) (by omega) r hr hn2
          else
            if h12 : i < 85 then
              if h14 : i < 83 then
                if h16 : i < 82 then
                  obtain rfl : i = 81 := by omega
                  exact rangeOK_sound covB_sound chunk_81 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 82 := by omega
                  exact rangeOK_sound covB_sound chunk_82 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 84 then
                  obtain rfl : i = 83 := by omega
                  exact rangeOK_sound covB_sound chunk_83 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 84 := by omega
                  exact rangeOK_sound covB_sound chunk_84 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 87 then
                if h16 : i < 86 then
                  obtain rfl : i = 85 := by omega
                  exact rangeOK_sound covB_sound chunk_85 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 86 := by omega
                  exact rangeOK_sound covB_sound chunk_86 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 88 then
                  obtain rfl : i = 87 := by omega
                  exact rangeOK_sound covB_sound chunk_87 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 88 := by omega
                  exact rangeOK_sound covB_sound chunk_88 k (by omega) (by omega) r hr hn2
      else
        if h8 : i < 104 then
          if h10 : i < 96 then
            if h12 : i < 92 then
              if h14 : i < 90 then
                obtain rfl : i = 89 := by omega
                exact rangeOK_sound covB_sound chunk_89 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 91 then
                  obtain rfl : i = 90 := by omega
                  exact rangeOK_sound covB_sound chunk_90 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 91 := by omega
                  exact rangeOK_sound covB_sound chunk_91 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 94 then
                if h16 : i < 93 then
                  obtain rfl : i = 92 := by omega
                  exact rangeOK_sound covB_sound chunk_92 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 93 := by omega
                  exact rangeOK_sound covB_sound chunk_93 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 95 then
                  obtain rfl : i = 94 := by omega
                  exact rangeOK_sound covB_sound chunk_94 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 95 := by omega
                  exact rangeOK_sound covB_sound chunk_95 k (by omega) (by omega) r hr hn2
          else
            if h12 : i < 100 then
              if h14 : i < 98 then
                if h16 : i < 97 then
                  obtain rfl : i = 96 := by omega
                  exact rangeOK_sound covB_sound chunk_96 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 97 := by omega
                  exact rangeOK_sound covB_sound chunk_97 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 99 then
                  obtain rfl : i = 98 := by omega
                  exact rangeOK_sound covB_sound chunk_98 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 99 := by omega
                  exact rangeOK_sound covB_sound chunk_99 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 102 then
                if h16 : i < 101 then
                  obtain rfl : i = 100 := by omega
                  exact rangeOK_sound covB_sound chunk_100 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 101 := by omega
                  exact rangeOK_sound covB_sound chunk_101 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 103 then
                  obtain rfl : i = 102 := by omega
                  exact rangeOK_sound covB_sound chunk_102 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 103 := by omega
                  exact rangeOK_sound covB_sound chunk_103 k (by omega) (by omega) r hr hn2
        else
          if h10 : i < 111 then
            if h12 : i < 107 then
              if h14 : i < 105 then
                obtain rfl : i = 104 := by omega
                exact rangeOK_sound covB_sound chunk_104 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 106 then
                  obtain rfl : i = 105 := by omega
                  exact rangeOK_sound covB_sound chunk_105 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 106 := by omega
                  exact rangeOK_sound covB_sound chunk_106 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 109 then
                if h16 : i < 108 then
                  obtain rfl : i = 107 := by omega
                  exact rangeOK_sound covB_sound chunk_107 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 108 := by omega
                  exact rangeOK_sound covB_sound chunk_108 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 110 then
                  obtain rfl : i = 109 := by omega
                  exact rangeOK_sound covB_sound chunk_109 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 110 := by omega
                  exact rangeOK_sound covB_sound chunk_110 k (by omega) (by omega) r hr hn2
          else
            if h12 : i < 115 then
              if h14 : i < 113 then
                if h16 : i < 112 then
                  obtain rfl : i = 111 := by omega
                  exact rangeOK_sound covB_sound chunk_111 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 112 := by omega
                  exact rangeOK_sound covB_sound chunk_112 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 114 then
                  obtain rfl : i = 113 := by omega
                  exact rangeOK_sound covB_sound chunk_113 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 114 := by omega
                  exact rangeOK_sound covB_sound chunk_114 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 117 then
                if h16 : i < 116 then
                  obtain rfl : i = 115 := by omega
                  exact rangeOK_sound covB_sound chunk_115 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 116 := by omega
                  exact rangeOK_sound covB_sound chunk_116 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 118 then
                  obtain rfl : i = 117 := by omega
                  exact rangeOK_sound covB_sound chunk_117 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 118 := by omega
                  exact rangeOK_sound covB_sound chunk_118 k (by omega) (by omega) r hr hn2
  else
    if h4 : i < 179 then
      if h6 : i < 149 then
        if h8 : i < 134 then
          if h10 : i < 126 then
            if h12 : i < 122 then
              if h14 : i < 120 then
                obtain rfl : i = 119 := by omega
                exact rangeOK_sound covB_sound chunk_119 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 121 then
                  obtain rfl : i = 120 := by omega
                  exact rangeOK_sound covB_sound chunk_120 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 121 := by omega
                  exact rangeOK_sound covB_sound chunk_121 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 124 then
                if h16 : i < 123 then
                  obtain rfl : i = 122 := by omega
                  exact rangeOK_sound covB_sound chunk_122 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 123 := by omega
                  exact rangeOK_sound covB_sound chunk_123 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 125 then
                  obtain rfl : i = 124 := by omega
                  exact rangeOK_sound covB_sound chunk_124 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 125 := by omega
                  exact rangeOK_sound covB_sound chunk_125 k (by omega) (by omega) r hr hn2
          else
            if h12 : i < 130 then
              if h14 : i < 128 then
                if h16 : i < 127 then
                  obtain rfl : i = 126 := by omega
                  exact rangeOK_sound covB_sound chunk_126 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 127 := by omega
                  exact rangeOK_sound covB_sound chunk_127 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 129 then
                  obtain rfl : i = 128 := by omega
                  exact rangeOK_sound covB_sound chunk_128 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 129 := by omega
                  exact rangeOK_sound covB_sound chunk_129 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 132 then
                if h16 : i < 131 then
                  obtain rfl : i = 130 := by omega
                  exact rangeOK_sound covB_sound chunk_130 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 131 := by omega
                  exact rangeOK_sound covB_sound chunk_131 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 133 then
                  obtain rfl : i = 132 := by omega
                  exact rangeOK_sound covB_sound chunk_132 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 133 := by omega
                  exact rangeOK_sound covB_sound chunk_133 k (by omega) (by omega) r hr hn2
        else
          if h10 : i < 141 then
            if h12 : i < 137 then
              if h14 : i < 135 then
                obtain rfl : i = 134 := by omega
                exact rangeOK_sound covB_sound chunk_134 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 136 then
                  obtain rfl : i = 135 := by omega
                  exact rangeOK_sound covB_sound chunk_135 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 136 := by omega
                  exact rangeOK_sound covB_sound chunk_136 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 139 then
                if h16 : i < 138 then
                  obtain rfl : i = 137 := by omega
                  exact rangeOK_sound covB_sound chunk_137 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 138 := by omega
                  exact rangeOK_sound covB_sound chunk_138 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 140 then
                  obtain rfl : i = 139 := by omega
                  exact rangeOK_sound covB_sound chunk_139 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 140 := by omega
                  exact rangeOK_sound covB_sound chunk_140 k (by omega) (by omega) r hr hn2
          else
            if h12 : i < 145 then
              if h14 : i < 143 then
                if h16 : i < 142 then
                  obtain rfl : i = 141 := by omega
                  exact rangeOK_sound covB_sound chunk_141 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 142 := by omega
                  exact rangeOK_sound covB_sound chunk_142 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 144 then
                  obtain rfl : i = 143 := by omega
                  exact rangeOK_sound covB_sound chunk_143 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 144 := by omega
                  exact rangeOK_sound covB_sound chunk_144 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 147 then
                if h16 : i < 146 then
                  obtain rfl : i = 145 := by omega
                  exact rangeOK_sound covB_sound chunk_145 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 146 := by omega
                  exact rangeOK_sound covB_sound chunk_146 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 148 then
                  obtain rfl : i = 147 := by omega
                  exact rangeOK_sound covB_sound chunk_147 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 148 := by omega
                  exact rangeOK_sound covB_sound chunk_148 k (by omega) (by omega) r hr hn2
      else
        if h8 : i < 164 then
          if h10 : i < 156 then
            if h12 : i < 152 then
              if h14 : i < 150 then
                obtain rfl : i = 149 := by omega
                exact rangeOK_sound covB_sound chunk_149 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 151 then
                  obtain rfl : i = 150 := by omega
                  exact rangeOK_sound covB_sound chunk_150 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 151 := by omega
                  exact rangeOK_sound covB_sound chunk_151 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 154 then
                if h16 : i < 153 then
                  obtain rfl : i = 152 := by omega
                  exact rangeOK_sound covB_sound chunk_152 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 153 := by omega
                  exact rangeOK_sound covB_sound chunk_153 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 155 then
                  obtain rfl : i = 154 := by omega
                  exact rangeOK_sound covB_sound chunk_154 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 155 := by omega
                  exact rangeOK_sound covB_sound chunk_155 k (by omega) (by omega) r hr hn2
          else
            if h12 : i < 160 then
              if h14 : i < 158 then
                if h16 : i < 157 then
                  obtain rfl : i = 156 := by omega
                  exact rangeOK_sound covB_sound chunk_156 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 157 := by omega
                  exact rangeOK_sound covB_sound chunk_157 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 159 then
                  obtain rfl : i = 158 := by omega
                  exact rangeOK_sound covB_sound chunk_158 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 159 := by omega
                  exact rangeOK_sound covB_sound chunk_159 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 162 then
                if h16 : i < 161 then
                  obtain rfl : i = 160 := by omega
                  exact rangeOK_sound covB_sound chunk_160 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 161 := by omega
                  exact rangeOK_sound covB_sound chunk_161 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 163 then
                  obtain rfl : i = 162 := by omega
                  exact rangeOK_sound covB_sound chunk_162 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 163 := by omega
                  exact rangeOK_sound covB_sound chunk_163 k (by omega) (by omega) r hr hn2
        else
          if h10 : i < 171 then
            if h12 : i < 167 then
              if h14 : i < 165 then
                obtain rfl : i = 164 := by omega
                exact rangeOK_sound covB_sound chunk_164 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 166 then
                  obtain rfl : i = 165 := by omega
                  exact rangeOK_sound covB_sound chunk_165 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 166 := by omega
                  exact rangeOK_sound covB_sound chunk_166 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 169 then
                if h16 : i < 168 then
                  obtain rfl : i = 167 := by omega
                  exact rangeOK_sound covB_sound chunk_167 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 168 := by omega
                  exact rangeOK_sound covB_sound chunk_168 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 170 then
                  obtain rfl : i = 169 := by omega
                  exact rangeOK_sound covB_sound chunk_169 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 170 := by omega
                  exact rangeOK_sound covB_sound chunk_170 k (by omega) (by omega) r hr hn2
          else
            if h12 : i < 175 then
              if h14 : i < 173 then
                if h16 : i < 172 then
                  obtain rfl : i = 171 := by omega
                  exact rangeOK_sound covB_sound chunk_171 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 172 := by omega
                  exact rangeOK_sound covB_sound chunk_172 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 174 then
                  obtain rfl : i = 173 := by omega
                  exact rangeOK_sound covB_sound chunk_173 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 174 := by omega
                  exact rangeOK_sound covB_sound chunk_174 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 177 then
                if h16 : i < 176 then
                  obtain rfl : i = 175 := by omega
                  exact rangeOK_sound covB_sound chunk_175 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 176 := by omega
                  exact rangeOK_sound covB_sound chunk_176 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 178 then
                  obtain rfl : i = 177 := by omega
                  exact rangeOK_sound covB_sound chunk_177 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 178 := by omega
                  exact rangeOK_sound covB_sound chunk_178 k (by omega) (by omega) r hr hn2
    else
      if h6 : i < 209 then
        if h8 : i < 194 then
          if h10 : i < 186 then
            if h12 : i < 182 then
              if h14 : i < 180 then
                obtain rfl : i = 179 := by omega
                exact rangeOK_sound covB_sound chunk_179 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 181 then
                  obtain rfl : i = 180 := by omega
                  exact rangeOK_sound covB_sound chunk_180 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 181 := by omega
                  exact rangeOK_sound covB_sound chunk_181 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 184 then
                if h16 : i < 183 then
                  obtain rfl : i = 182 := by omega
                  exact rangeOK_sound covB_sound chunk_182 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 183 := by omega
                  exact rangeOK_sound covB_sound chunk_183 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 185 then
                  obtain rfl : i = 184 := by omega
                  exact rangeOK_sound covB_sound chunk_184 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 185 := by omega
                  exact rangeOK_sound covB_sound chunk_185 k (by omega) (by omega) r hr hn2
          else
            if h12 : i < 190 then
              if h14 : i < 188 then
                if h16 : i < 187 then
                  obtain rfl : i = 186 := by omega
                  exact rangeOK_sound covB_sound chunk_186 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 187 := by omega
                  exact rangeOK_sound covB_sound chunk_187 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 189 then
                  obtain rfl : i = 188 := by omega
                  exact rangeOK_sound covB_sound chunk_188 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 189 := by omega
                  exact rangeOK_sound covB_sound chunk_189 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 192 then
                if h16 : i < 191 then
                  obtain rfl : i = 190 := by omega
                  exact rangeOK_sound covB_sound chunk_190 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 191 := by omega
                  exact rangeOK_sound covB_sound chunk_191 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 193 then
                  obtain rfl : i = 192 := by omega
                  exact rangeOK_sound covB_sound chunk_192 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 193 := by omega
                  exact rangeOK_sound covB_sound chunk_193 k (by omega) (by omega) r hr hn2
        else
          if h10 : i < 201 then
            if h12 : i < 197 then
              if h14 : i < 195 then
                obtain rfl : i = 194 := by omega
                exact rangeOK_sound covB_sound chunk_194 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 196 then
                  obtain rfl : i = 195 := by omega
                  exact rangeOK_sound covB_sound chunk_195 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 196 := by omega
                  exact rangeOK_sound covB_sound chunk_196 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 199 then
                if h16 : i < 198 then
                  obtain rfl : i = 197 := by omega
                  exact rangeOK_sound covB_sound chunk_197 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 198 := by omega
                  exact rangeOK_sound covB_sound chunk_198 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 200 then
                  obtain rfl : i = 199 := by omega
                  exact rangeOK_sound covB_sound chunk_199 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 200 := by omega
                  exact rangeOK_sound covB_sound chunk_200 k (by omega) (by omega) r hr hn2
          else
            if h12 : i < 205 then
              if h14 : i < 203 then
                if h16 : i < 202 then
                  obtain rfl : i = 201 := by omega
                  exact rangeOK_sound covB_sound chunk_201 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 202 := by omega
                  exact rangeOK_sound covB_sound chunk_202 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 204 then
                  obtain rfl : i = 203 := by omega
                  exact rangeOK_sound covB_sound chunk_203 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 204 := by omega
                  exact rangeOK_sound covB_sound chunk_204 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 207 then
                if h16 : i < 206 then
                  obtain rfl : i = 205 := by omega
                  exact rangeOK_sound covB_sound chunk_205 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 206 := by omega
                  exact rangeOK_sound covB_sound chunk_206 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 208 then
                  obtain rfl : i = 207 := by omega
                  exact rangeOK_sound covB_sound chunk_207 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 208 := by omega
                  exact rangeOK_sound covB_sound chunk_208 k (by omega) (by omega) r hr hn2
      else
        if h8 : i < 224 then
          if h10 : i < 216 then
            if h12 : i < 212 then
              if h14 : i < 210 then
                obtain rfl : i = 209 := by omega
                exact rangeOK_sound covB_sound chunk_209 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 211 then
                  obtain rfl : i = 210 := by omega
                  exact rangeOK_sound covB_sound chunk_210 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 211 := by omega
                  exact rangeOK_sound covB_sound chunk_211 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 214 then
                if h16 : i < 213 then
                  obtain rfl : i = 212 := by omega
                  exact rangeOK_sound covB_sound chunk_212 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 213 := by omega
                  exact rangeOK_sound covB_sound chunk_213 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 215 then
                  obtain rfl : i = 214 := by omega
                  exact rangeOK_sound covB_sound chunk_214 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 215 := by omega
                  exact rangeOK_sound covB_sound chunk_215 k (by omega) (by omega) r hr hn2
          else
            if h12 : i < 220 then
              if h14 : i < 218 then
                if h16 : i < 217 then
                  obtain rfl : i = 216 := by omega
                  exact rangeOK_sound covB_sound chunk_216 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 217 := by omega
                  exact rangeOK_sound covB_sound chunk_217 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 219 then
                  obtain rfl : i = 218 := by omega
                  exact rangeOK_sound covB_sound chunk_218 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 219 := by omega
                  exact rangeOK_sound covB_sound chunk_219 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 222 then
                if h16 : i < 221 then
                  obtain rfl : i = 220 := by omega
                  exact rangeOK_sound covB_sound chunk_220 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 221 := by omega
                  exact rangeOK_sound covB_sound chunk_221 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 223 then
                  obtain rfl : i = 222 := by omega
                  exact rangeOK_sound covB_sound chunk_222 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 223 := by omega
                  exact rangeOK_sound covB_sound chunk_223 k (by omega) (by omega) r hr hn2
        else
          if h10 : i < 231 then
            if h12 : i < 227 then
              if h14 : i < 225 then
                obtain rfl : i = 224 := by omega
                exact rangeOK_sound covB_sound chunk_224 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 226 then
                  obtain rfl : i = 225 := by omega
                  exact rangeOK_sound covB_sound chunk_225 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 226 := by omega
                  exact rangeOK_sound covB_sound chunk_226 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 229 then
                if h16 : i < 228 then
                  obtain rfl : i = 227 := by omega
                  exact rangeOK_sound covB_sound chunk_227 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 228 := by omega
                  exact rangeOK_sound covB_sound chunk_228 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 230 then
                  obtain rfl : i = 229 := by omega
                  exact rangeOK_sound covB_sound chunk_229 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 230 := by omega
                  exact rangeOK_sound covB_sound chunk_230 k (by omega) (by omega) r hr hn2
          else
            if h12 : i < 235 then
              if h14 : i < 233 then
                if h16 : i < 232 then
                  obtain rfl : i = 231 := by omega
                  exact rangeOK_sound covB_sound chunk_231 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 232 := by omega
                  exact rangeOK_sound covB_sound chunk_232 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 234 then
                  obtain rfl : i = 233 := by omega
                  exact rangeOK_sound covB_sound chunk_233 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 234 := by omega
                  exact rangeOK_sound covB_sound chunk_234 k (by omega) (by omega) r hr hn2
            else
              if h14 : i < 237 then
                if h16 : i < 236 then
                  obtain rfl : i = 235 := by omega
                  exact rangeOK_sound covB_sound chunk_235 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 236 := by omega
                  exact rangeOK_sound covB_sound chunk_236 k (by omega) (by omega) r hr hn2
              else
                if h16 : i < 238 then
                  obtain rfl : i = 237 := by omega
                  exact rangeOK_sound covB_sound chunk_237 k (by omega) (by omega) r hr hn2
                else
                  obtain rfl : i = 238 := by omega
                  exact rangeOK_sound covB_sound chunk_238 k (by omega) (by omega) r hr hn2

/-- Every n with 2 ≤ n < 100,380,000 satisfies Erdős–Straus. -/
theorem ES_upto (n : Nat) (h2 : 2 ≤ n) (hn : n < 100380000) : ES n := by
  if hm : n % 840 ∈ EXC then
    have e : 840 * (n / 840) + n % 840 = n := Nat.div_add_mod n 840
    exact e ▸ hard_upto _ (n / 840) _ rfl (by omega) hm (by omega)
  else exact mordell n h2 hm
