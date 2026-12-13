module

public import ErdosStrausRange.R1

@[expose] public section

/-! `R1T` holds every class mod M1 that `covLo` leaves: a kernel loop over the 46,189 classes mod M1 in each of
Mordell's six classes mod 840 (`R1_complete`). -/

/-- Class `c + 840·t` is sieved by `covLo` or listed in `R1T`. -/
noncomputable def complF (c t : Nat) : Bool := covLo (c + 840 * t) || R1T.mem (c + 840 * t)

theorem compl_1 : allLT (complF 1) 46189 = true := by decide +kernel
theorem compl_121 : allLT (complF 121) 46189 = true := by decide +kernel
theorem compl_169 : allLT (complF 169) 46189 = true := by decide +kernel
theorem compl_289 : allLT (complF 289) 46189 = true := by decide +kernel
theorem compl_361 : allLT (complF 361) 46189 = true := by decide +kernel
theorem compl_529 : allLT (complF 529) 46189 = true := by decide +kernel

theorem R1_complete (n : Nat) (h : covLo n = false) : n % M1 ∈ R1T.toList := by
  rw [← covLo_mod] at h
  have hr : n % M1 < 38798760 := Nat.mod_lt _ (by decide)
  generalize n % M1 = r at h hr
  have he : isExc (r % 840) = true := by
    simp only [covLo, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    exact h.1.1.1.1
  have ht : r / 840 < 46189 := by omega
  have hrt : r = r % 840 + 840 * (r / 840) := by omega
  have key : complF (r % 840) (r / 840) = true := by
    simp only [isExc, Bool.or_eq_true, Nat.beq_eq] at he
    rcases he with ((((he | he) | he) | he) | he) | he <;> rw [he]
    · exact allLT_sound compl_1 _ ht
    · exact allLT_sound compl_121 _ ht
    · exact allLT_sound compl_169 _ ht
    · exact allLT_sound compl_289 _ ht
    · exact allLT_sound compl_361 _ ht
    · exact allLT_sound compl_529 _ ht
  simp only [complF, ← hrt, Bool.or_eq_true] at key
  rcases key with k | k
  · rw [h] at k; simp at k
  · exact NatTree.mem_sound k

/-- **The range theorem**: if every class of `R1T` is solved in every period below K, then ES n for every
2 ≤ n < K·M1. -/
theorem ES_lt_of_range {K : Nat} (hK : RangeOK R1T K) (n : Nat) (h2 : 2 ≤ n) (hn : n < K * M1) : ES n := by
  cases hc : covLo n
  · have hm := R1_complete n hc
    have hk : n / M1 < K := Nat.div_lt_iff_lt_mul (by decide) |>.mpr hn
    have := hK (n / M1) hk (n % M1) hm (by rw [Nat.mul_comm, Nat.div_add_mod]; exact h2)
    rwa [Nat.mul_comm, Nat.div_add_mod] at this
  · exact covLo_sound h2 hc
