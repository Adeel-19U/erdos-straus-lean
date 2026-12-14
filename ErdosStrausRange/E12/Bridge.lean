module

public import ErdosStrausRange.E12.Basic
public import ErdosStrausRange.E11.Complete

@[expose] public section

/-! From the 23 slices (every period `m < K` of every open class mod `M2`) to ES below `K·M2`, through E11's
completeness `R2S_compl` and `ES_lt_of_rangeU`. -/

theorem ES_lt_of_slices {K : Nat} (h : ∀ j, j < 23 → SliceOK K j (R2S.getD j [])) (n : Nat) (h2 : 2 ≤ n)
    (hn : n < K * M2) : ES n := by
  have hK : K * M2 = 23 * K * M1 := by
    show K * 892371480 = 23 * K * 38798760
    omega
  refine ES_lt_of_rangeU R2S_compl R2S_len (K := 23 * K) ?_ n h2 (hK ▸ hn)
  intro u hu r hr h2'
  have hm : u / 23 < K := by omega
  have e : u * M1 + r = u / 23 * M2 + (u % 23 * M1 + r) := by
    show u * 38798760 + r = u / 23 * 892371480 + (u % 23 * 38798760 + r)
    omega
  rw [e] at h2' ⊢
  exact h (u % 23) (Nat.mod_lt _ (by decide)) r hr (u / 23) hm h2'
