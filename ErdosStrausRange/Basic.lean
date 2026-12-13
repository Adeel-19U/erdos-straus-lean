module

public import ErdosStraus.Subclasses
public import ErdosStraus.Tree
public import ErdosStraus.Distinct
public import ErdosStrausRange.Masks

@[expose] public section

/-!
# A kernel-checked range: the checker and its soundness (Brief 128)

`ES_covered` proves ES n for every n ≥ 2 except those whose classes mod 840·q (q = 11, …, 43) are all
left open. Below a bound `K·M1` (`M1 = 38,798,760 = 840·11·13·17·19`) what is left is handled here:

* `covLo`/`covHi`: the sieve of `ES_covered` as bit tests on the masks of `Masks.lean` (`covB_sound`);
* `R1T`: the classes mod `M1` that `covLo` leaves (21,776), as a search tree; `R1_complete` (a kernel loop over
  the 277,134 classes mod M1 in Mordell's six classes mod 840) proves nothing else is left;
* `goK`: for each period `k` and each `r ∈ R1T`, `n = k·M1 + r` is either sieved by `covHi` or takes the next
  data entry, a packed natural number `e` (`entF`): `e % 4 = 0`: `d = e / 4` divides n, `2 ≤ d`, `covB d`
  (so ES d by the sieve, then ES n by `ES_of_dvd`); `e % 4 ∈ {1, 2}`: a Type I/II witness (a, b, c) for n
  itself (`witOK n 0`), packed as `((a·2³² + b)·2²⁰ + c)·4 + kind`; `e % 4 = 3`: a divisor d of n and a
  witness for d (for the rare n, such as p² with p ≡ 1 mod 840, with no sieved divisor).

The data are written by `scripts/es_range_gen.py` (a guide only); the kernel checks every entry.
-/

/-- `M1 = 840·11·13·17·19`. -/
def M1 : Nat := 38798760

/-- Bit `i` of `B`, with the kernel's primitive operations. -/
def bitB (B i : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight B i) 1) 1

def isExc (x : Nat) : Bool :=
  Nat.beq x 1 || Nat.beq x 121 || Nat.beq x 169 || Nat.beq x 289 || Nat.beq x 361 || Nat.beq x 529

theorem isExc_false {x : Nat} (h : isExc x = false) : x ∉ EXC := by
  have ne : ∀ a b, Nat.beq a b = false → a ≠ b := fun a b h e => by subst e; simp [Nat.beq_refl] at h
  simp only [isExc, Bool.or_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have := ne _ _ h1; have := ne _ _ h2; have := ne _ _ h3; have := ne _ _ h4; have := ne _ _ h5; have := ne _ _ h6
  intro hm
  simp only [EXC, List.mem_cons, List.not_mem_nil, or_false] at hm
  omega

/-- All `x < N` pass `f`. -/
def allLT (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => f k && allLT f k

theorem allLT_sound {f : Nat → Bool} : ∀ {N}, allLT f N = true → ∀ x, x < N → f x = true
  | 0, _, x, hx => absurd hx (Nat.not_lt_zero x)
  | k + 1, h, x, hx => by
    simp only [allLT, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | rfl
    · exact allLT_sound h.2 x hx
    · exact h.1

/-- A mask for the prime q: every set bit x < 840·q is a class in `S` or a multiple of q. -/
def maskF (B q : Nat) (S : List Nat) (x : Nat) : Bool := !bitB B x || S.elem x || Nat.beq (x % q) 0

theorem ES_of_mask {B q : Nat} {S : List Nat} (hB : allLT (maskF B q S) (840 * q) = true)
    (hS : ∀ n, 0 < n → n % (840 * q) ∈ S → ES n) (hq2 : 2 ≤ q) (hqE : q % 840 ∉ EXC)
    {n : Nat} (hn : 0 < n) (h : bitB B (n % (840 * q)) = true) : ES n := by
  have hq : 0 < 840 * q := by omega
  have := allLT_sound hB (n % (840 * q)) (Nat.mod_lt _ hq)
  simp only [maskF, h, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.elem_iff,
    Nat.beq_eq] at this
  rcases this with h1 | h1
  · exact hS n hn h1
  · have : q ∣ n := by
      rw [Nat.mod_mod_of_dvd n (Nat.dvd_mul_left q 840)] at h1
      exact Nat.dvd_of_mod_eq_zero h1
    exact ES_of_easy_divisor hq2 hqE this hn

theorem B11_ok : allLT (maskF B11 11 SUB_9240) (840 * 11) = true := by decide +kernel
theorem B13_ok : allLT (maskF B13 13 SUB_10920) (840 * 13) = true := by decide +kernel
theorem B17_ok : allLT (maskF B17 17 SUB_14280) (840 * 17) = true := by decide +kernel
theorem B19_ok : allLT (maskF B19 19 SUB_15960) (840 * 19) = true := by decide +kernel
theorem B23_ok : allLT (maskF B23 23 SUB_19320) (840 * 23) = true := by decide +kernel
theorem B29_ok : allLT (maskF B29 29 SUB_24360) (840 * 29) = true := by decide +kernel
theorem B31_ok : allLT (maskF B31 31 SUB_26040) (840 * 31) = true := by decide +kernel
theorem B37_ok : allLT (maskF B37 37 SUB_31080) (840 * 37) = true := by decide +kernel
theorem B41_ok : allLT (maskF B41 41 SUB_34440) (840 * 41) = true := by decide +kernel
theorem B43_ok : allLT (maskF B43 43 SUB_36120) (840 * 43) = true := by decide +kernel

/-- The sieve by 840, 11, 13, 17, 19 (it depends only on n mod M1). -/
def covLo (n : Nat) : Bool :=
  !isExc (n % 840) || bitB B11 (n % 9240) || bitB B13 (n % 10920) || bitB B17 (n % 14280) ||
    bitB B19 (n % 15960)

/-- The sieve by 23, …, 43. -/
def covHi (n : Nat) : Bool :=
  bitB B23 (n % 19320) || bitB B29 (n % 24360) || bitB B31 (n % 26040) || bitB B37 (n % 31080) ||
    bitB B41 (n % 34440) || bitB B43 (n % 36120)

def covB (n : Nat) : Bool := covLo n || covHi n

theorem covLo_sound {n : Nat} (h2 : 2 ≤ n) (h : covLo n = true) : ES n := by
  have hn : 0 < n := by omega
  simp only [covLo, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  rcases h with (((h | h) | h) | h) | h
  · exact mordell n h2 (isExc_false h)
  · exact ES_of_mask (q := 11) B11_ok (fun n hn h => cover_9240 n hn h) (by decide) (by decide) hn h
  · exact ES_of_mask (q := 13) B13_ok (fun n hn h => cover_10920 n hn h) (by decide) (by decide) hn h
  · exact ES_of_mask (q := 17) B17_ok (fun n hn h => cover_14280 n hn h) (by decide) (by decide) hn h
  · exact ES_of_mask (q := 19) B19_ok (fun n hn h => cover_15960 n hn h) (by decide) (by decide) hn h

theorem covHi_sound {n : Nat} (hn : 0 < n) (h : covHi n = true) : ES n := by
  simp only [covHi, Bool.or_eq_true] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact ES_of_mask (q := 23) B23_ok (fun n hn h => cover_19320 n hn h) (by decide) (by decide) hn h
  · exact ES_of_mask (q := 29) B29_ok (fun n hn h => cover_24360 n hn h) (by decide) (by decide) hn h
  · exact ES_of_mask (q := 31) B31_ok (fun n hn h => cover_26040 n hn h) (by decide) (by decide) hn h
  · exact ES_of_mask (q := 37) B37_ok (fun n hn h => cover_31080 n hn h) (by decide) (by decide) hn h
  · exact ES_of_mask (q := 41) B41_ok (fun n hn h => cover_34440 n hn h) (by decide) (by decide) hn h
  · exact ES_of_mask (q := 43) B43_ok (fun n hn h => cover_36120 n hn h) (by decide) (by decide) hn h

theorem covB_sound {n : Nat} (h2 : 2 ≤ n) (h : covB n = true) : ES n := by
  simp only [covB, Bool.or_eq_true] at h
  rcases h with h | h
  · exact covLo_sound h2 h
  · exact covHi_sound (by omega) h

/-- `covLo` only depends on n mod M1. -/
theorem covLo_mod (n : Nat) : covLo (n % M1) = covLo n := by
  simp only [covLo, M1]
  rw [Nat.mod_mod_of_dvd n (by decide : 840 ∣ 38798760), Nat.mod_mod_of_dvd n (by decide : 9240 ∣ 38798760),
    Nat.mod_mod_of_dvd n (by decide : 10920 ∣ 38798760), Nat.mod_mod_of_dvd n (by decide : 14280 ∣ 38798760),
    Nat.mod_mod_of_dvd n (by decide : 15960 ∣ 38798760)]

/-- A packed Type I/II witness for n: `((a·2³² + b)·2²⁰ + c)·4 + kind`. -/
def entW (n e : Nat) : Bool :=
  witF n 0 (Nat.land e 3, Nat.shiftRight e 54, Nat.land (Nat.shiftRight e 22) 4294967295,
    Nat.land (Nat.shiftRight e 2) 1048575)

theorem entW_sound {n e : Nat} (hn : 0 < n) (h : entW n e = true) : ES n := by
  simp only [entW] at h
  rw [witF_eq] at h
  exact witOK_sound (M := 0) hn (by rw [Nat.mod_zero]; exact h)

/-- One data entry for n (see the module doc; kind 3: `e = (w·2³⁶ + d)·4 + 3`, d ∣ n with witness w for d). -/
def entF (n e : Nat) : Bool :=
  let k := Nat.land e 3
  bif Nat.beq k 0 then
    (let d := Nat.shiftRight e 2
     Nat.ble 2 d && Nat.beq (Nat.mod n d) 0 && covB d)
  else bif Nat.beq k 3 then
    (let d := Nat.land (Nat.shiftRight e 2) 68719476735
     Nat.ble 2 d && Nat.beq (Nat.mod n d) 0 && entW d (Nat.shiftRight e 38))
  else entW n e

theorem entF_sound {n e : Nat} (hn : 0 < n) (h : entF n e = true) : ES n := by
  simp only [entF] at h
  cases hk : Nat.beq (Nat.land e 3) 0 <;> simp only [hk, Bool.cond_true, Bool.cond_false] at h
  · cases hk3 : Nat.beq (Nat.land e 3) 3 <;> simp only [hk3, Bool.cond_true, Bool.cond_false] at h
    · exact entW_sound hn h
    · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
      obtain ⟨⟨h2, hd⟩, hc⟩ := h
      exact ES_of_dvd (entW_sound (by omega) hc) (Nat.dvd_of_mod_eq_zero hd) hn
  · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
    obtain ⟨⟨h2, hd⟩, hc⟩ := h
    exact ES_of_dvd (covB_sound h2 hc) (Nat.dvd_of_mod_eq_zero hd) hn

/-- One period: walk the tree in order, consuming entries. -/
def goT (base : Nat) : NatTree → List Nat → Option (List Nat)
  | .leaf, ds => some ds
  | .node l k r, ds =>
    match goT base l ds with
    | none => none
    | some ds1 =>
      bif Nat.blt (base + k) 2 || covHi (base + k) then goT base r ds1
      else match ds1 with
        | [] => none
        | e :: ds2 => bif entF (base + k) e then goT base r ds2 else none

theorem goT_sound (base : Nat) : ∀ (t : NatTree) (ds ds' : List Nat), goT base t ds = some ds' →
    ∀ r ∈ t.toList, 2 ≤ base + r → ES (base + r)
  | .leaf, _, _, _, r, hr, _ => by simp [NatTree.toList] at hr
  | .node l k rt, ds, ds', h, r, hr, h2 => by
    simp only [goT] at h
    split at h
    · simp at h
    · rename_i ds1 h1
      have hmid : 2 ≤ base + k → ES (base + k) := fun h2k => by
        cases hc : (Nat.blt (base + k) 2 || covHi (base + k))
        · simp only [hc, Bool.cond_false] at h
          split at h
          · simp at h
          · rename_i e ds2
            cases he : entF (base + k) e
            · simp [he] at h
            · exact entF_sound (by omega) he
        · simp only [Bool.or_eq_true, Nat.blt_eq] at hc
          rcases hc with hc | hc
          · omega
          · exact covHi_sound (by omega) hc
      have hright : ∃ ds2, goT base rt ds2 = some ds' := by
        cases hc : (Nat.blt (base + k) 2 || covHi (base + k))
        · simp only [hc, Bool.cond_false] at h
          split at h
          · simp at h
          · rename_i e ds2
            cases he : entF (base + k) e
            · simp [he] at h
            · simp only [he, Bool.cond_true] at h; exact ⟨_, h⟩
        · simp only [hc, Bool.cond_true] at h; exact ⟨_, h⟩
      simp only [NatTree.toList, List.mem_append, List.mem_cons] at hr
      rcases hr with hr | rfl | hr
      · exact goT_sound base l ds ds1 h1 r hr h2
      · exact hmid h2
      · obtain ⟨ds2, h3⟩ := hright
        exact goT_sound base rt ds2 ds' h3 r hr h2

/-- `j` periods from period `k`. -/
def goK (t : NatTree) : Nat → Nat → List Nat → Bool
  | 0, _, ds => ds.isEmpty
  | j + 1, k, ds =>
    match goT (k * M1) t ds with
    | none => false
    | some ds' => goK t j (k + 1) ds'

/-- Every class of `t` in every period below `K` is solved. -/
def RangeOK (t : NatTree) (K : Nat) : Prop :=
  ∀ k, k < K → ∀ r ∈ t.toList, 2 ≤ k * M1 + r → ES (k * M1 + r)

theorem RangeOK.zero (t : NatTree) : RangeOK t 0 := fun _ h => absurd h (Nat.not_lt_zero _)

theorem goK_sound (t : NatTree) : ∀ (j k : Nat) (ds : List Nat), goK t j k ds = true →
    RangeOK t k → RangeOK t (k + j)
  | 0, k, _, _, hk => hk
  | j + 1, k, ds, h, hk => by
    simp only [goK] at h
    split at h
    · simp at h
    · rename_i ds' h1
      have hk1 : RangeOK t (k + 1) := fun k' hk' r hr h2 => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hk' | rfl
        · exact hk k' hk' r hr h2
        · exact goT_sound _ t ds ds' h1 r hr h2
      have := goK_sound t j (k + 1) ds' h hk1
      rwa [Nat.add_assoc, Nat.add_comm 1 j] at this
