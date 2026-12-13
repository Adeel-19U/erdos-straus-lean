module

public import ErdosStrausRange.Complete
public import ErdosStraus.Salez7

@[expose] public section

/-!
# A cheaper certified range: the Salez filter at period `M2`, and kernel trial division (Brief 142)

The design of `ErdosStrausRange/Basic.lean` (Brief 128) walks the 21,776 classes `R1T` mod `M1 = 38,798,760`
in every period and certifies each `n` the sieve leaves with a data entry. Here:

* **Period `M2 = 23·M1 = 892,371,480`.** The classes mod `M2` above `R1T` that the 23-mask leaves and that
  `ES_salez7` does not close (`salezOK`: a non-residue mod some `q ≤ 23`, `nonSqB`, and not one of the 2,720
  listed classes) are the 145,280 classes `R2D j` (`j < 23`, residue `r` mod `M1`, class `j·M1 + r`), stored as
  26-bit residues packed 40 to a word (`R2W`, decoded by `decA`). `mergeT` (one kernel walk per `j` over
  `R1T`) proves that nothing else is open (`complAll`, `ES_lt_of_rangeU`).
* The walk goes by *units*: unit `u` is slice `u % 23` shifted by `u·M1`, so the units `23k, …, 23k + 22` are
  period `k` of `M2`, and chunks can cut a period anywhere (`goU`, `RangeOKU`).
* The sieve by 29, …, 43 uses small masks on the six classes (`covHiS`, checked against `B29`, …, `B43` by
  `smallOK`).
* **Kernel trial division** (`tdivL`): `g = gcd(n, P)` for products `P` of the primes in `[47, 300)`,
  `[300, 3000)`, `[3000, 10⁵)`; if `2 ≤ g` and the sieve solves `g` (`covB g`), then `ES n` by `ES_of_dvd`.
  `Nat.gcd` is a kernel-accelerated (GMP) operation, so composite `n` need no data.
* What is left takes a data entry `entF3` (as `entF` of Brief 128, with a 48-bit `b`; mostly Type I/II
  witnesses for primes).

The words and the data are written by `scripts/es_range3_gen.py` (a guide only); the kernel checks everything.
-/

/-- `M2 = 23·M1 = 840·11·13·17·19·23`. -/
def M2 : Nat := 892371480

/-! ## The Salez filter, with quadratic-residue masks -/

/-- Bit `x` of `QRq` is set iff `x` is a square mod `q` (`x < q`). -/
def QR11 : Nat := 0x23b
def QR13 : Nat := 0x161b
def QR17 : Nat := 0x1a317
def QR19 : Nat := 0x30af3
def QR23 : Nat := 0x5335f

/-- `s` is a non-residue mod one of 11, 13, 17, 19, 23. -/
def nonSqB (s : Nat) : Bool :=
  !bitB QR11 (s % 11) || !bitB QR13 (s % 13) || !bitB QR17 (s % 17) || !bitB QR19 (s % 19) ||
    !bitB QR23 (s % 23)

theorem qr11_ok : allLT (fun b => bitB QR11 (b * b % 11)) 11 = true := by decide +kernel
theorem qr13_ok : allLT (fun b => bitB QR13 (b * b % 13)) 13 = true := by decide +kernel
theorem qr17_ok : allLT (fun b => bitB QR17 (b * b % 17)) 17 = true := by decide +kernel
theorem qr19_ok : allLT (fun b => bitB QR19 (b * b % 19)) 19 = true := by decide +kernel
theorem qr23_ok : allLT (fun b => bitB QR23 (b * b % 23)) 23 = true := by decide +kernel

theorem nonSqB_sound {s : Nat} (h : nonSqB s = true) :
    ∀ a, Nat.gcd a 892371480 = 1 → a * a % 892371480 ≠ s % 892371480 := by
  intro a _ he
  have key : ∀ q Q, q ∣ 892371480 → 0 < q → allLT (fun b => bitB Q (b * b % q)) q = true →
      (!bitB Q (s % q)) = true → False := by
    intro q Q hq hq0 hQ hs
    have h1 : a * a % q = s % q := by
      rw [← Nat.mod_mod_of_dvd (a * a) hq, he, Nat.mod_mod_of_dvd s hq]
    have h2 : (a % q) * (a % q) % q = s % q := by rw [← Nat.mul_mod]; exact h1
    have h3 := allLT_sound hQ (a % q) (Nat.mod_lt _ hq0)
    rw [h2] at h3
    rw [h3] at hs
    contradiction
  simp only [nonSqB, Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · exact key 11 QR11 (by decide) (by decide) qr11_ok h
  · exact key 13 QR13 (by decide) (by decide) qr13_ok h
  · exact key 17 QR17 (by decide) (by decide) qr17_ok h
  · exact key 19 QR19 (by decide) (by decide) qr19_ok h
  · exact key 23 QR23 (by decide) (by decide) qr23_ok h

/-- Every element of the list is found by the tree search. -/
def allMemT (t : NatTree) : List Nat → Bool
  | [] => true
  | c :: l => t.mem c && allMemT t l

theorem allMemT_sound {t : NatTree} : ∀ {l : List Nat}, allMemT t l = true → ∀ c ∈ l, t.mem c = true
  | [], _, c, hc => by simp at hc
  | a :: l, h, c, hc => by
    simp only [allMemT, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact allMemT_sound h.2 c hc

theorem salez7ListedT_all : allMemT salez7ListedT salez7Listed = true := by decide +kernel

/-- The class `s` mod `M2` is closed by `ES_salez7`. -/
noncomputable def salezB (s : Nat) : Bool := nonSqB s && !salez7ListedT.mem s

theorem salezB_sound {s x : Nat} (h : salezB s = true) (hx : x % 892371480 = s) (h2 : 2 ≤ x) : ES x := by
  simp only [salezB, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h3⟩ := h
  apply ES_salez7 x h2
  · intro a ha
    have := nonSqB_sound h1 a ha
    rwa [← hx, Nat.mod_mod] at this
  · rw [hx]
    intro hm
    rw [allMemT_sound salez7ListedT_all s hm] at h3
    contradiction

/-! ## The open classes mod `M2`, packed -/

/-- One word: up to 40 residues of 26 bits (a zero field ends the word). -/
def unpackA (w : Nat) : Nat → List Nat
  | 0 => []
  | f + 1 =>
    let r := Nat.land w 67108863
    bif Nat.beq r 0 then [] else r :: unpackA (Nat.shiftRight w 26) f

/-- Decode a list of words. -/
def decA : List Nat → List Nat
  | [] => []
  | w :: ws => unpackA w 40 ++ decA ws

/-- For every residue `r` of the first list either `c r` (the class is closed) or `r` is the next element of
`rs` (the open residues). -/
def mergeChk (c : Nat → Bool) : List Nat → List Nat → Bool
  | [], _ => true
  | r :: r1s, [] => c r && mergeChk c r1s []
  | r :: r1s, x :: rs' => bif Nat.beq r x then mergeChk c r1s rs' else c r && mergeChk c r1s (x :: rs')

theorem mergeChk_sound {c : Nat → Bool} : ∀ {r1s rs : List Nat}, mergeChk c r1s rs = true → ∀ r ∈ r1s,
    c r = true ∨ r ∈ rs
  | [], _, _, r, hr => by simp at hr
  | a :: r1s, [], h, r, hr => by
    simp only [mergeChk, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Or.inl h.1
    · exact mergeChk_sound h.2 r hr
  | a :: r1s, x :: rs, h, r, hr => by
    simp only [mergeChk] at h
    cases hb : Nat.beq a x
    · simp only [hb, Bool.cond_false, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inl h.1
      · exact mergeChk_sound h.2 r hr
    · simp only [hb, Bool.cond_true] at h
      have hax : a = x := Nat.eq_of_beq_eq_true hb
      rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inr (by rw [hax]; exact List.mem_cons_self)
      · rcases mergeChk_sound h r hr with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h1)

/-- `mergeChk` on a search tree, walked in order (no list of the tree is built). -/
def mergeT (c : Nat → Bool) : NatTree → List Nat → Option (List Nat)
  | .leaf, rs => some rs
  | .node l k r, rs =>
    match mergeT c l rs with
    | none => none
    | some [] => bif c k then mergeT c r [] else none
    | some (x :: rs2) =>
      bif Nat.beq k x then mergeT c r rs2 else bif c k then mergeT c r (x :: rs2) else none

theorem mergeT_sound {c : Nat → Bool} : ∀ {t : NatTree} {rs rs' : List Nat}, mergeT c t rs = some rs' →
    (∀ y ∈ t.toList, c y = true ∨ y ∈ rs) ∧ (∀ y ∈ rs', y ∈ rs)
  | .leaf, _, _, h => by
    simp only [mergeT, Option.some.injEq] at h
    subst h
    exact ⟨fun y hy => by simp [NatTree.toList] at hy, fun y hy => hy⟩
  | .node l k r, rs, rs', h => by
    simp only [mergeT] at h
    split at h
    · simp at h
    · rename_i h1
      obtain ⟨hl, hl'⟩ := mergeT_sound h1
      cases hk : c k <;> simp only [hk, Bool.cond_true, Bool.cond_false] at h
      · simp at h
      · obtain ⟨hr, hr'⟩ := mergeT_sound h
        refine ⟨fun y hy => ?_, fun y hy => by simp at hr'; exact absurd (hr' y hy) (by simp)⟩
        simp only [NatTree.toList, List.mem_append, List.mem_cons] at hy
        rcases hy with hy | rfl | hy
        · exact hl y hy
        · exact Or.inl hk
        · rcases hr y hy with h2 | h2
          · exact Or.inl h2
          · simp at h2
    · rename_i x rs2 h1
      obtain ⟨hl, hl'⟩ := mergeT_sound h1
      cases hb : Nat.beq k x <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h
      · cases hk : c k <;> simp only [hk, Bool.cond_true, Bool.cond_false] at h
        · simp at h
        · obtain ⟨hr, hr'⟩ := mergeT_sound h
          refine ⟨fun y hy => ?_, fun y hy => hl' y (hr' y hy)⟩
          simp only [NatTree.toList, List.mem_append, List.mem_cons] at hy
          rcases hy with hy | rfl | hy
          · exact hl y hy
          · exact Or.inl hk
          · rcases hr y hy with h2 | h2
            · exact Or.inl h2
            · exact Or.inr (hl' y h2)
      · obtain ⟨hr, hr'⟩ := mergeT_sound h
        have hkx : k = x := Nat.eq_of_beq_eq_true hb
        refine ⟨fun y hy => ?_, fun y hy => hl' y (List.mem_cons_of_mem _ (hr' y hy))⟩
        simp only [NatTree.toList, List.mem_append, List.mem_cons] at hy
        rcases hy with hy | rfl | hy
        · exact hl y hy
        · exact Or.inr (hl' y (by rw [hkx]; exact List.mem_cons_self))
        · rcases hr y hy with h2 | h2
          · exact Or.inl h2
          · exact Or.inr (hl' y (List.mem_cons_of_mem _ h2))

/-- The class `j·M1 + r` is closed by the 23-mask or by `ES_salez7`. -/
noncomputable def closedB (j r : Nat) : Bool := bitB B23 ((j * M1 + r) % 19320) || salezB (j * M1 + r)

/-! ## Kernel trial division -/

/-- `n` has a factor `g = gcd(n, P)` with `2 ≤ g` that the sieve solves. -/
def tdivB (P n : Nat) : Bool :=
  let g := Nat.gcd n P
  Nat.ble 2 g && covB g

theorem tdivB_sound {P n : Nat} (hn : 0 < n) (h : tdivB P n = true) : ES n := by
  simp only [tdivB, Bool.and_eq_true, Nat.ble_eq] at h
  exact ES_of_dvd (covB_sound h.1 h.2) (Nat.gcd_dvd_left n P) hn

/-- Bit position for `x < 840·q` with `x % 840 ∈ {1, 121, 169, 289, 361, 529}`: `x / 840 + 64·(x % 840 / 64)`
(the six values of `x % 840 / 64` are distinct and `x / 840 < 64`). -/
def posS (x : Nat) : Nat := x / 840 + 64 * (x % 840 / 64)

/-- A small mask `S` (at most 576 bits) agrees with the mask `B` of `q` on the six classes. -/
def smallF (S B : Nat) (x : Nat) : Bool := !isExc (x % 840) || !bitB S (posS x) || bitB B x

theorem small_sound {S B q n : Nat} (hS : allLT (smallF S B) (840 * q) = true) (hq : 0 < q)
    (he : isExc (n % 840) = true) (h : bitB S (posS (n % (840 * q))) = true) : bitB B (n % (840 * q)) = true := by
  have := allLT_sound hS (n % (840 * q)) (Nat.mod_lt _ (by omega))
  have h840 : n % (840 * q) % 840 = n % 840 := Nat.mod_mod_of_dvd n (Nat.dvd_mul_right 840 q)
  simp only [smallF, h840, he, h, Bool.not_true, Bool.false_or] at this
  exact this

/-- The sieve by 29, …, 43 on the six classes, with small masks (`S29`, …, `S43` in `Words.lean`). -/
def covHiS (S29 S31 S37 S41 S43 n : Nat) : Bool :=
  bitB S29 (posS (n % 24360)) || bitB S31 (posS (n % 26040)) || bitB S37 (posS (n % 31080)) ||
    bitB S41 (posS (n % 34440)) || bitB S43 (posS (n % 36120))

/-- The five small masks are checked against `B29`, …, `B43`. -/
def smallOK (S29 S31 S37 S41 S43 : Nat) : Prop :=
  allLT (smallF S29 B29) 24360 = true ∧ allLT (smallF S31 B31) 26040 = true ∧
    allLT (smallF S37 B37) 31080 = true ∧ allLT (smallF S41 B41) 34440 = true ∧
    allLT (smallF S43 B43) 36120 = true

theorem covHiS_sound {S29 S31 S37 S41 S43 n : Nat} (hS : smallOK S29 S31 S37 S41 S43) (h2 : 2 ≤ n)
    (h : covHiS S29 S31 S37 S41 S43 n = true) : ES n := by
  cases he : isExc (n % 840)
  · exact mordell n h2 (isExc_false he)
  · obtain ⟨h29, h31, h37, h41, h43⟩ := hS
    apply covHi_sound (by omega)
    simp only [covHiS, Bool.or_eq_true] at h
    simp only [covHi, Bool.or_eq_true]
    rcases h with (((h | h) | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (small_sound (q := 29) h29 (by decide) he h)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (small_sound (q := 31) h31 (by decide) he h))))
    · exact Or.inl (Or.inl (Or.inr (small_sound (q := 37) h37 (by decide) he h)))
    · exact Or.inl (Or.inr (small_sound (q := 41) h41 (by decide) he h))
    · exact Or.inr (small_sound (q := 43) h43 (by decide) he h)

/-- Trial division by a list of products. -/
def tdivL (n : Nat) : List Nat → Bool
  | [] => false
  | P :: Ps => tdivB P n || tdivL n Ps

theorem tdivL_sound {n : Nat} (hn : 0 < n) : ∀ {Ps : List Nat}, tdivL n Ps = true → ES n
  | [], h => by simp [tdivL] at h
  | P :: Ps, h => by
    simp only [tdivL, Bool.or_eq_true] at h
    rcases h with h | h
    · exact tdivB_sound hn h
    · exact tdivL_sound hn h

/-! ## Data entries (wider than `entF`: `b < 2⁴⁸`) -/

/-- A packed Type I/II witness for n: `((a·2⁴⁸ + b)·2²⁰ + c)·4 + kind`. -/
def entW3 (n e : Nat) : Bool :=
  witF n 0 (Nat.land e 3, Nat.shiftRight e 70, Nat.land (Nat.shiftRight e 22) 281474976710655,
    Nat.land (Nat.shiftRight e 2) 1048575)

theorem entW3_sound {n e : Nat} (hn : 0 < n) (h : entW3 n e = true) : ES n := by
  simp only [entW3] at h
  rw [witF_eq] at h
  exact witOK_sound (M := 0) hn (by rw [Nat.mod_zero]; exact h)

/-- One data entry for n: `e % 4 = 0`: a divisor `d = e / 4` with `covB d`; `e % 4 = 3`:
`e = (w·2³⁶ + d)·4 + 3`, a divisor d of n with the witness w (`entW3`) for d; otherwise a witness for n. -/
def entF3 (n e : Nat) : Bool :=
  let k := Nat.land e 3
  bif Nat.beq k 0 then
    (let d := Nat.shiftRight e 2
     Nat.ble 2 d && Nat.beq (Nat.mod n d) 0 && covB d)
  else bif Nat.beq k 3 then
    (let d := Nat.land (Nat.shiftRight e 2) 68719476735
     Nat.ble 2 d && Nat.beq (Nat.mod n d) 0 && entW3 d (Nat.shiftRight e 38))
  else entW3 n e

theorem entF3_sound {n e : Nat} (hn : 0 < n) (h : entF3 n e = true) : ES n := by
  simp only [entF3] at h
  cases hk : Nat.beq (Nat.land e 3) 0 <;> simp only [hk, Bool.cond_true, Bool.cond_false] at h
  · cases hk3 : Nat.beq (Nat.land e 3) 3 <;> simp only [hk3, Bool.cond_true, Bool.cond_false] at h
    · exact entW3_sound hn h
    · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
      obtain ⟨⟨h2, hd⟩, hc⟩ := h
      exact ES_of_dvd (entW3_sound (by omega) hc) (Nat.dvd_of_mod_eq_zero hd) hn
  · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
    obtain ⟨⟨h2, hd⟩, hc⟩ := h
    exact ES_of_dvd (covB_sound h2 hc) (Nat.dvd_of_mod_eq_zero hd) hn

/-! ## The walk -/

/-- The parameters of the walk: the five small masks and the trial-division products. -/
structure WP where
  (S29 S31 S37 S41 S43 : Nat)
  (Ps : List Nat)

section Walk
variable (W : WP)

/-- `n` is solved without data. -/
def freeB (n : Nat) : Bool :=
  Nat.blt n 2 || covHiS W.S29 W.S31 W.S37 W.S41 W.S43 n || tdivL n W.Ps

theorem freeB_sound (hW : smallOK W.S29 W.S31 W.S37 W.S41 W.S43) {n : Nat} (h2 : 2 ≤ n)
    (h : freeB W n = true) : ES n := by
  simp only [freeB, Bool.or_eq_true, Nat.blt_eq] at h
  rcases h with (h | h) | h
  · omega
  · exact covHiS_sound hW h2 h
  · exact tdivL_sound (by omega) h

/-- One slice: the classes `b + r`, `r ∈ rs`, consuming data entries. -/
def goL (b : Nat) : List Nat → List Nat → Option (List Nat)
  | [], ds => some ds
  | r :: rs, ds =>
    bif freeB W (b + r) then goL b rs ds
    else match ds with
      | [] => none
      | e :: ds' => bif entF3 (b + r) e then goL b rs ds' else none

theorem goL_sound (hW : smallOK W.S29 W.S31 W.S37 W.S41 W.S43) (b : Nat) :
    ∀ (rs ds ds' : List Nat), goL W b rs ds = some ds' →
    ∀ r ∈ rs, 2 ≤ b + r → ES (b + r)
  | [], _, _, _, r, hr, _ => by simp at hr
  | x :: rs, ds, ds', h, r, hr, h2 => by
    simp only [goL] at h
    cases hf : freeB W (b + x)
    · simp only [hf, Bool.cond_false] at h
      split at h
      · simp at h
      · rename_i e ds2
        cases he : entF3 (b + x) e
        · simp [he] at h
        · simp only [he, Bool.cond_true] at h
          rcases List.mem_cons.mp hr with rfl | hr
          · exact entF3_sound (by omega) he
          · exact goL_sound hW b rs ds2 ds' h r hr h2
    · simp only [hf, Bool.cond_true] at h
      rcases List.mem_cons.mp hr with rfl | hr
      · exact freeB_sound W hW h2 hf
      · exact goL_sound hW b rs ds ds' h r hr h2

/-- Every open class in every unit below `K` is solved: unit `u` is the slice `u % 23` shifted by `u·M1`, so the
units `23k, …, 23k + 22` are period `k` of `M2`. -/
def RangeOKU (rss : List (List Nat)) (K : Nat) : Prop :=
  ∀ u, u < K → ∀ r ∈ rss.getD (u % 23) [], 2 ≤ u * M1 + r → ES (u * M1 + r)

theorem RangeOKU.zero (rss : List (List Nat)) : RangeOKU rss 0 := fun _ h => absurd h (Nat.not_lt_zero _)

/-- `c` units from unit `u`. -/
def goU (rss : List (List Nat)) : Nat → Nat → List Nat → Bool
  | 0, _, ds => ds.isEmpty
  | c + 1, u, ds =>
    match goL W (u * M1) (rss.getD (u % 23) []) ds with
    | none => false
    | some ds' => goU rss c (u + 1) ds'

theorem goU_sound (hW : smallOK W.S29 W.S31 W.S37 W.S41 W.S43) (rss : List (List Nat)) :
    ∀ (c u : Nat) (ds : List Nat),
    goU W rss c u ds = true → RangeOKU rss u → RangeOKU rss (u + c)
  | 0, u, _, _, hu => hu
  | c + 1, u, ds, h, hu => by
    simp only [goU] at h
    split at h
    · simp at h
    · rename_i ds' h1
      have hu1 : RangeOKU rss (u + 1) := fun u' hu' r hr h2 => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu' with hu' | rfl
        · exact hu u' hu' r hr h2
        · exact goL_sound W hW _ _ ds ds' h1 r hr h2
      have := goU_sound hW rss c (u + 1) ds' h hu1
      rwa [Nat.add_assoc, Nat.add_comm 1 c] at this

end Walk

/-! ## Completeness -/

/-- Every slice passes `mergeT` against `R1T`. -/
noncomputable def complAll : Nat → List (List Nat) → Bool
  | _, [] => true
  | j, rs :: rss => (mergeT (closedB j) R1T rs).isSome && complAll (j + 1) rss

theorem complAll_sound : ∀ {j : Nat} {rss : List (List Nat)}, complAll j rss = true →
    ∀ i r, i < rss.length → r ∈ R1T.toList → closedB (j + i) r = true ∨ r ∈ rss.getD i []
  | _, [], _, i, r, hi, _ => by simp at hi
  | j, rs :: rss, h, i, r, hi, hr => by
    simp only [complAll, Bool.and_eq_true] at h
    cases i with
    | zero =>
      obtain ⟨rs', hrs⟩ := Option.isSome_iff_exists.mp h.1
      rcases (mergeT_sound hrs).1 r hr with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (by simpa using h1)
    | succ i =>
      have hi' : i < rss.length := by simp at hi; omega
      have := complAll_sound h.2 i r hi' hr
      rw [show j + 1 + i = j + (i + 1) by omega] at this
      rcases this with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (by simpa using h1)

/-- **The range theorem** for this design: given `complAll 0 rss` (23 slices) and every open class solved in
every unit below `K`, ES n holds for every `2 ≤ n < K·M1`. -/
theorem ES_lt_of_rangeU {rss : List (List Nat)} (hc : complAll 0 rss = true) (hl : rss.length = 23) {K : Nat}
    (hK : RangeOKU rss K) (n : Nat) (h2 : 2 ≤ n) (hn : n < K * M1) : ES n := by
  cases hlo : covLo n
  · have hm := R1_complete n hlo
    have hu : n / M1 % 23 = n % M2 / M1 := by
      rw [show M2 = M1 * 23 by simp [M2, M1], Nat.mod_mul_right_div_self]
    have hj : n / M1 % 23 < rss.length := by rw [hl]; exact Nat.mod_lt _ (by decide)
    have := complAll_sound hc (n / M1 % 23) (n % M1) hj hm
    simp only [Nat.zero_add, closedB, Bool.or_eq_true] at this
    have hsplit : n / M1 % 23 * M1 + n % M1 = n % M2 := by
      rw [hu]
      have : n % M1 = n % M2 % M1 := by
        simp only [M2, M1]; rw [Nat.mod_mod_of_dvd n (by decide : 38798760 ∣ 892371480)]
      rw [this, Nat.mul_comm, Nat.div_add_mod]
    have hnk : n / M1 * M1 + n % M1 = n := by rw [Nat.mul_comm, Nat.div_add_mod]
    rcases this with (h1 | h1) | h1
    · rw [hsplit] at h1
      apply covHi_sound (by omega)
      simp only [covHi, Bool.or_eq_true]
      left; left; left; left; left
      rw [M2, Nat.mod_mod_of_dvd n (by decide : 19320 ∣ 892371480)] at h1
      exact h1
    · rw [hsplit] at h1
      exact salezB_sound h1 (by simp only [M2]) h2
    · have hk : n / M1 < K := Nat.div_lt_iff_lt_mul (by decide) |>.mpr hn
      have := hK (n / M1) hk (n % M1) h1 (by omega)
      rwa [hnk] at this
  · exact covLo_sound h2 hlo
