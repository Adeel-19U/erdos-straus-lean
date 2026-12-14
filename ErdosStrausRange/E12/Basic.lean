module

public import ErdosStrausRange.E11.Basic

@[expose] public section

/-!
# Bit-parallel periods (Brief 151)

The walk of `E11` (Brief 142) visits every `n = m·M2 + s` of every open class `s` mod `M2`. Here the sieve by
`q ∈ {29, 31, 37, 41, 43}` is done for all periods `m < K` of one class at once:

* whether `q` covers `n = m·M2 + s` depends only on `n % 840 = s % 840` and on `n % q`, and
  `n·a ≡ m + s·a (mod q)` for `a = M2⁻¹ mod q` (`A29`, …, `A43`). So one `q`-bit pattern `D` per class
  `c ∈ EXC` (bit `k` set iff the class with `n % 840 = c`, `n·a % q = k` is covered; packed 64 bits per class at
  `64·(c / 64)`, checked against `B29`, …, `B43` by `dOK`) gives the whole sieve along the periods;
* `E` is `D` repeated with period `q` over `W ≥ K + 64` bits (packed `W` bits per class, checked bit by bit
  against `D` by `eOK`); then `E >>> (W·(c / 64) + s·a % q)` has bit `m` set iff `q` covers `m·M2 + s`
  (`cqE`, `cq_sound`). Five shifts and four ORs give the covered periods of a class (`covE`);
* the uncovered periods `x = (2^K - 1) ∧ ¬covE` are walked from the top bit down with the kernel's `Nat.log2`
  (`goB`; only the uncovered `n` reach trial division and the data), so the kernel's work is
  `#classes + #uncovered n` instead of `#n`.

No lemma about `Nat.log2` is needed: `goB` clears the bit it handles (`xor`) and stops when `x = 0`.
-/

/-! ## Bits -/

theorem bitB_eq (B i : Nat) : bitB B i = Nat.testBit B i := by
  unfold bitB Nat.testBit
  have h1 : Nat.land (Nat.shiftRight B i) 1 = (B >>> i) % 2 := by rw [Nat.land_eq, Nat.shiftRight_eq']; exact Nat.and_one_is_mod _
  have h2 : (1 &&& (B >>> i)) = (B >>> i) % 2 := by rw [Nat.and_comm]; exact Nat.and_one_is_mod _
  rw [h1, h2]
  rcases Nat.mod_two_eq_zero_or_one (B >>> i) with h | h <;> rw [h] <;> rfl

/-- `M2⁻¹ mod q`. -/
def A29 : Nat := 3
def A31 : Nat := 22
def A37 : Nat := 28
def A41 : Nat := 21
def A43 : Nat := 26

theorem A29_ok : M2 * A29 % 29 = 1 := by decide
theorem A31_ok : M2 * A31 % 31 = 1 := by decide
theorem A37_ok : M2 * A37 % 37 = 1 := by decide
theorem A41_ok : M2 * A41 % 41 = 1 := by decide
theorem A43_ok : M2 * A43 % 43 = 1 := by decide

/-- `f` holds on the six classes `EXC`. -/
def allC (f : Nat → Bool) : Bool := f 1 && f 121 && f 169 && f 289 && f 361 && f 529

theorem allC_sound {f : Nat → Bool} (h : allC f = true) {c : Nat} (hc : isExc c = true) : f c = true := by
  simp only [allC, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  simp only [isExc, Bool.or_eq_true, Nat.beq_eq] at hc
  rcases hc with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl <;> assumption

/-- The pattern `D` (64 bits per class) agrees with the mask `B` of `q`: if bit `(x % q)·a % q` of the field of
the class `x % 840` is set, then `B` covers `x` (`x < 840·q`). -/
def dOK (q a D B : Nat) : Bool :=
  allLT (fun x => !isExc (x % 840) || !bitB D (64 * (x % 840 / 64) + x % q * a % q) || bitB B x) (840 * q)

/-- The extended pattern `E` (`W` bits per class) is `D` repeated with period `q`. -/
def eOK (q W E D : Nat) : Bool :=
  allLT (fun i => allC (fun c => !bitB E (W * (c / 64) + i) || bitB D (64 * (c / 64) + i % q))) W

/-- The periods `m` of the class `s` that `q` covers (bit `m`). -/
def cqE (E W q a s : Nat) : Nat := Nat.shiftRight E (W * (s % 840 / 64) + s * a % q)

theorem mod_mul_key {q a m M s : Nat} (ha : M * a % q = 1) :
    (m * M + s) % q * a % q = (s * a % q + m) % q := by
  rw [Nat.mod_mul_mod, Nat.add_mul, Nat.mul_assoc, Nat.add_mod, Nat.mul_mod m, ha, Nat.add_comm]
  rw [Nat.add_mod (s * a % q) m, Nat.mod_mod]
  rcases Nat.lt_or_ge 1 q with hq | hq
  · rw [Nat.mul_one, Nat.mod_mod]
  · -- q ≤ 1: everything is 0 mod q
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with rfl | rfl
    · simp at ha; omega
    · simp

theorem cq_sound {q a B D E W K s m : Nat} (hq : 0 < q) (ha : M2 * a % q = 1) (hW : K + q ≤ W)
    (hD : dOK q a D B = true) (hE : eOK q W E D = true) (hc : isExc (s % 840) = true) (hm : m < K)
    (h : bitB (cqE E W q a s) m = true) : bitB B ((m * M2 + s) % (840 * q)) = true := by
  rw [bitB_eq, cqE, Nat.shiftRight_eq', Nat.testBit_shiftRight, ← bitB_eq] at h
  have hoff : s * a % q < q := Nat.mod_lt _ hq
  have h1 := allLT_sound hE (s * a % q + m) (by omega)
  have h2 := allC_sound h1 hc
  rw [Nat.add_assoc] at h; rw [h] at h2
  simp only [Bool.not_true, Bool.false_or] at h2
  have hx840 : (m * M2 + s) % (840 * q) % 840 = s % 840 := by
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 840 q)]
    simp only [M2]; omega
  have hxq : (m * M2 + s) % (840 * q) % q = (m * M2 + s) % q :=
    Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left q 840)
  have h3 := allLT_sound hD ((m * M2 + s) % (840 * q)) (Nat.mod_lt _ (by omega))
  rw [hx840, hxq, mod_mul_key ha, hc, h2] at h3
  simpa using h3

/-! ## The walk -/

/-- The parameters: `K` periods, field width `W`, the patterns `D` and `E` for 29, …, 43, the trial-division
products. -/
structure WE where
  (K W : Nat)
  (D29 D31 D37 D41 D43 E29 E31 E37 E41 E43 : Nat)
  (Ps : List Nat)

/-- The checks on the patterns. -/
def WEok (V : WE) : Prop :=
  V.K + 43 ≤ V.W ∧
    (dOK 29 A29 V.D29 B29 && eOK 29 V.W V.E29 V.D29 && dOK 31 A31 V.D31 B31 && eOK 31 V.W V.E31 V.D31 &&
      dOK 37 A37 V.D37 B37 && eOK 37 V.W V.E37 V.D37 && dOK 41 A41 V.D41 B41 && eOK 41 V.W V.E41 V.D41 &&
      dOK 43 A43 V.D43 B43 && eOK 43 V.W V.E43 V.D43) = true

/-- The periods of the class `s` covered by 29, …, 43. -/
def covE (V : WE) (s : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.lor (Nat.lor (cqE V.E29 V.W 29 A29 s) (cqE V.E31 V.W 31 A31 s))
    (cqE V.E37 V.W 37 A37 s)) (cqE V.E41 V.W 41 A41 s)) (cqE V.E43 V.W 43 A43 s)

theorem covE_sound {V : WE} (hV : WEok V) {s m : Nat} (hc : isExc (s % 840) = true) (hm : m < V.K)
    (h : bitB (covE V s) m = true) : ES (m * M2 + s) := by
  obtain ⟨hW, hok⟩ := hV
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨d29, e29⟩, d31⟩, e31⟩, d37⟩, e37⟩, d41⟩, e41⟩, d43⟩, e43⟩ := hok
  have hpos : 0 < m * M2 + s := by
    have : s % 840 ≠ 0 := by
      intro h0; rw [h0] at hc; simp [isExc] at hc
    have : s ≠ 0 := by intro h0; subst h0; simp at this
    omega
  apply covHi_sound hpos
  simp only [covE, bitB_eq, Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true] at h
  simp only [covHi, Bool.or_eq_true]
  rcases h with (((h | h) | h) | h) | h <;> rw [← bitB_eq] at h
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (cq_sound (by decide) A29_ok (by omega) d29 e29 hc hm h)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (cq_sound (by decide) A31_ok (by omega) d31 e31 hc hm h))))
  · exact Or.inl (Or.inl (Or.inr (cq_sound (by decide) A37_ok (by omega) d37 e37 hc hm h)))
  · exact Or.inl (Or.inr (cq_sound (by decide) A41_ok (by omega) d41 e41 hc hm h))
  · exact Or.inr (cq_sound (by decide) A43_ok (by omega) d43 e43 hc hm h)

section Walk
variable (V : WE)

/-- Walk the set bits `m` of `x` from the top (`Nat.log2`), certifying `n = m·P + b` by trial division or by the
next data entry (`P` is the period, `M2` in use; kept a variable here so that no proof sees its literal). -/
def goB (P b : Nat) : Nat → Nat → List Nat → Option (List Nat)
  | 0, x, ds => bif Nat.beq x 0 then some ds else none
  | f + 1, x, ds =>
    bif Nat.beq x 0 then some ds else
    bif Nat.blt (Nat.log2 x * P + b) 2 || tdivL (Nat.log2 x * P + b) V.Ps then
      goB P b f (Nat.xor x (Nat.shiftLeft 1 (Nat.log2 x))) ds
    else match ds with
      | [] => none
      | e :: ds' => bif entF3 (Nat.log2 x * P + b) e then
          goB P b f (Nat.xor x (Nat.shiftLeft 1 (Nat.log2 x))) ds' else none

theorem xor_clear {x m k : Nat} (h : bitB x m = true) (hk : m ≠ k) :
    bitB (Nat.xor x (Nat.shiftLeft 1 k)) m = true := by
  rw [bitB_eq] at h ⊢
  rw [Nat.xor_eq, Nat.shiftLeft_eq', Nat.one_shiftLeft, Nat.testBit_xor, Nat.testBit_two_pow, h]
  simp [Ne.symm hk]

theorem goB_step {P b f x : Nat} {ds ds' : List Nat} (h : goB V P b (f + 1) x ds = some ds')
    (hx : Nat.beq x 0 = false) :
    ∃ ds2, goB V P b f (Nat.xor x (Nat.shiftLeft 1 (Nat.log2 x))) ds2 = some ds' ∧
      (2 ≤ Nat.log2 x * P + b → ES (Nat.log2 x * P + b)) := by
  simp only [goB, hx, Bool.cond_false] at h
  generalize Nat.log2 x * P + b = n at h ⊢
  generalize goB V P b f (Nat.xor x (Nat.shiftLeft 1 (Nat.log2 x))) = g at h ⊢
  cases hf : (Nat.blt n 2 || tdivL n V.Ps)
  · rw [hf, Bool.cond_false] at h
    cases ds with
    | nil => simp at h
    | cons e ds2 =>
      simp only at h
      cases he : entF3 n e
      · rw [he, Bool.cond_false] at h; simp at h
      · rw [he, Bool.cond_true] at h
        exact ⟨ds2, h, fun h2 => entF3_sound (by omega) he⟩
  · rw [hf, Bool.cond_true] at h
    refine ⟨ds, h, fun h2 => ?_⟩
    simp only [Bool.or_eq_true, Nat.blt_eq] at hf
    rcases hf with hf | hf
    · omega
    · exact tdivL_sound (by omega) hf

theorem goB_sound (P b : Nat) (f : Nat) : ∀ (x : Nat) (ds ds' : List Nat), goB V P b f x ds = some ds' →
    ∀ m, bitB x m = true → 2 ≤ m * P + b → ES (m * P + b) := by
  induction f with
  | zero =>
    intro x ds ds' h m hm _
    simp only [goB] at h
    cases hx : Nat.beq x 0 <;> simp only [hx, Bool.cond_true, Bool.cond_false, reduceCtorEq] at h
    rw [Nat.beq_eq] at hx; subst hx
    rw [bitB_eq, Nat.zero_testBit] at hm; contradiction
  | succ f ih =>
    intro x ds ds' h m hm h2
    cases hx : Nat.beq x 0
    · obtain ⟨ds2, h1, h3⟩ := goB_step V h hx
      by_cases hmk : m = Nat.log2 x
      · subst hmk; exact h3 h2
      · exact ih _ ds2 ds' h1 m (xor_clear hm hmk) h2
    · rw [Nat.beq_eq] at hx; subst hx
      rw [bitB_eq, Nat.zero_testBit] at hm; contradiction

/-- The uncovered periods `m < K` of the class `s`. -/
def uncov (s : Nat) : Nat := Nat.xor (2 ^ V.K - 1) (Nat.land (covE V s) (2 ^ V.K - 1))

theorem uncov_bit {s m : Nat} (hm : m < V.K) (h : bitB (covE V s) m = false) : bitB (uncov V s) m = true := by
  rw [bitB_eq] at h ⊢
  rw [uncov, Nat.xor_eq, Nat.land_eq, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, h]
  simp [hm]

/-- One slice `j` of residues: for each class `s = j·M1 + r`, all its periods `m < K`. -/
def goR (j : Nat) : List Nat → List Nat → Option (List Nat)
  | [], ds => some ds
  | r :: rs, ds =>
    match goB V M2 (j * M1 + r) (V.K + 1) (uncov V (j * M1 + r)) ds with
    | none => none
    | some ds' => goR j rs ds'

/-- Every period `m < K` of every class `j·M1 + r`, `r ∈ rs`, is solved. -/
def SliceOK (K j : Nat) (rs : List Nat) : Prop :=
  ∀ r ∈ rs, ∀ m, m < K → 2 ≤ m * M2 + (j * M1 + r) → ES (m * M2 + (j * M1 + r))

theorem goR_sound (hV : WEok V) (j : Nat) : ∀ (rs ds ds' : List Nat), goR V j rs ds = some ds' →
    SliceOK V.K j rs
  | [], _, _, _, r, hr, _, _, _ => by simp at hr
  | x :: rs, ds, ds', h, r, hr, m, hm, h2 => by
    simp only [goR] at h
    split at h
    · simp at h
    · rename_i ds2 h1
      rcases List.mem_cons.mp hr with rfl | hr
      · cases hc : isExc ((j * M1 + r) % 840)
        · apply mordell _ h2
          apply isExc_false
          have : (m * M2 + (j * M1 + r)) % 840 = (j * M1 + r) % 840 := by simp only [M2]; omega
          rw [this]; exact hc
        · cases hb : bitB (covE V (j * M1 + r)) m
          · exact goB_sound V M2 _ _ _ _ _ h1 m (uncov_bit V hm hb) h2
          · exact covE_sound hV hc hm hb
      · exact goR_sound hV j rs ds2 ds' h r hr m hm h2

/-- The chunk check: the walk succeeds and uses up the data. -/
def chunkB (j : Nat) (rs ds : List Nat) : Bool :=
  match goR V j rs ds with
  | some [] => true
  | _ => false

theorem chunkB_sound (hV : WEok V) {j : Nat} {rs ds : List Nat} (h : chunkB V j rs ds = true) :
    SliceOK V.K j rs := by
  simp only [chunkB] at h
  split at h
  · rename_i h1; exact goR_sound V hV j rs ds [] h1
  · simp at h

end Walk

theorem decA_append : ∀ (a b : List Nat), decA (a ++ b) = decA a ++ decA b
  | [], _ => rfl
  | w :: a, b => by simp only [List.cons_append, decA, decA_append a b, List.append_assoc]

theorem SliceOK_app {K j : Nat} {a b : List Nat} (ha : SliceOK K j (decA a)) (hb : SliceOK K j (decA b)) :
    SliceOK K j (decA (a ++ b)) := by
  intro r hr
  rw [decA_append, List.mem_append] at hr
  rcases hr with hr | hr
  · exact ha r hr
  · exact hb r hr
