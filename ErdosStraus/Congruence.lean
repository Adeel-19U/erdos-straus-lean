module

public import ErdosStraus.Basic

@[expose] public section

/-!
# The two parametric solution types and their congruence tests

* `ES_typeI`, `ES_typeII`: for any positive a, b, c, d, every n with n(a+b) + c = 4abcd,
  or nc + a + b = 4abcd, satisfies `ES n`. For a prime n every solution has one of these
  two shapes (n divides one or two of the denominators).
* `ES_typeI_cong`, `ES_typeII_cong`: the same families as congruence conditions on n.
* `witOK_sound`: a witness (kind, a, b, c) checked against n mod M, for any modulus M
  that the test's modulus divides, gives `ES n`. This is how whole residue classes are proved.
-/

/-- Type I: if n(a+b) + c = 4abcd then 4/n = 1/(abdn) + 1/(acd) + 1/(bcd). -/
theorem ES_typeI {n a b c d : Nat} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (h : n * (a + b) + c = 4 * a * b * c * d) : ES n := by
  refine ⟨a * b * d * n, a * c * d, b * c * d, ?_, ?_, ?_, ?_⟩
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hb) hd) hn
  · exact Nat.mul_pos (Nat.mul_pos ha hc) hd
  · exact Nat.mul_pos (Nat.mul_pos hb hc) hd
  · have : n * ((a * c * d) * (b * c * d) + (a * b * d * n) * (b * c * d) + (a * b * d * n) * (a * c * d))
        = (a * b * c * d * d * n) * (n * (a + b) + c) := by grind
    rw [this, h]; grind

/-- Type II: if nc + a + b = 4abcd then 4/n = 1/(abd) + 1/(acdn) + 1/(bcdn). -/
theorem ES_typeII {n a b c d : Nat} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (h : n * c + a + b = 4 * a * b * c * d) : ES n := by
  refine ⟨a * b * d, a * c * d * n, b * c * d * n, ?_, ?_, ?_, ?_⟩
  · exact Nat.mul_pos (Nat.mul_pos ha hb) hd
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hc) hd) hn
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hb hc) hd) hn
  · have : n * ((a * c * d * n) * (b * c * d * n) + (a * b * d) * (b * c * d * n) + (a * b * d) * (a * c * d * n))
        = (a * b * c * d * d * n * n) * (n * c + a + b) := by grind
    rw [this, h]; grind

/-- **Type I congruence test.** If n(a+b) ≡ -c (mod 4abc), then `ES n`. -/
theorem ES_typeI_cong {n a b c : Nat} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : (n * (a + b) + c) % (4 * a * b * c) = 0) : ES n := by
  obtain ⟨d, hd⟩ := Nat.dvd_of_mod_eq_zero hm
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hd; omega
    · exact h
  exact ES_typeI hn ha hb hc hd0 hd

/-- **Type II congruence test.** If e divides a + b and n ≡ -e (mod 4ab), then `ES n`.
One choice of (a, b, e) covers a whole residue class mod 4ab. -/
theorem ES_typeII_cong {n a b e : Nat} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (_he : 0 < e)
    (hdiv : e ∣ a + b) (hm : (n + e) % (4 * a * b) = 0) : ES n := by
  obtain ⟨c, hc⟩ := hdiv
  obtain ⟨d, hd⟩ := Nat.dvd_of_mod_eq_zero hm
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; omega
    · exact h
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hd; omega
    · exact h
  apply ES_typeII hn ha hb hc0 hd0
  have : 4 * a * b * c * d = c * (4 * a * b * d) := by grind
  rw [this, ← hd, Nat.mul_add, Nat.add_assoc, hc]; grind

/-- A witness: (2, a, b, e) for Type II, (1, a, b, c) for Type I. -/
abbrev Wit := Nat × Nat × Nat × Nat

/-- The modulus a witness's congruence lives in. -/
def Wit.modulus (w : Wit) : Nat :=
  if w.1 = 2 then 4 * w.2.1 * w.2.2.1 else 4 * w.2.1 * w.2.2.1 * w.2.2.2

/-- Check witness w against a residue r mod M; the test's modulus must divide M. -/
def witOK (r M : Nat) (w : Wit) : Bool :=
  let (k, a, b, c) := w
  0 < a && 0 < b && 0 < c && M % w.modulus == 0 &&
    (if k = 2 then (a + b) % c == 0 && (r + c) % (4 * a * b) == 0
     else k == 1 && (r * (a + b) + c) % (4 * a * b * c) == 0)

/-- A witness that passes `witOK` for the class of n mod M gives a solution for n. -/
theorem witOK_sound {n M : Nat} {w : Wit} (hn : 0 < n) (h : witOK (n % M) M w = true) : ES n := by
  obtain ⟨k, a, b, c⟩ := w
  simp only [witOK, Wit.modulus, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hc⟩, hM⟩, h⟩ := h
  split at h <;> split at hM
  · obtain ⟨hdiv, hm⟩ := by simpa using h
    have hdvd : 4 * a * b ∣ M := Nat.dvd_of_mod_eq_zero hM
    refine ES_typeII_cong hn ha hb hc (Nat.dvd_of_mod_eq_zero hdiv) ?_
    rw [Nat.add_mod, ← Nat.mod_mod_of_dvd n hdvd, ← Nat.add_mod]; exact hm
  · contradiction
  · contradiction
  · obtain ⟨-, hm⟩ := by simpa using h
    have hdvd : 4 * a * b * c ∣ M := Nat.dvd_of_mod_eq_zero hM
    refine ES_typeI_cong hn ha hb hc ?_
    rw [Nat.add_mod, Nat.mul_mod, ← Nat.mod_mod_of_dvd n hdvd, ← Nat.mul_mod, ← Nat.add_mod]
    exact hm

theorem Nat.beq_false_of_ne' {a b : Nat} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.mpr (fun h' => h (Nat.eq_of_beq_eq_true h'))

/-- `witOK` with the kernel's primitive operations (`cond`, `Nat.beq`, `Nat.mod`, …) in place of
`if`, `==` and `%`: the same function (`witF_eq`), but faster for `decide +kernel`. -/
def witF (r M : Nat) (w : Wit) : Bool :=
  let ab4 := Nat.mul (Nat.mul 4 w.2.1) w.2.2.1
  Nat.blt 0 w.2.1 && Nat.blt 0 w.2.2.1 && Nat.blt 0 w.2.2.2 &&
    Nat.beq (Nat.mod M (bif Nat.beq w.1 2 then ab4 else Nat.mul ab4 w.2.2.2)) 0 &&
    (bif Nat.beq w.1 2 then
      Nat.beq (Nat.mod (Nat.add w.2.1 w.2.2.1) w.2.2.2) 0 && Nat.beq (Nat.mod (Nat.add r w.2.2.2) ab4) 0
     else Nat.beq w.1 1 &&
      Nat.beq (Nat.mod (Nat.add (Nat.mul r (Nat.add w.2.1 w.2.2.1)) w.2.2.2) (Nat.mul ab4 w.2.2.2)) 0)

theorem witF_eq (r M : Nat) (w : Wit) : witF r M w = witOK r M w := by
  obtain ⟨k, a, b, c⟩ := w
  simp only [witF, witOK, Wit.modulus]
  by_cases h2 : k = 2
  · subst h2; rfl
  · simp only [Nat.beq_false_of_ne' h2, h2, ↓reduceIte, Bool.cond_false]; rfl
