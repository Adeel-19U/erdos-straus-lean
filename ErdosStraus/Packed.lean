module

public import ErdosStraus.BigCheck

@[expose] public section

/-!
# Packed covers

The same cover check as `BigCheck.lean`, in a much smaller form for large moduli:

* each entry `(kind, a, b, x)` is packed into one number `kind + 16·(a + Q·(b + Q·x))`, and the
  entries of a block of rows into one large number, which the kernel unpacks with `/` and `%`;
* a class covered by one of Elsholtz and Tao's families stores only the family's three
  parameters (kinds 5–10). `famOfTag` builds the polynomial identity from them and `famOK`
  checks it, so the construction itself need not be trusted.
-/

namespace Poly

/-- Exact division of every coefficient by `c`, if possible. -/
def divC (p : Poly) (c : Nat) : Option Poly :=
  if 0 < c ∧ p.all (· % c == 0) then some (p.map (· / c)) else none

/-- Subtract `a` from the constant term, if it stays positive. -/
def subC : Poly → Nat → Option Poly
  | c :: p, a => if a < c then some ((c - a) :: p) else none
  | [], _ => none

end Poly

open Poly in
/-- The polynomial family of an Elsholtz–Tao tag, for n = M·k + r (kinds as in
`scripts/big_pipeline.py`): 5 = I1 (a, d, f), 6 = I2 (a, c, f), 7 = I3 (c, d, f),
8 = I4 (a, b, e), 9 = II2 (a, d, f), 10 = II3 (a, d, e). -/
def famOfTag (M r : Nat) (w : Wit) : Option (Poly × Poly × Poly) :=
  let n : Poly := [r, M]
  let typeI (A B C D : Poly) := some (mul (mul (mul A B) D) n, mul (mul A C) D, mul (mul B C) D)
  let typeII (A B C D : Poly) := some (mul (mul A B) D, mul (mul (mul A C) D) n, mul (mul (mul B C) D) n)
  let (k, p, q, s) := w
  if k = 5 then        -- I1: c = (n + f)/(4ad), b = (na + c)/f
    do let C ← divC (add n [s]) (4 * p * q); let B ← divC (add (smul p n) C) s; typeI [p] B C [q]
  else if k = 6 then   -- I2: d = (n + f)/(4ac), b = (na + c)/f
    do let D ← divC (add n [s]) (4 * p * q); let B ← divC (add (smul p n) [q]) s; typeI [p] B [q] D
  else if k = 7 then   -- I3: a = (n + f)/(4cd), b = ((n² + 4c²d)/f + n)/(4cd)
    do let A ← divC (add n [s]) (4 * p * q)
       let V ← divC (add (mul n n) [4 * p * p * q]) s
       let B ← divC (add V n) (4 * p * q)
       typeI A B [p] [q]
  else if k = 8 then   -- I4: c = (a + b)/e, d = (ne + 1)/(4ab)
    do let C ← divC [p + q] s; let D ← divC (add (smul s n) [1]) (4 * p * q); typeI [p] [q] C D
  else if k = 9 then   -- II2: c = (f + 1)/(4ad), b = (nc + a)/f
    do let C ← divC [s + 1] (4 * p * q); let B ← divC (add (mul n C) [p]) s; typeII [p] B C [q]
  else if k = 10 then  -- II3: m = (n + 4a²d + e)/(4ade), c = m, b = e m − a
    do let m ← divC (add n [4 * p * p * q + s]) (4 * p * q * s); let B ← subC (smul s m) p
       typeII [p] B m [q]
  else none

/-- `entryOK` with family tags (kinds 5–10) in place of a list of family residues. -/
def entryOK2 (M : Nat) (exc divs : List Nat) (r : Nat) (w : Wit) : Bool :=
  if w.1 = 0 then exc.contains r || (w.2.1 * w.2.1 % M == r && Nat.gcd w.2.1 M == 1)
  else if w.1 = 3 then divs.any (fun p => r % p == 0)
  else if 5 ≤ w.1 then
    match famOfTag M r w with
    | some (x, y, z) => famOK M r x y z
    | none => false
  else okW r M w

/-- Unpack one entry. -/
def unpack (Q e : Nat) : Wit := (e % 16, e / 16 % Q, e / 16 / Q % Q, e / 16 / Q / Q)

/-- The six entries of row t, packed in base `B` starting at the low digits of `c`. -/
def rowOK2 (M : Nat) (exc divs : List Nat) (Q B t : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | e :: es, c => entryOK2 M exc divs (840 * t + e) (unpack Q (c % B)) && rowOK2 M exc divs Q B t es (c / B)

/-- `count` rows from row t, each taking six base-`B` digits of `c`. -/
def chunkOK2 (M : Nat) (exc divs : List Nat) (Q B : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | t, n + 1, c => rowOK2 M exc divs Q B t EXC c && chunkOK2 M exc divs Q B (t + 1) n (c / B ^ 6)

theorem rowOK2_sound {M : Nat} {exc divs : List Nat} {Q B t : Nat} :
    ∀ {es : List Nat} {c : Nat}, rowOK2 M exc divs Q B t es c = true →
      ∀ e ∈ es, ∃ w, entryOK2 M exc divs (840 * t + e) w = true
  | [], _, _, e, he => by simp at he
  | e' :: es, c, h, e, he => by
    simp only [rowOK2, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨_, h.1⟩
    · exact rowOK2_sound h.2 e he

theorem chunkOK2_sound {M : Nat} {exc divs : List Nat} {Q B : Nat} :
    ∀ {n t c : Nat}, chunkOK2 M exc divs Q B t n c = true →
      ∀ i, i < n → ∀ e ∈ EXC, ∃ w, entryOK2 M exc divs (840 * (t + i) + e) w = true
  | 0, _, _, _, i, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | n + 1, t, c, h, i, hi, e, he => by
    simp only [chunkOK2, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using rowOK2_sound h.1 e he
    | succ i =>
      have := chunkOK2_sound h.2 i (by omega) e he
      rwa [show t + 1 + i = t + (i + 1) by omega] at this

/-- A valid packed entry for the class of n mod M proves `ES n`, unless the class is excepted. -/
theorem entryOK2_sound {M n : Nat} {exc divs : List Nat} {w : Wit} (hn : 0 < n)
    (hdivs : ∀ p ∈ divs, 2 ≤ p ∧ p % 840 ∉ EXC ∧ p ∣ M)
    (hexc : n % M ∉ exc) (hsq : ∀ a, Nat.gcd a M = 1 → a * a % M ≠ n % M)
    (h : entryOK2 M exc divs (n % M) w = true) : ES n := by
  obtain ⟨k, a, b, x⟩ := w
  unfold entryOK2 at h
  split at h
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    rcases h with h | ⟨h, hg⟩
    · exact absurd h hexc
    · exact absurd h (hsq a hg)
  split at h
  · obtain ⟨p, hp, hr⟩ := List.any_eq_true.mp h
    obtain ⟨h2, hpe, hpM⟩ := hdivs p hp
    have : n % p = 0 := by
      have := Nat.mod_mod_of_dvd n hpM
      simp only [beq_iff_eq] at hr; omega
    exact ES_of_easy_divisor h2 hpe (Nat.dvd_of_mod_eq_zero this) hn
  split at h
  · split at h
    · rename_i x y z _
      have := famOK_sound h (n / M)
      rwa [Nat.div_add_mod] at this
    · contradiction
  · exact entryOK2_sound_okW hn h
where
  entryOK2_sound_okW {n M : Nat} {w : Wit} (hn : 0 < n) (h : okW (n % M) M w = true) : ES n :=
    okW_sound hn h
