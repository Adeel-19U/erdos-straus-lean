module

public import ErdosStraus.Subclasses

@[expose] public section

/-!
# Checking a cover of the hard classes modulo a large M

For M a multiple of 840, the hard classes mod M are r = 840·t + e with t < M/840 and e in `EXC`.
A *cover* gives one entry per hard class, in order of t and then e, saying why that class is
fine. Entries reuse the `Wit` type (kind, a, b, x):

* kind 0: r is excluded by the final theorem: it is in the list `exc`, or it is the square of a
  unit mod M (the entry's `a` is prime to M and satisfies a·a ≡ r);
* kind 1 or 2: a Type I / Type II congruence witness, checked by `okW` (its modulus divides M);
* kind 3: r is divisible by a prime p in `divs` with p ∣ M, so every n ≡ r is divisible by p;
* kind 4: r is the residue of one of the polynomial families in `fams`, each checked once by
  `famOK`.

`coverRowsOK` walks the entries in a single pass, so the kernel's work is linear in the number of
classes. `coverRowsOK_sound` and `entryOK_sound` turn a successful check into `ES n` for every n in a
hard class that is not excluded.
-/

/-- Is the entry `w` a valid reason for the class `r`? -/
def entryOK (M : Nat) (exc divs : List Nat) (famRs : List Nat) (r : Nat) (w : Wit) : Bool :=
  if w.1 = 0 then exc.contains r || (w.2.1 * w.2.1 % M == r && Nat.gcd w.2.1 M == 1)
  else if w.1 = 3 then divs.any (fun p => r % p == 0)
  else if w.1 = 4 then famRs.contains r
  else okW r M w

def coverRowOK (M : Nat) (exc divs famRs : List Nat) (t : Nat) : List Nat → List Wit → Bool
  | [], [] => true
  | e :: es, w :: ws => entryOK M exc divs famRs (840 * t + e) w && coverRowOK M exc divs famRs t es ws
  | _, _ => false

def coverRowsOK (M : Nat) (exc divs famRs : List Nat) (t : Nat) : List (List Wit) → Bool
  | [] => true
  | row :: rows => coverRowOK M exc divs famRs t EXC row && coverRowsOK M exc divs famRs (t + 1) rows

theorem coverRowOK_sound {M : Nat} {exc divs famRs : List Nat} {t : Nat} :
    ∀ {es : List Nat} {ws : List Wit}, coverRowOK M exc divs famRs t es ws = true →
      ∀ e ∈ es, ∃ w, entryOK M exc divs famRs (840 * t + e) w = true
  | [], _, _, e, he => by simp at he
  | _ :: _, [], h, _, _ => by simp [coverRowOK] at h
  | e' :: es, w :: ws, h, e, he => by
    simp only [coverRowOK, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨w, h.1⟩
    · exact coverRowOK_sound h.2 e he

theorem coverRowsOK_sound {M : Nat} {exc divs famRs : List Nat} :
    ∀ {t : Nat} {rows : List (List Wit)}, coverRowsOK M exc divs famRs t rows = true →
      ∀ i, i < rows.length → ∀ e ∈ EXC, ∃ w, entryOK M exc divs famRs (840 * (t + i) + e) w = true
  | _, [], _, i, hi, _, _ => by simp at hi
  | t, row :: rows, h, i, hi, e, he => by
    simp only [coverRowsOK, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using coverRowOK_sound h.1 e he
    | succ i =>
      have := coverRowsOK_sound h.2 i (by simpa using hi) e he
      rwa [show t + 1 + i = t + (i + 1) by omega] at this

/-- A valid entry for the class of n mod M proves `ES n`, unless the class is excepted. -/
theorem entryOK_sound {M n : Nat} {exc divs famRs : List Nat} {w : Wit} (hn : 0 < n)
    (hdivs : ∀ p ∈ divs, 2 ≤ p ∧ p % 840 ∉ EXC ∧ p ∣ M)
    (hfam : ∀ m, m % M ∈ famRs → ES m)
    (hexc : n % M ∉ exc) (hsq : ∀ a, Nat.gcd a M = 1 → a * a % M ≠ n % M)
    (h : entryOK M exc divs famRs (n % M) w = true) : ES n := by
  obtain ⟨k, a, b, x⟩ := w
  unfold entryOK at h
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
  · exact hfam n (List.contains_iff_mem.mp h)
  · exact okW_sound hn h
