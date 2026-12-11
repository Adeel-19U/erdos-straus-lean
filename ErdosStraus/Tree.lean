module

public import ErdosStraus.Packed

@[expose] public section

/-!
# Tree-shaped covers (Salez's sieve as a certificate)

Instead of one entry per class modulo the final modulus, the classes are refined one prime at a
time: an open class r mod m is split into the p classes r + m·j mod m·p, and each child either
has a reason (an entry as in `Packed.lean`) or stays open (kind 15). A class settled at a coarse
modulus is checked once, for all of its lifts. At the last level every child needs a reason, which
may be an exclusion (kind 0: a listed class or the square of a unit).

`kidsOK` checks the children of one parent, `levelOK` a list of parents with their groups of
children, and `opens` lists the children left open, in order.
-/

/-- The reason in a packed entry, checked for the class c modulo `m` (`fin`: last level). -/
def reasonOK (m : Nat) (exc divs : List Nat) (Q : Nat) (fin : Bool) (c e : Nat) : Bool :=
  let w := unpack Q e
  (fin || w.1 != 0) && entryOK2 m exc divs c w

/-- The children r + m·j, j ≥ j₀, of the parent r, against the entries `g`. -/
def kidsOK (m p : Nat) (exc divs : List Nat) (Q : Nat) (fin : Bool) (r : Nat) : List Nat → Nat → Bool
  | [], j => j == p
  | e :: g, j => (e % 16 == 15 && !fin || reasonOK (m * p) exc divs Q fin (r + m * j) e) &&
      kidsOK m p exc divs Q fin r g (j + 1)

/-- The children left open (kind 15). -/
def kidsOpen (m : Nat) (r : Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | e :: g, j => (if e % 16 == 15 then [r + m * j] else []) ++ kidsOpen m r g (j + 1)

def levelOK (m p : Nat) (exc divs : List Nat) (Q : Nat) (fin : Bool) : List Nat → List (List Nat) → Bool
  | [], [] => true
  | r :: P, g :: G => kidsOK m p exc divs Q fin r g 0 && levelOK m p exc divs Q fin P G
  | _, _ => false

def opens (m : Nat) : List Nat → List (List Nat) → List Nat
  | r :: P, g :: G => kidsOpen m r g 0 ++ opens m P G
  | _, _ => []

/-! ### Soundness -/

/-- An entry with a nonzero kind is a reason by itself, without the exclusion hypotheses. -/
theorem entryOK2_sound_nz {M n : Nat} {exc divs : List Nat} {w : Wit} (hn : 0 < n)
    (hdivs : ∀ p ∈ divs, 2 ≤ p ∧ p % 840 ∉ EXC ∧ p ∣ M) (hk : w.1 ≠ 0)
    (h : entryOK2 M exc divs (n % M) w = true) : ES n := by
  obtain ⟨k, a, b, x⟩ := w
  unfold entryOK2 at h
  split at h
  · exact absurd ‹_› hk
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
  · exact okW_sound hn h

/-- What a valid child gives: a solution, or (last level) an excluded class. -/
theorem reasonOK_sound {m n : Nat} {exc divs : List Nat} {Q : Nat} {fin : Bool} {e : Nat}
    (hn : 0 < n) (hdivs : ∀ p ∈ divs, 2 ≤ p ∧ p % 840 ∉ EXC ∧ p ∣ m)
    (hfin : fin = true → n % m ∉ exc ∧ ∀ a, Nat.gcd a m = 1 → a * a % m ≠ n % m)
    (h : reasonOK m exc divs Q fin (n % m) e = true) : ES n := by
  unfold reasonOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨hk, h⟩ := h
  cases fin with
  | true => exact entryOK2_sound hn hdivs (hfin rfl).1 (hfin rfl).2 h
  | false =>
    simp at hk
    exact entryOK2_sound_nz hn hdivs hk h

/-- The class of n modulo m·p is a child r + m·j, j < p, of its class r modulo m. -/
theorem child_of {m p n : Nat} (hm : 0 < m) (hp : 0 < p) :
    n % (m * p) = n % m + m * (n % (m * p) / m) ∧ n % (m * p) / m < p := by
  have h1 : n % (m * p) % m = n % m := Nat.mod_mod_of_dvd n (Nat.dvd_mul_right m p)
  have h2 : n % (m * p) < m * p := Nat.mod_lt _ (Nat.mul_pos hm hp)
  constructor
  · have := Nat.mod_add_div (n % (m * p)) m
    omega
  · exact (Nat.div_lt_iff_lt_mul hm).mpr (by rw [Nat.mul_comm p m]; exact h2)

theorem kidsOK_sound {m p : Nat} {exc divs : List Nat} {Q : Nat} {fin : Bool} {r n : Nat}
    (hn : 0 < n) (hdivs : ∀ q ∈ divs, 2 ≤ q ∧ q % 840 ∉ EXC ∧ q ∣ m * p)
    (hfin : fin = true → n % (m * p) ∉ exc ∧ ∀ a, Nat.gcd a (m * p) = 1 → a * a % (m * p) ≠ n % (m * p)) :
    ∀ (g : List Nat) (j₀ : Nat), kidsOK m p exc divs Q fin r g j₀ = true →
      ∀ j, j₀ ≤ j → j < p → n % (m * p) = r + m * j → ES n ∨ n % (m * p) ∈ kidsOpen m r g j₀
  | [], j₀, h, j, hj0, hjp, _ => by simp [kidsOK] at h; omega
  | e :: g, j₀, h, j, hj0, hjp, hc => by
    simp only [kidsOK, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨he, hg⟩ := h
    by_cases hjj : j = j₀
    · subst hjj
      rcases he with he | he
      · right
        simp only [beq_iff_eq] at he
        simp [kidsOpen, he.1, hc]
      · left
        rw [← hc] at he
        exact reasonOK_sound hn hdivs hfin he
    · rcases kidsOK_sound hn hdivs hfin g (j₀ + 1) hg j (by omega) hjp hc with h | h
      · exact Or.inl h
      · right; simp only [kidsOpen, List.mem_append]; exact Or.inr h

theorem levelOK_sound {m p : Nat} {exc divs : List Nat} {Q : Nat} {fin : Bool} {n : Nat}
    (hm : 0 < m) (hp : 0 < p) (hn : 0 < n) (hdivs : ∀ q ∈ divs, 2 ≤ q ∧ q % 840 ∉ EXC ∧ q ∣ m * p)
    (hfin : fin = true → n % (m * p) ∉ exc ∧ ∀ a, Nat.gcd a (m * p) = 1 → a * a % (m * p) ≠ n % (m * p)) :
    ∀ (P : List Nat) (G : List (List Nat)), levelOK m p exc divs Q fin P G = true →
      n % m ∈ P → ES n ∨ n % (m * p) ∈ opens m P G
  | [], [], _, hP => by simp at hP
  | [], _ :: _, h, _ => by simp [levelOK] at h
  | _ :: _, [], h, _ => by simp [levelOK] at h
  | r :: P, g :: G, h, hP => by
    simp only [levelOK, Bool.and_eq_true] at h
    obtain ⟨hk, hl⟩ := h
    rcases List.mem_cons.mp hP with hr | hP
    · obtain ⟨hc, hj⟩ := child_of (n := n) hm hp
      rw [hr] at hc
      rcases kidsOK_sound hn hdivs hfin g 0 hk _ (Nat.zero_le _) hj hc with h | h
      · exact Or.inl h
      · right; simp only [opens, List.mem_append]; exact Or.inl h
    · rcases levelOK_sound hm hp hn hdivs hfin P G hl hP with h | h
      · exact Or.inl h
      · right; simp only [opens, List.mem_append]; exact Or.inr h
