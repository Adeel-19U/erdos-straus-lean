module

public import ErdosStraus.Tree4.L0
public import ErdosStraus.IonascuWilson

@[expose] public section

/-! Tree cover mod 120,120 (test). -/

def tree4Open0 : List Nat := tree4L0C0P
def tree4Open1 : List Nat := tree4L1C0P
def tree4Open2 : List Nat := []

theorem tree4Link0 : opens 840 tree4L0C0P tree4L0C0G = tree4Open1 := by decide +kernel
theorem tree4Step0 {n : Nat} (hn : 0 < n)  (h : n % 840 ∈ tree4Open0) :
    ES n ∨ n % 9240 ∈ tree4Open1 := by
  rw [← tree4Link0]
  simp only [tree4Open0] at h
  rcases levelOK_sound (m := 840) (p := 11) (by decide) (by decide) hn (by decide) (fun h => absurd h (by decide)) _ _ tree4L0C0_ok h with h' | h'
  · exact Or.inl h'
  · exact Or.inr (h')

theorem tree4Link1 : opens 9240 tree4L1C0P tree4L1C0G = tree4Open2 := by decide +kernel
theorem tree4Step1 {n : Nat} (hn : 0 < n) (hfin : n % 120120 ∉ tree4Extra ∧ ∀ a, Nat.gcd a 120120 = 1 → a * a % 120120 ≠ n % 120120) (h : n % 9240 ∈ tree4Open1) :
    ES n ∨ n % 120120 ∈ tree4Open2 := by
  rw [← tree4Link1]
  simp only [tree4Open1] at h
  rcases levelOK_sound (m := 9240) (p := 13) (by decide) (by decide) hn (by decide) (fun _ => hfin) _ _ tree4L1C0_ok h with h' | h'
  · exact Or.inl h'
  · exact Or.inr (h')

/-- Every n ≥ 2 that is not the square of a unit mod 120120 and not in `tree4Extra` has a solution. -/
theorem ES_tree4 (n : Nat) (h2 : 2 ≤ n) (hsq : ∀ a, Nat.gcd a 120120 = 1 → a * a % 120120 ≠ n % 120120)
    (h : n % 120120 ∉ tree4Extra) : ES n := by
  have hn : 0 < n := by omega
  if he : n % 840 ∈ EXC then
    have h0 : n % 840 ∈ tree4Open0 := by simpa [tree4Open0, tree4L0C0P, EXC] using he
    rcases tree4Step0 hn h0 with h1 | h1
    · exact h1
    rcases tree4Step1 hn ⟨h, hsq⟩ h1 with h2 | h2
    · exact h2
    · simp [tree4Open2] at h2
  else exact mordell n h2 he
