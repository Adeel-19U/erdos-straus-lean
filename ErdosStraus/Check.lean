module

public import ErdosStraus.Basic

@[expose] public section

/-! Certificate checking for a verified range of n in the six hard residue classes mod 840. -/

/-- A solution (x, y, z) for one n. -/
abbrev Cert := Nat × Nat × Nat

/-- (x, y, z) is a solution for n: positive, and 4xyz = n(yz + xz + xy). -/
def certOK (n : Nat) (c : Cert) : Bool :=
  0 < c.1 && 0 < c.2.1 && 0 < c.2.2 &&
    4 * c.1 * c.2.1 * c.2.2 == n * (c.2.1 * c.2.2 + c.1 * c.2.2 + c.1 * c.2.1)

/-- A checked solution proves `ES n`. -/
theorem certOK_sound {n : Nat} {c : Cert} (h : certOK n c = true) : ES n := by
  obtain ⟨x, y, z⟩ := c
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨x, y, z, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- Compact certificate (t, u): x = n/4 + 1 + t, y = (n·x + u)/(4x − n), z = n·x·y/u.
`certOK` then checks the identity exactly, so rounding in the divisions cannot fool it. -/
abbrev CCert := Nat × Nat

/-- The solution that a compact certificate stands for. -/
def expand (n : Nat) (c : CCert) : Cert :=
  let x := n / 4 + 1 + c.1
  let N := n * x
  let y := (N + c.2) / (4 * x - n)
  (x, y, N * y / c.2)

/-- n has a valid certificate in the list. -/
def hasCert (cs : List (Nat × CCert)) (n : Nat) : Bool :=
  cs.any fun p => p.1 == n && certOK n (expand n p.2)

/-- A certificate found by `hasCert` proves `ES n`. -/
theorem hasCert_sound {cs : List (Nat × CCert)} {n : Nat} (h : hasCert cs n = true) : ES n := by
  obtain ⟨p, -, hp⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact hp.1 ▸ certOK_sound (hp.1 ▸ hp.2)

/-- Every hard n = 840k + r in block k is below 2, passes `cov`, or has a certificate. -/
def rowOK (cov : Nat → Bool) (cs : List (Nat × CCert)) (k : Nat) : Bool :=
  EXC.all fun r => decide (840 * k + r < 2) || cov (840 * k + r) || hasCert cs (840 * k + r)

/-- `rowOK` for the blocks lo, lo + 1, …, lo + len − 1. -/
def rangeOK (cov : Nat → Bool) (cs : List (Nat × CCert)) (lo : Nat) : Nat → Bool
  | 0 => true
  | len + 1 => rowOK cov cs lo && rangeOK cov cs (lo + 1) len

/-- If `rangeOK` passes, every n ≥ 2 in Mordell's classes in those blocks has a solution,
given that `cov` only accepts n with a solution. -/
theorem rangeOK_sound {cov : Nat → Bool} {cs : List (Nat × CCert)}
    (hcov : ∀ n, 2 ≤ n → cov n = true → ES n) :
    ∀ {lo len : Nat}, rangeOK cov cs lo len = true →
      ∀ k, lo ≤ k → k < lo + len → ∀ r ∈ EXC, 2 ≤ 840 * k + r → ES (840 * k + r)
  | _, 0, _, k, h1, h2, _, _, _ => by omega
  | lo, len + 1, h, k, h1, h2, r, hr, hn => by
    simp only [rangeOK, Bool.and_eq_true] at h
    if hk : k = lo then
      subst hk
      have := List.all_eq_true.mp h.1 r hr
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this with (h0 | hc) | hc
      · omega
      · exact hcov _ hn hc
      · exact hasCert_sound hc
    else
      exact rangeOK_sound hcov h.2 k (by omega) (by omega) r hr hn
