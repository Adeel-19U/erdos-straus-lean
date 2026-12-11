import ErdosStraus.Basic

/-! Certificate checker for the six hard residue classes mod 840. -/

def EXC : List Nat := [1, 121, 169, 289, 361, 529]

abbrev Cert := Nat × Nat × Nat

def okCert (n : Nat) (c : Cert) : Bool :=
  0 < c.1 && 0 < c.2.1 && 0 < c.2.2 &&
    4 * c.1 * c.2.1 * c.2.2 == n * (c.2.1 * c.2.2 + c.1 * c.2.2 + c.1 * c.2.1)

theorem okCert_sound {n : Nat} {c : Cert} (h : okCert n c = true) : ES n := by
  obtain ⟨x, y, z⟩ := c
  simp only [okCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨x, y, z, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- Compact certificate (t, u): x = n/4 + 1 + t, y = (n·x + u)/(4x − n), z = n·x·y/u.
`okCert` then checks the identity exactly, so rounding in the divisions cannot fool it. -/
abbrev CCert := Nat × Nat

def expand (n : Nat) (c : CCert) : Cert :=
  let x := n / 4 + 1 + c.1
  let N := n * x
  let y := (N + c.2) / (4 * x - n)
  (x, y, N * y / c.2)

/-- One row: certificates for 840k+1, 840k+121, …, 840k+529, in that order. -/
def okRow (k : Nat) : List Nat → List CCert → Bool
  | [], [] => true
  | r :: rs, c :: cs => okCert (840 * k + r) (expand (840 * k + r) c) && okRow k rs cs
  | _, _ => false

theorem okRow_sound {k : Nat} : ∀ {rs : List Nat} {cs : List CCert},
    okRow k rs cs = true → ∀ r ∈ rs, ES (840 * k + r)
  | [], _, _, r, hr => by simp at hr
  | r' :: rs, [], h, _, _ => by simp [okRow] at h
  | r' :: rs, c :: cs, h, r, hr => by
    simp only [okRow, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact okCert_sound h.1
    · exact okRow_sound h.2 r hr

def okRows (k : Nat) : List (List CCert) → Bool
  | [] => true
  | row :: rows => okRow k EXC row && okRows (k + 1) rows

theorem okRows_sound : ∀ {k : Nat} {rows : List (List CCert)},
    okRows k rows = true → ∀ i, i < rows.length → ∀ r ∈ EXC, ES (840 * (k + i) + r)
  | _, [], _, i, hi, _, _ => by simp at hi
  | k, row :: rows, h, i, hi, r, hr => by
    simp only [okRows, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using okRow_sound h.1 r hr
    | succ i =>
      have := okRows_sound h.2 i (by simpa using hi) r hr
      rwa [show k + 1 + i = k + (i + 1) by omega] at this
