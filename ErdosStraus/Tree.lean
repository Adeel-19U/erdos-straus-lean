module

public import ErdosStraus.Families

@[expose] public section

/-!
# Tree certificates for residue-class covers

This is the checker behind the results modulo 2,762,760 and Salez's moduli. It formalizes the
sieve: start from Mordell's six classes mod 840 and refine one prime at a time. A class r mod m
is split into its p lifts r + m·j mod m·p (j < p). Each lift either has a *reason* (below) or
stays *open* and is refined at the next level. A class settled at a coarse modulus is checked
once, for all of its lifts.

**Entries.** A reason is a 4-tuple `(kind, a, b, c)` (`Wit`), stored packed as the number
kind + 16·(a + A·(b + B·c)), with Q = (A, B), except square roots: each parent class r mod m
carries one square root s (list S), and a square child stores only t + 1, standing for the root
s + m·t (by the Chinese remainder theorem a root of this form exists when s is a root of r).
`unpack` reverses this. Nothing about the packing needs to be trusted: the checker
judges whatever tuple it unpacks. For a class r mod m:

* kind 0 (last level only): r is excluded by the final theorem: it is the square of the unit
  a mod m, or (a = 0) it is one of the listed classes, given as a search tree `exc` (`NatTree`;
  only membership in `exc.toList` is used, so nothing about the tree's order is trusted);
* kind 1, 2: a Type I / Type II congruence witness, checked by `witOK` (`Congruence.lean`);
* kind 3: r is divisible by a (a ∣ m, a ≥ 2, a mod 840 outside Mordell's classes; a need not be
  prime), so every n ≡ r has a divisor with a solution;
* kinds 5–10: an Elsholtz–Tao family with parameters a, b, c, checked by `famLinOK`
  (`Families.lean`);
* kind 15: open;
* any other kind is rejected (`witOK` rejects kind 4, `famLinOK` kinds 11–14).

**Soundness.** `levelOK_sound` says: if a level's data passes `levelOK`, then every n whose class
mod m is one of the parents either has a solution or lies in a child left open. `splitOK_sound`
does the same for a last refinement with no open children, where each parent may be split by
its own factor (the length of its group). These two lemmas are the whole argument; the
generated files only supply data that `decide` checks against them.

**Speed.** `decide +kernel` makes the kernel evaluate the checker, entry by entry. So the checker
is written for the kernel: the hot functions use `cond`, `Nat.beq`, `Nat.mod` and friends rather
than `if`, `==` and `%` (which first unfold through type classes and `Decidable` instances), and
`entryF`, `witF` are proved equal to the readable `entryOK`, `witOK`; `levelO` checks a chunk and
its open children in one pass (`levelO_spec`); the listed classes are a search tree.
-/

/-- A binary tree of naturals, used as a search tree for the listed classes. -/
inductive NatTree where
  | leaf
  | node (l : NatTree) (k : Nat) (r : NatTree)

/-- The elements of a tree, in order. -/
def NatTree.toList : NatTree → List Nat
  | .leaf => []
  | .node l k r => l.toList ++ k :: r.toList

/-- Search for c, assuming the tree is ordered. (If it is not, the search may miss an element;
it never reports one that is absent, by `NatTree.mem_sound`.) -/
def NatTree.mem (c : Nat) : NatTree → Bool
  | .leaf => false
  | .node l k r => Nat.beq c k || (bif Nat.blt c k then mem c l else mem c r)

theorem NatTree.mem_sound {c : Nat} : ∀ {t : NatTree}, t.mem c = true → c ∈ t.toList
  | .leaf, h => by simp [mem] at h
  | .node l k r, h => by
    simp only [mem, Bool.or_eq_true] at h
    simp only [toList, List.mem_append, List.mem_cons]
    rcases h with h | h
    · exact Or.inr (Or.inl (Nat.eq_of_beq_eq_true h))
    · cases hb : Nat.blt c k <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h
      · exact Or.inr (Or.inr (mem_sound h))
      · exact Or.inl (mem_sound h)

/-- Unpack the entry e for the class c. A square-root entry 16·(t + 1) stands for the root
s + k·t, where s is a root of the parent class mod k (given once per parent); 0 stands for a
listed class. In a Type II witness (2, a, b, t) the last field is t ≥ 0 standing for
e = 4ab − (c mod 4ab) + 4ab·t, the values of e with c + e ≡ 0 (mod 4ab); in practice t = 0. -/
def unpack (Q : Nat × Nat) (s k c e : Nat) : Wit :=
  let t := Nat.mod e 16
  let f := Nat.div e 16
  bif Nat.beq t 0 then (0, bif Nat.beq f 0 then 0 else Nat.add s (Nat.mul k (Nat.sub f 1)), 0, 0)
  else
    let a := Nat.mod f Q.1
    let g := Nat.div f Q.1
    let b := Nat.mod g Q.2
    let x := Nat.div g Q.2
    bif Nat.beq t 2 then
      let m4 := Nat.mul (Nat.mul 4 a) b
      (2, a, b, Nat.add (Nat.sub m4 (Nat.mod c m4)) (Nat.mul m4 x))
    else (t, a, b, x)

/-- Is `w` a valid reason for the class c mod M? (`exc`: the listed exclusions.) -/
def entryOK (M : Nat) (exc : NatTree) (c : Nat) (w : Wit) : Bool :=
  if w.1 = 0 then (w.2.1 * w.2.1 % M == c && Nat.gcd w.2.1 M == 1) || exc.mem c
  else if w.1 = 3 then
    let q := w.2.1
    2 ≤ q && !EXC.contains (q % 840) && M % q == 0 && c % q == 0
  else if 5 ≤ w.1 then famLinOK M c w
  else witOK c M w

/-- A reason of nonzero kind gives a solution for every n in the class. -/
theorem entryOK_sound_nz {M n : Nat} {exc : NatTree} {w : Wit} (hn : 0 < n) (hk : w.1 ≠ 0)
    (h : entryOK M exc (n % M) w = true) : ES n := by
  obtain ⟨k, a, b, x⟩ := w
  unfold entryOK at h
  split at h
  · exact absurd ‹_› hk
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at h
    obtain ⟨⟨⟨h2, hq⟩, hM⟩, hc⟩ := h
    have hdvd : a ∣ n := by
      have := Nat.mod_mod_of_dvd n (Nat.dvd_of_mod_eq_zero hM)
      exact Nat.dvd_of_mod_eq_zero (by omega)
    exact ES_of_easy_divisor h2 (by simpa using hq) hdvd hn
  split at h
  · exact famLinOK_sound h rfl hn
  · exact witOK_sound hn h

/-- A reason, possibly an exclusion, gives a solution for every n in the class that the final
theorem does not exclude. -/
theorem entryOK_sound {M n : Nat} {exc : NatTree} {w : Wit} (hn : 0 < n)
    (hexc : n % M ∉ exc.toList) (hsq : ∀ a, Nat.gcd a M = 1 → a * a % M ≠ n % M)
    (h : entryOK M exc (n % M) w = true) : ES n := by
  by_cases hk : w.1 = 0
  · obtain ⟨k, a, b, x⟩ := w
    simp only at hk; subst hk
    simp only [entryOK, ite_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨h, hg⟩ | h
    · exact absurd h (hsq a hg)
    · exact absurd (NatTree.mem_sound h) hexc
  · exact entryOK_sound_nz hn hk h

/-- `entryOK` with the kernel's primitive operations (`cond`, `Nat.beq`, `Nat.mod`, …) in place
of `if`, `==` and `%`: the same function (`entryF_eq`), but faster for `decide +kernel`. -/
def entryF (M : Nat) (exc : NatTree) (c : Nat) (w : Wit) : Bool :=
  bif Nat.beq w.1 0 then
    (Nat.beq (Nat.mod (Nat.mul w.2.1 w.2.1) M) c && Nat.beq (Nat.gcd w.2.1 M) 1) || exc.mem c
  else bif Nat.beq w.1 3 then
    Nat.ble 2 w.2.1 && !EXC.contains (Nat.mod w.2.1 840) && Nat.beq (Nat.mod M w.2.1) 0 &&
      Nat.beq (Nat.mod c w.2.1) 0
  else bif Nat.ble 5 w.1 then famLinOK M c w
  else witF c M w

theorem entryF_eq (M : Nat) (exc : NatTree) (c : Nat) (w : Wit) :
    entryF M exc c w = entryOK M exc c w := by
  obtain ⟨k, a, b, x⟩ := w
  simp only [entryF, entryOK]
  by_cases h0 : k = 0
  · subst h0; rfl
  simp only [Nat.beq_false_of_ne' h0, h0, ↓reduceIte, Bool.cond_false]
  by_cases h3 : k = 3
  · subst h3; rfl
  simp only [Nat.beq_false_of_ne' h3, h3, ↓reduceIte, Bool.cond_false]
  by_cases h5 : 5 ≤ k
  · simp only [show Nat.ble 5 k = true from Nat.ble_eq.mpr h5, h5, ↓reduceIte, Bool.cond_true]
  · simp only [show Nat.ble 5 k = false from Bool.eq_false_iff.mpr (fun h => h5 (Nat.ble_eq.mp h)),
      h5, ↓reduceIte, Bool.cond_false, witF_eq]

/-- The packed entry e as a reason for the class c mod m; exclusions only at the last level. -/
def reasonOK (m : Nat) (exc : NatTree) (Q : Nat × Nat) (fin : Bool) (s k c e : Nat) : Bool :=
  let w := unpack Q s k c e
  (fin || !Nat.beq w.1 0) && entryF m exc c w

/-- A child with a reason, at the final level possibly an exclusion, gives a solution for every n in
it that the final theorem does not exclude. -/
theorem reasonOK_sound {m n : Nat} {exc : NatTree} {Q : Nat × Nat} {fin : Bool} {s k e : Nat} (hn : 0 < n)
    (hfin : fin = true → n % m ∉ exc.toList ∧ ∀ a, Nat.gcd a m = 1 → a * a % m ≠ n % m)
    (h : reasonOK m exc Q fin s k (n % m) e = true) : ES n := by
  unfold reasonOK at h
  simp only [entryF_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨hk, h⟩ := h
  cases fin with
  | true => exact entryOK_sound hn (hfin rfl).1 (hfin rfl).2 h
  | false => exact entryOK_sound_nz hn (Nat.ne_of_beq_eq_false (by simpa using hk)) h

/-- The children r + m·j (j ≥ j₀) of the class r mod m, at modulus m·p, against the entries g:
each is open (kind 15) or has a reason. s is a square root of r mod m (or anything). -/
def kidsOK (m p : Nat) (exc : NatTree) (Q : Nat × Nat) (fin : Bool) (r s : Nat) : List Nat → Nat → Bool
  | [], j => Nat.beq j p
  | e :: g, j => (Nat.beq (Nat.mod e 16) 15 || reasonOK (Nat.mul m p) exc Q fin s m (Nat.add r (Nat.mul m j)) e) &&
      kidsOK m p exc Q fin r s g (Nat.succ j)

/-- The children left open. -/
def kidsOpen (m : Nat) (r : Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | e :: g, j => (bif Nat.beq (Nat.mod e 16) 15 then [Nat.add r (Nat.mul m j)] else []) ++
      kidsOpen m r g (Nat.succ j)

/-- A level: parents P (classes mod m) with square roots S (missing ones count as 0), each with
its group of p children in G. -/
def levelOK (m p : Nat) (exc : NatTree) (Q : Nat × Nat) (fin : Bool) :
    List Nat → List Nat → List (List Nat) → Bool
  | [], _, [] => true
  | r :: P, S, g :: G => kidsOK m p exc Q fin r (S.headD 0) g 0 && levelOK m p exc Q fin P S.tail G
  | _, _, _ => false

/-- The classes mod m·p left open by a level. -/
def opens (m : Nat) : List Nat → List (List Nat) → List Nat
  | r :: P, g :: G => kidsOpen m r g 0 ++ opens m P G
  | _, _ => []

/-- A final split: each parent r mod m is split by its own factor p = (length of its group),
and every child has a reason (no exclusions, nothing open). -/
def splitOK (m : Nat) (Q : Nat × Nat) : List Nat → List (List Nat) → Bool
  | [], [] => true
  | r :: P, g :: G => 0 < g.length && kidsOK m g.length .leaf Q false r 0 g 0 &&
      kidsOpen m r g 0 == [] && splitOK m Q P G
  | _, _ => false

/-! ### One pass

`levelOK` and `opens` walk the same entries; `levelO` does both at once, matching the children
left open, in order, against a given list O (`levelO_spec`). -/

/-- The children of r against g as in `kidsOK`, with the open ones matched in order against the
front of O; the rest of O, or `none`. -/
def kidsO (m p : Nat) (exc : NatTree) (Q : Nat × Nat) (fin : Bool) (r s : Nat) :
    List Nat → Nat → List Nat → Option (List Nat)
  | [], j, O => bif Nat.beq j p then some O else none
  | e :: g, j, O =>
    bif Nat.beq (Nat.mod e 16) 15 then
      (match O with
       | c :: O' => bif Nat.beq c (Nat.add r (Nat.mul m j)) then kidsO m p exc Q fin r s g (Nat.succ j) O'
         else none
       | [] => none)
    else bif reasonOK (Nat.mul m p) exc Q fin s m (Nat.add r (Nat.mul m j)) e then
      kidsO m p exc Q fin r s g (Nat.succ j) O
    else none

theorem kidsO_spec {m p : Nat} {exc : NatTree} {Q : Nat × Nat} {fin : Bool} {r s : Nat} :
    ∀ (g : List Nat) (j : Nat) (O O' : List Nat), kidsO m p exc Q fin r s g j O = some O' →
      kidsOK m p exc Q fin r s g j = true ∧ O = kidsOpen m r g j ++ O'
  | [], j, O, O', h => by
    simp only [kidsO] at h
    cases hj : Nat.beq j p <;> simp only [hj, Bool.cond_true, Bool.cond_false, reduceCtorEq,
      Option.some.injEq] at h
    exact ⟨by simpa [kidsOK] using hj, by simp [kidsOpen, h]⟩
  | e :: g, j, O, O', h => by
    simp only [kidsO] at h
    cases he : Nat.beq (Nat.mod e 16) 15 <;> simp only [he, Bool.cond_true, Bool.cond_false] at h
    · cases hr : reasonOK (Nat.mul m p) exc Q fin s m (Nat.add r (Nat.mul m j)) e <;>
        simp only [hr, Bool.cond_true, Bool.cond_false, reduceCtorEq] at h
      obtain ⟨h1, h2⟩ := kidsO_spec g _ O O' h
      refine ⟨?_, ?_⟩
      · simp only [kidsOK, he, hr, h1, Bool.false_or, Bool.and_self]
      · simp only [kidsOpen, he, Bool.cond_false, List.nil_append]; exact h2
    · match O, h with
      | c :: O₁, h =>
        cases hc : Nat.beq c (Nat.add r (Nat.mul m j)) <;>
          simp only [hc, Bool.cond_true, Bool.cond_false, reduceCtorEq] at h
        obtain ⟨h1, h2⟩ := kidsO_spec g _ O₁ O' h
        refine ⟨?_, ?_⟩
        · simp only [kidsOK, he, h1, Bool.true_or, Bool.and_self]
        · simp only [kidsOpen, he, Bool.cond_true, List.cons_append, List.nil_append, h2,
            Nat.eq_of_beq_eq_true hc]

/-- A level as in `levelOK`, whose children left open are exactly O (`levelO_spec`). -/
def levelO (m p : Nat) (exc : NatTree) (Q : Nat × Nat) (fin : Bool) :
    List Nat → List Nat → List (List Nat) → List Nat → Bool
  | [], _, [], O => O.isEmpty
  | r :: P, S, g :: G, O =>
    match kidsO m p exc Q fin r (S.headD 0) g 0 O with
    | some O' => levelO m p exc Q fin P S.tail G O'
    | none => false
  | _, _, _, _ => false

theorem levelO_spec {m p : Nat} {exc : NatTree} {Q : Nat × Nat} {fin : Bool} :
    ∀ (P S : List Nat) (G : List (List Nat)) (O : List Nat), levelO m p exc Q fin P S G O = true →
      levelOK m p exc Q fin P S G = true ∧ opens m P G = O
  | [], _, [], O, h => by
    simp only [levelO, List.isEmpty_iff] at h; subst h; exact ⟨rfl, rfl⟩
  | [], _, _ :: _, _, h => by simp [levelO] at h
  | _ :: _, _, [], _, h => by simp [levelO] at h
  | r :: P, S, g :: G, O, h => by
    simp only [levelO] at h
    split at h
    · rename_i O' hk
      obtain ⟨h1, h2⟩ := kidsO_spec g 0 O O' hk
      obtain ⟨h3, h4⟩ := levelO_spec P S.tail G O' h
      exact ⟨by simp only [levelOK, h1, h3, Bool.and_self], by simp only [opens, h4, h2]⟩
    · contradiction

/-- The class of n modulo m·p is a child r + m·j, j < p, of its class r modulo m. -/
theorem child_of {m p n : Nat} (hm : 0 < m) (hp : 0 < p) :
    n % (m * p) = n % m + m * (n % (m * p) / m) ∧ n % (m * p) / m < p := by
  have h1 : n % (m * p) % m = n % m := Nat.mod_mod_of_dvd n (Nat.dvd_mul_right m p)
  have h2 : n % (m * p) < m * p := Nat.mod_lt _ (Nat.mul_pos hm hp)
  constructor
  · have := Nat.mod_add_div (n % (m * p)) m
    omega
  · exact (Nat.div_lt_iff_lt_mul hm).mpr (by rw [Nat.mul_comm p m]; exact h2)

/-- If `kidsOK` passes for the parent r, every n in a child of r has a solution, is excluded,
or lies in an open child. -/
theorem kidsOK_sound {m p : Nat} {exc : NatTree} {Q : Nat × Nat} {fin : Bool} {r s n : Nat} (hn : 0 < n)
    (hfin : fin = true → n % (m * p) ∉ exc.toList ∧
      ∀ a, Nat.gcd a (m * p) = 1 → a * a % (m * p) ≠ n % (m * p)) :
    ∀ (g : List Nat) (j₀ : Nat), kidsOK m p exc Q fin r s g j₀ = true →
      ∀ j, j₀ ≤ j → j < p → n % (m * p) = r + m * j → ES n ∨ n % (m * p) ∈ kidsOpen m r g j₀
  | [], j₀, h, j, hj0, hjp, _ => by simp [kidsOK, Nat.beq_eq] at h; omega
  | e :: g, j₀, h, j, hj0, hjp, hc => by
    simp only [kidsOK, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨he, hg⟩ := h
    by_cases hjj : j = j₀
    · subst hjj
      rcases he with he | he
      · right
        have he' : Nat.beq (Nat.mod e 16) 15 = true := he
        simp only [kidsOpen, he', Bool.cond_true, List.mem_append, List.mem_singleton]
        exact Or.inl hc
      · left
        have he' : reasonOK (m * p) exc Q fin s m (r + m * j) e = true := he
        rw [← hc] at he'
        exact reasonOK_sound hn hfin he'
    · rcases kidsOK_sound hn hfin g (j₀ + 1) hg j (by omega) hjp hc with h | h
      · exact Or.inl h
      · right; simp only [kidsOpen, List.mem_append]; exact Or.inr h

/-- **A level is sound**: every n in a parent class has a solution or lies in an open child. -/
theorem levelOK_sound {m p : Nat} {exc : NatTree} {Q : Nat × Nat} {fin : Bool} {n : Nat}
    (hm : 0 < m) (hp : 0 < p) (hn : 0 < n)
    (hfin : fin = true → n % (m * p) ∉ exc.toList ∧
      ∀ a, Nat.gcd a (m * p) = 1 → a * a % (m * p) ≠ n % (m * p)) :
    ∀ (P S : List Nat) (G : List (List Nat)), levelOK m p exc Q fin P S G = true →
      n % m ∈ P → ES n ∨ n % (m * p) ∈ opens m P G
  | [], _, [], _, hP => by simp at hP
  | [], _, _ :: _, h, _ => by simp [levelOK] at h
  | _ :: _, _, [], h, _ => by simp [levelOK] at h
  | r :: P, S, g :: G, h, hP => by
    simp only [levelOK, Bool.and_eq_true] at h
    obtain ⟨hk, hl⟩ := h
    rcases List.mem_cons.mp hP with hr | hP
    · obtain ⟨hc, hj⟩ := child_of (n := n) hm hp
      rw [hr] at hc
      rcases kidsOK_sound hn hfin g 0 hk _ (Nat.zero_le _) hj hc with h | h
      · exact Or.inl h
      · right; simp only [opens, List.mem_append]; exact Or.inl h
    · rcases levelOK_sound hm hp hn hfin P S.tail G hl hP with h | h
      · exact Or.inl h
      · right; simp only [opens, List.mem_append]; exact Or.inr h

/-- **A final split is sound**: every n in a parent class has a solution. -/
theorem splitOK_sound {m n : Nat} {Q : Nat × Nat} (hm : 0 < m) (hn : 0 < n) :
    ∀ (P : List Nat) (G : List (List Nat)), splitOK m Q P G = true → n % m ∈ P → ES n
  | [], [], _, hP => by simp at hP
  | [], _ :: _, h, _ => by simp [splitOK] at h
  | _ :: _, [], h, _ => by simp [splitOK] at h
  | r :: P, g :: G, h, hP => by
    simp only [splitOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨hp, hk⟩, ho⟩, hs⟩ := h
    rcases List.mem_cons.mp hP with hr | hP
    · obtain ⟨hc, hj⟩ := child_of (n := n) (p := g.length) hm hp
      rw [hr] at hc
      rcases kidsOK_sound (exc := .leaf) (Q := Q) (fin := false) hn (fun h => absurd h (by decide))
          g 0 hk _ (Nat.zero_le _) hj hc with h | h
      · exact h
      · rw [ho] at h; simp at h
    · exact splitOK_sound hm hn P G hs hP

/-! ## Combining chunks

A certificate is cut into many small chunks so that each kernel check stays small. `Covers`
states what a chunk proves, and `Covers.append` combines two chunks, so the chunks of a level
are combined as a balanced binary tree of `Covers.append`.

The chunks themselves form a tree (scripts/gen_tree.py): the children a chunk leaves open are
cut into the chunks of the next level, and the chunk's list of open children is *defined* as the
concatenation of their parent lists. So the open classes of one level and the parents of the
next agree by definition, and nothing is compared element by element. -/

/-- Every n > 0 satisfying `side` whose class mod m is in P has a solution, or its class mod M
is in O. (`side` is the hypothesis of the final theorem at the last level, and `True` before.) -/
def Covers (m M : Nat) (side : Nat → Prop) (P O : List Nat) : Prop :=
  ∀ n, 0 < n → side n → n % m ∈ P → ES n ∨ n % M ∈ O

/-- No parents: nothing to cover. -/
theorem Covers.nil {m M : Nat} {side : Nat → Prop} : Covers m M side [] [] :=
  fun _ _ _ h => absurd h (List.not_mem_nil)

/-- Two chunks together cover the union of their parents. -/
theorem Covers.append {m M : Nat} {side : Nat → Prop} {P₁ O₁ P₂ O₂ : List Nat}
    (h₁ : Covers m M side P₁ O₁) (h₂ : Covers m M side P₂ O₂) :
    Covers m M side (P₁ ++ P₂) (O₁ ++ O₂) := by
  intro n hn hs hP
  rcases List.mem_append.mp hP with h | h
  · rcases h₁ n hn hs h with e | e
    · exact Or.inl e
    · exact Or.inr (List.mem_append.mpr (Or.inl e))
  · rcases h₂ n hn hs h with e | e
    · exact Or.inl e
    · exact Or.inr (List.mem_append.mpr (Or.inr e))

/-- A checked level chunk covers its parents. -/
theorem levelOK_covers {m p : Nat} {exc : NatTree} {Q : Nat × Nat} {fin : Bool} {side : Nat → Prop}
    {P S : List Nat} {G : List (List Nat)} (hm : 0 < m) (hp : 0 < p)
    (hfin : ∀ n, side n → fin = true → n % (m * p) ∉ exc.toList ∧
      ∀ a, Nat.gcd a (m * p) = 1 → a * a % (m * p) ≠ n % (m * p))
    (h : levelOK m p exc Q fin P S G = true) : Covers m (m * p) side P (opens m P G) :=
  fun n hn hs hP => levelOK_sound hm hp hn (hfin n hs) P S G h hP

/-- A checked split chunk covers its parents, leaving nothing open. -/
theorem splitOK_covers {m : Nat} {Q : Nat × Nat} {side : Nat → Prop} {P : List Nat} {G : List (List Nat)}
    (hm : 0 < m) (h : splitOK m Q P G = true) : Covers m m side P [] :=
  fun _n hn _ hP => Or.inl (splitOK_sound hm hn P G h hP)

/-- A chunk checked in one pass (`levelO`) covers its parents, leaving the children in O. -/
theorem levelO_covers {m p : Nat} {exc : NatTree} {Q : Nat × Nat} {fin : Bool} {side : Nat → Prop}
    {P S O : List Nat} {G : List (List Nat)} (hm : 0 < m) (hp : 0 < p)
    (hfin : ∀ n, side n → fin = true → n % (m * p) ∉ exc.toList ∧
      ∀ a, Nat.gcd a (m * p) = 1 → a * a % (m * p) ≠ n % (m * p))
    (h : levelO m p exc Q fin P S G O = true) : Covers m (m * p) side P O :=
  (levelO_spec P S G O h).2 ▸ levelOK_covers hm hp hfin (levelO_spec P S G O h).1
