module

public import ErdosStraus.Range
public import ErdosStraus.Salez7

@[expose] public section

/-!
# Certified ranges, chunked, with the Salez filter (Brief 139)

`ErdosStraus/Range.lean` walks one tree per Mordell class in a single `decide +kernel`; at `N = 10⁹` that ran out of
memory. Here the tree is cut at a fixed depth (modulus `M`, e.g. `840·11·13`):

* `treeG leaf lv m s cs` is `tree` with the leaf as a parameter, and `treeG_sound` proves it once for any leaf
  that is sound under an invariant `Inv` on the threaded list.
* Below the cut (`leafC`), a class mod `892371480` that is not a square of a unit (a non-residue mod some
  `q ≤ 23`, `nonSq`) and not in `salez7Listed` is closed by `ES_salez7` (`salezOK_sound`); other classes are
  walked member by member exactly as in `Range.lean` (`leafRun`).
* `nodesOK` checks a list of cut nodes `(s, certificate)`; each chunk theorem is one `decide +kernel` on a
  short list, so kernel memory stays small. `nodesOK_append` joins the chunks by hand.
* Above the cut (`popLeaf`), the walk only checks that every open node is the next one in the joined list, so
  each open class mod `M` is one of the certified nodes (`class_of_chunks`).
-/

/-- Every member `2 ≤ x < N` of class `s` mod `m` has a solution, given all smaller ones. -/
def Good (N m s : Nat) : Prop := ∀ x, x % m = s → x < N → 2 ≤ x → ESBelow x → ES x

/-! ## The Salez filter -/

/-- No `b < k` has `b² ≡ t (mod q)`. -/
def sqFree (q t : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => !Nat.beq (k * k % q) t && sqFree q t k

theorem sqFree_sound {q t : Nat} : ∀ {k : Nat}, sqFree q t k = true → ∀ b, b < k → b * b % q ≠ t
  | 0, _, b, hb => by omega
  | k + 1, h, b, hb => by
    simp only [sqFree, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := h
    rcases Nat.lt_or_ge b k with hbk | hbk
    · exact sqFree_sound h2 b hbk
    · have : b = k := by omega
      subst this
      intro he
      rw [he, Nat.beq_refl] at h1
      contradiction

/-- `s` is a non-residue (or `0`) modulo one of 11, 13, 17, 19, 23. -/
def nonSq (s : Nat) : Bool :=
  sqFree 11 (s % 11) 11 || sqFree 13 (s % 13) 13 || sqFree 17 (s % 17) 17 || sqFree 19 (s % 19) 19 ||
    sqFree 23 (s % 23) 23

theorem nonSq_sound {s : Nat} (h : nonSq s = true) :
    ∀ a, Nat.gcd a 892371480 = 1 → a * a % 892371480 ≠ s % 892371480 := by
  intro a _ he
  have key : ∀ q, q ∣ 892371480 → sqFree q (s % q) q = true → False := by
    intro q hq hs
    have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hq (by decide)
    have h1 : a * a % q = s % q := by
      rw [← Nat.mod_mod_of_dvd (a * a) hq, he, Nat.mod_mod_of_dvd s hq]
    have h2 : (a % q) * (a % q) % q = s % q := by rw [← Nat.mul_mod]; exact h1
    exact sqFree_sound hs (a % q) (Nat.mod_lt _ hq0) h2
  simp only [nonSq, Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · exact key 11 (by decide) h
  · exact key 13 (by decide) h
  · exact key 17 (by decide) h
  · exact key 19 (by decide) h
  · exact key 23 (by decide) h

/-- Every element of the list is found by the tree search. -/
def allMem (t : NatTree) : List Nat → Bool
  | [] => true
  | c :: l => t.mem c && allMem t l

theorem allMem_sound {t : NatTree} : ∀ {l : List Nat}, allMem t l = true → ∀ c ∈ l, t.mem c = true
  | [], _, c, hc => by simp at hc
  | a :: l, h, c, hc => by
    simp only [allMem, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact allMem_sound h.2 c hc

theorem salez7ListedT_complete : allMem salez7ListedT salez7Listed = true := by decide +kernel

/-- The class `s` mod `892371480` is closed by `ES_salez7`. -/
noncomputable def salezOK (s : Nat) : Bool := nonSq s && !salez7ListedT.mem s

theorem salezOK_sound {s x : Nat} (h : salezOK s = true) (hx : x % 892371480 = s) (h2 : 2 ≤ x) : ES x := by
  simp only [salezOK, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h3⟩ := h
  apply ES_salez7 x h2
  · intro a ha
    have := nonSq_sound h1 a ha
    rwa [← hx, Nat.mod_mod] at this
  · rw [hx]
    intro hm
    rw [allMem_sound salez7ListedT_complete s hm] at h3
    contradiction

/-! ## The tree with a parametric leaf -/

/-- `kids` of `Range.lean`, for any type of threaded list. -/
def kidsG {α : Type} (q mask m s : Nat) (g : Nat → List α → Option (List α)) : Nat → List α → Option (List α)
  | 0, cs => some cs
  | j + 1, cs => (kidsG q mask m s g j cs).bind fun cs =>
      bif bitB mask ((s + m * j) / 840 % q) then some cs else g (s + m * j) cs

theorem kidsG_sound {α : Type} {q mask m s : Nat} {g : Nat → List α → Option (List α)} {Inv : List α → Prop}
    {Q : Nat → Prop} (hg : ∀ t cs cs', Inv cs → g t cs = some cs' → Q t ∧ Inv cs') :
    ∀ {k : Nat} {cs cs' : List α}, Inv cs → kidsG q mask m s g k cs = some cs' →
      (∀ j, j < k → bitB mask ((s + m * j) / 840 % q) = true ∨ Q (s + m * j)) ∧ Inv cs'
  | 0, cs, cs', hI, h => by
    simp only [kidsG, Option.some.injEq] at h
    subst h
    exact ⟨fun j hj => by omega, hI⟩
  | k + 1, cs, cs', hI, h => by
    simp only [kidsG] at h
    cases h1 : kidsG q mask m s g k cs with
    | none => simp [h1] at h
    | some c =>
      simp only [h1, Option.bind_some] at h
      obtain ⟨ih1, ih2⟩ := kidsG_sound hg hI h1
      cases hb : bitB mask ((s + m * k) / 840 % q)
      · simp only [hb, Bool.cond_false] at h
        obtain ⟨hq, hI'⟩ := hg _ _ _ ih2 h
        refine ⟨fun j hj => ?_, hI'⟩
        rcases Nat.lt_or_ge j k with hjk | hjk
        · exact ih1 j hjk
        · have : j = k := by omega
          subst this; exact Or.inr hq
      · simp only [hb, Bool.cond_true, Option.some.injEq] at h
        subst h
        refine ⟨fun j hj => ?_, ih2⟩
        rcases Nat.lt_or_ge j k with hjk | hjk
        · exact ih1 j hjk
        · have : j = k := by omega
          subst this; exact Or.inl hb

/-- `tree` of `Range.lean` with the leaf as a parameter. -/
def treeG {α : Type} (leaf : Nat → Nat → List α → Option (List α)) :
    List (Nat × Nat) → Nat → Nat → List α → Option (List α)
  | [], m, s, cs => leaf m s cs
  | p :: lv, m, s, cs => kidsG p.1 p.2 m s (fun s' cs' => treeG leaf lv (m * p.1) s' cs') p.1 cs

/-- What the walk below class `s` mod `m` gives: the class is good when it is a genuine class of `r`. -/
def NodeP (r N m s : Nat) : Prop := 0 < m → 840 ∣ m → s < m → s % 840 = r → Good N m s

theorem treeG_sound {α : Type} {r N : Nat} {leaf : Nat → Nat → List α → Option (List α)} {Inv : List α → Prop}
    (hleaf : ∀ m s cs cs', Inv cs → leaf m s cs = some cs' → NodeP r N m s ∧ Inv cs') :
    ∀ {lv : List (Nat × Nat)}, (∀ p ∈ lv, CovP r p ∧ 0 < p.1) → ∀ {m s : Nat} {cs cs' : List α},
      Inv cs → treeG leaf lv m s cs = some cs' → NodeP r N m s ∧ Inv cs'
  | [], _, m, s, cs, cs', hI, h => hleaf m s cs cs' hI h
  | (q, mask) :: lv, hlv, m, s, cs, cs', hI, h => by
    simp only [treeG] at h
    have hq := hlv (q, mask) List.mem_cons_self
    have hq0 : 0 < q := hq.2
    have hlv' : ∀ p ∈ lv, CovP r p ∧ 0 < p.1 := fun p hp => hlv p (List.mem_cons_of_mem _ hp)
    obtain ⟨hk, hI'⟩ := kidsG_sound (Q := fun t => NodeP r N (m * q) t)
      (fun t c c' hc hg => treeG_sound hleaf hlv' hc hg) hI h
    refine ⟨fun hm hm840 hs hr x hx hxN hx2 ih => ?_, hI'⟩
    have hmq : 0 < m * q := Nat.mul_pos hm hq0
    have hmq840 : 840 ∣ m * q := Nat.dvd_trans hm840 (Nat.dvd_mul_right m q)
    have hj : x / m % q < q := Nat.mod_lt _ hq0
    have hxmq : x % (m * q) = s + m * (x / m % q) := by rw [Nat.mod_mul, hx]
    have hxr : x % 840 = r := by rw [← Nat.mod_mod_of_dvd x hm840, hx, hr]
    rcases hk _ hj with hb | hg
    · have h840q : 840 * q ∣ m * q := Nat.mul_dvd_mul_right hm840 q
      have e1 : (s + m * (x / m % q)) / 840 % q = x / 840 % q := by
        rw [← hxmq, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd x h840q, Nat.mod_mul_right_div_self]
      rw [e1] at hb
      exact hq.1 x hx2 hxr hb
    · have hs' : s + m * (x / m % q) < m * q := by rw [← hxmq]; exact Nat.mod_lt _ hmq
      have hr' : (s + m * (x / m % q)) % 840 = r := by
        obtain ⟨t, ht⟩ := hm840; rw [ht, Nat.mul_assoc, Nat.add_mul_mod_self_left, hr]
      exact hg hmq hmq840 hs' hr' x hxmq hxN hx2 ih

/-! ## Below the cut: the Salez filter, then the member walk -/

/-- The leaf below the cut: closed by `ES_salez7` at modulus `892371480`, or walked member by member. -/
noncomputable def leafC (N : Nat) (lf : List (Nat × Nat)) (m s : Nat) (cs : List Wit) : Option (List Wit) :=
  bif Nat.beq m 892371480 && salezOK s then some cs else leafRun lf N m (N / m + 1) s cs

theorem leafC_sound {r N : Nat} {lf : List (Nat × Nat)} (hlf : ∀ p ∈ lf, CovP r p) :
    ∀ m s cs cs', True → leafC N lf m s cs = some cs' → NodeP r N m s ∧ True := by
  intro m s cs cs' _ h
  refine ⟨fun hm hm840 hs hr x hx hxN hx2 ih => ?_, trivial⟩
  unfold leafC at h
  cases hc : (Nat.beq m 892371480 && salezOK s)
  · simp only [hc, Bool.cond_false] at h
    have hsx : s ≤ x := by rw [← hx]; exact Nat.mod_le x m
    exact leafRun_sound hlf hm hm840 hr h x hsx (by rw [hx, Nat.mod_eq_of_lt hs]) hxN hx2 ih
  · simp only [Bool.and_eq_true] at hc
    obtain ⟨h1, h2⟩ := hc
    have := Nat.eq_of_beq_eq_true h1
    subst this
    exact salezOK_sound h2 hx hx2

/-- A chunk: every node `(s, cert)` is a class of `r` mod `M` whose subtree is certified by `cert`. -/
noncomputable def nodesOK (N r M : Nat) (lf lv : List (Nat × Nat)) : List (Nat × List Wit) → Bool
  | [] => true
  | (s, c) :: l => Nat.blt s M && Nat.beq (s % 840) r && (treeG (leafC N lf) lv M s c).isSome && nodesOK N r M lf lv l

theorem nodesOK_append {N r M : Nat} {lf lv : List (Nat × Nat)} :
    ∀ {A B : List (Nat × List Wit)}, nodesOK N r M lf lv A = true → nodesOK N r M lf lv B = true →
      nodesOK N r M lf lv (A ++ B) = true
  | [], _, _, hB => hB
  | (s, c) :: A, B, hA, hB => by
    simp only [nodesOK, Bool.and_eq_true] at hA
    simp only [List.cons_append, nodesOK, Bool.and_eq_true]
    exact ⟨hA.1, nodesOK_append hA.2 hB⟩

theorem nodesOK_sound {N r M : Nat} {lf lv : List (Nat × Nat)} (hlf : ∀ p ∈ lf, CovP r p)
    (hlv : ∀ p ∈ lv, CovP r p ∧ 0 < p.1) (hM : 0 < M) (hM840 : 840 ∣ M) :
    ∀ {L : List (Nat × List Wit)}, nodesOK N r M lf lv L = true → ∀ t ∈ L.map Prod.fst, Good N M t
  | [], _, t, ht => by simp at ht
  | (s, c) :: L, h, t, ht => by
    simp only [nodesOK, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    simp only [List.map_cons, List.mem_cons] at ht
    rcases ht with rfl | ht
    · obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp h3
      exact (treeG_sound (leafC_sound hlf) hlv trivial hc').1 hM hM840 h1 (Nat.eq_of_beq_eq_true h2)
    · exact nodesOK_sound hlf hlv hM hM840 h4 t ht

/-! ## Above the cut: every open node is the next certified one -/

/-- The leaf above the cut: the node is the next entry of the list (at modulus `M`). -/
def popLeaf (M m s : Nat) : List Nat → Option (List Nat)
  | [] => none
  | t :: ns => bif Nat.beq t s && Nat.beq m M then some ns else none

theorem popLeaf_sound {r N M : Nat} :
    ∀ m s cs cs', (∀ t ∈ cs, Good N M t) → popLeaf M m s cs = some cs' →
      NodeP r N m s ∧ (∀ t ∈ cs', Good N M t)
  | m, s, [], cs', _, h => by simp [popLeaf] at h
  | m, s, t :: ns, cs', hI, h => by
    simp only [popLeaf] at h
    cases hc : (Nat.beq t s && Nat.beq m M)
    · simp [hc] at h
    · simp only [hc, Bool.cond_true, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hc
      have e1 := Nat.eq_of_beq_eq_true hc.1
      have e2 := Nat.eq_of_beq_eq_true hc.2
      subst e1 e2
      exact ⟨fun _ _ _ _ => hI t List.mem_cons_self, fun t' ht' => hI t' (List.mem_cons_of_mem _ ht')⟩

/-- One Mordell class from its chunks: the walk above the cut meets exactly the certified nodes. -/
theorem class_of_chunks {N r M : Nat} {lf lvT lvB : List (Nat × Nat)} {L : List (Nat × List Wit)}
    (hlf : ∀ p ∈ lf, CovP r p) (hlvT : ∀ p ∈ lvT, CovP r p ∧ 0 < p.1) (hlvB : ∀ p ∈ lvB, CovP r p ∧ 0 < p.1)
    (hM : 0 < M) (hM840 : 840 ∣ M) (hr : r < 840)
    (hL : nodesOK N r M lf lvB L = true) (htop : (treeG (popLeaf M) lvT 840 r (L.map Prod.fst)).isSome = true) :
    ∀ x, x % 840 = r → x < N → 2 ≤ x → ESBelow x → ES x := by
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp htop
  exact (treeG_sound popLeaf_sound hlvT (nodesOK_sound hlf hlvB hM hM840 hL) hc').1 (by decide)
    (Nat.dvd_refl _) hr (Nat.mod_eq_of_lt hr)
