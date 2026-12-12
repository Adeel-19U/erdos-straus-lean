module

public import ErdosStraus.Mordell
public import ErdosStraus.Poly

@[expose] public section

/-!
# Covering residue classes

The general lemmas that the generated files use to prove whole residue classes:

* `ES_of_dvd`, `ES_of_easy_divisor`: n has a solution if one of its divisors has one, in
  particular if some divisor m ≥ 2 lies outside Mordell's six classes mod 840;
* `ES_of_witness`: n mod M is listed in a table of checked congruence witnesses;
* `ES_of_fam`: n mod M is listed in a table of checked polynomial families.
-/

/-- If m has a solution and m divides n, then n has one (scale x, y, z by n/m). -/
theorem ES_of_dvd {m n : Nat} (hm : ES m) (hd : m ∣ n) (hn : 0 < n) : ES n := by
  obtain ⟨t, rfl⟩ := hd
  exact hm.mul t (Nat.pos_of_ne_zero (by rintro rfl; simp at hn))

/-- n has a solution if some divisor m ≥ 2 of n lies outside Mordell's six classes mod 840. -/
theorem ES_of_easy_divisor {m n : Nat} (h2 : 2 ≤ m) (hm : m % 840 ∉ EXC) (hd : m ∣ n)
    (hn : 0 < n) : ES n :=
  ES_of_dvd (mordell m h2 hm) hd hn

/-- A table of witnesses checked mod M proves every n whose class mod M it lists. -/
theorem ES_of_witness {n M : Nat} (tab : List (Nat × Wit)) (hn : 0 < n)
    (hok : ∀ p ∈ tab, witOK p.1 M p.2 = true) (h : n % M ∈ tab.map Prod.fst) : ES n := by
  obtain ⟨p, hp, he⟩ := List.mem_map.mp h
  exact witOK_sound hn (he ▸ hok p hp)

/-- A polynomial family for one class r mod M: (r, x, y, z), with x, y, z polynomials in k
and n = M·k + r (checked by `famOK`). -/
abbrev Fam := Nat × Poly × Poly × Poly

/-- A table of families checked mod M proves every n whose class mod M it lists. -/
theorem ES_of_fam {n M : Nat} (fs : List Fam)
    (hok : ∀ f ∈ fs, famOK M f.1 f.2.1 f.2.2.1 f.2.2.2 = true) (h : n % M ∈ fs.map Prod.fst) :
    ES n := by
  obtain ⟨f, hf, he⟩ := List.mem_map.mp h
  have := famOK_sound (hok f hf) (n / M)
  rwa [he, Nat.div_add_mod] at this
