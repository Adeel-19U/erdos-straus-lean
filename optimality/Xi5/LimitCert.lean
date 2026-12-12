import Xi5.LimitCertData

/-!
# Theorem 5.2 of `notes/limit-set.md`: the easy direction at p = 17 (Brief 23)

Let N₁₁ = 2⁴·3·5·7·13·1069. Every n ≡ 1 (mod N₁₁) whose residue mod 17 is a non-residue and whose
residue mod 11 is a unit lies in an Elsholtz–Tao family class (`Xi5.Fam`) whose modulus divides
17·11·N₁₁, unless n ≡ 5 or 7 (mod 17) and n ≡ 1 (mod 11). The same holds with 13 in place of 11
and N₁₃ = 2⁴·3·7·11²·19·73·181.

Because the class is determined modulo 17·q·N, this is the profinite statement of Theorem 5.2:
every ξ ∈ Ẑ^× with ξ ≡ 1 (mod N), ξ₁₇ a non-residue, lies in a family class unless ξ₁₇ ≡ 5, 7
(mod 17) and ξ_q ≡ 1 (mod q). (The modulus dividing 17·q·N also records that the classes have
level ≤ 1 at 17 and at q.)

The certificates (`LimitCertData.lean`, 78 and 94 entries) are checked by `decide +kernel`: each
entry's residues, positivity of the parameters, membership of its residue in its class, and that
the class modulus divides 17·q·N; and that the entries cover every pair (u, v) but the excluded
ones. This is the easy direction only: it does not show that any point lies in X.
-/

namespace Xi5.LimitCert

/-- N₁₁ = 2⁴·3·5·7·13·1069. -/
def N11 : ℕ := 2 ^ 4 * 3 * 5 * 7 * 13 * 1069

/-- N₁₃ = 2⁴·3·7·11²·19·73·181. -/
def N13 : ℕ := 2 ^ 4 * 3 * 7 * 11 ^ 2 * 19 * 73 * 181

theorem cert11_ok : cert11.all (Entry.ok 11 N11) = true := by decide +kernel

theorem cert11_covers : covers 11 cert11 = true := by decide +kernel

theorem cert13_ok : cert13.all (Entry.ok 13 N13) = true := by decide +kernel

theorem cert13_covers : covers 13 cert13 = true := by decide +kernel

theorem cert11_length : cert11.length = 78 := by decide +kernel

theorem cert13_length : cert13.length = 94 := by decide +kernel

/-- **Theorem 5.2 (q = 11)**, easy direction at p = 17. -/
theorem easy_direction_17_11 (n : ℕ) (hn : n ≡ 1 [MOD N11])
    (h17 : ∀ x : ℕ, x ^ 2 % 17 ≠ n % 17) (h11 : n % 11 ≠ 0)
    (hex : ¬ ((n % 17 = 5 ∨ n % 17 = 7) ∧ n % 11 = 1)) :
    ∃ F : Fam, F.Pos ∧ F.Mem n ∧ F.modulus ∣ 17 * 11 * N11 :=
  mem_of_cert (by decide +kernel) (by decide +kernel) cert11_ok cert11_covers n hn h17 h11 hex

/-- **Theorem 5.2 (q = 13)**, easy direction at p = 17. -/
theorem easy_direction_17_13 (n : ℕ) (hn : n ≡ 1 [MOD N13])
    (h17 : ∀ x : ℕ, x ^ 2 % 17 ≠ n % 17) (h13 : n % 13 ≠ 0)
    (hex : ¬ ((n % 17 = 5 ∨ n % 17 = 7) ∧ n % 13 = 1)) :
    ∃ F : Fam, F.Pos ∧ F.Mem n ∧ F.modulus ∣ 17 * 13 * N13 :=
  mem_of_cert (by decide +kernel) (by decide +kernel) cert13_ok cert13_covers n hn h17 h13 hex

end Xi5.LimitCert
