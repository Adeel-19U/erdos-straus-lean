import Xi5.LimitCertSingleData

/-!
# Theorem 5.3 of `notes/limit-set.md`: U₁₁ = U₁₃ = ∅ (Brief 28)

Every n ≡ 1 (mod 13) whose residue mod 11 is a non-residue lies in an Elsholtz–Tao family class
(`Xi5.Fam`, here always of type II2) whose modulus divides 11·13. Every n ≡ 1 (mod 3·11) whose
residue mod 13 is a non-residue lies in a family class whose modulus divides 13·3·11.

Because the class is determined modulo p·N, this is the profinite statement: the point ξ(u), which
is u at p and 1 at every other prime, lies in a family class for every non-residue u at p = 11 or 13.
(Indeed every ξ with ξ ≡ 1 mod N and ξ_p a non-residue does.) So no point ξ(u) with u a non-residue
at 11 or 13 is in X. (For u a square, ξ(u) is a square of a unit, which no family class contains.) The modulus dividing p·N records level 1 at p.

The certificates (`LimitCertSingleData.lean`, 5 and 6 entries) are checked by `decide +kernel`: each
entry's residues, positivity of the parameters, membership of its residue in its class, and that
the class modulus divides p·N; and that every non-residue mod p has an entry.
-/

namespace Xi5.LimitCert

theorem certSingle11_ok : certSingle11.all (Entry1.ok 11 13) = true := by decide +kernel

theorem certSingle11_covers : covers1 11 certSingle11 = true := by decide +kernel

theorem certSingle13_ok : certSingle13.all (Entry1.ok 13 (3 * 11)) = true := by decide +kernel

theorem certSingle13_covers : covers1 13 certSingle13 = true := by decide +kernel

/-- **Theorem 5.3 (p = 11)**: U₁₁ = ∅. Every n ≡ 1 (mod 13) that is a non-residue mod 11 lies in a
family class whose modulus divides 11·13. -/
theorem single_prime_11 (n : ℕ) (hn : n ≡ 1 [MOD 13]) (h11 : ∀ x : ℕ, x ^ 2 % 11 ≠ n % 11) :
    ∃ F : Fam, F.Pos ∧ F.Mem n ∧ F.modulus ∣ 11 * 13 :=
  mem_of_cert1 (by decide) (by decide +kernel) certSingle11_ok certSingle11_covers n hn h11

/-- **Theorem 5.3 (p = 13)**: U₁₃ = ∅. Every n ≡ 1 (mod 3·11) that is a non-residue mod 13 lies in
a family class whose modulus divides 13·3·11. -/
theorem single_prime_13 (n : ℕ) (hn : n ≡ 1 [MOD 3 * 11]) (h13 : ∀ x : ℕ, x ^ 2 % 13 ≠ n % 13) :
    ∃ F : Fam, F.Pos ∧ F.Mem n ∧ F.modulus ∣ 13 * (3 * 11) :=
  mem_of_cert1 (by decide) (by decide +kernel) certSingle13_ok certSingle13_covers n hn h13

end Xi5.LimitCert
