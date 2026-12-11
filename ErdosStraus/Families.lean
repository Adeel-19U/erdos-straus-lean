module

public import ErdosStraus.Subclasses

@[expose] public section

/-!
# Elsholtz and Tao's polynomial families

Elsholtz and Tao (J. Aust. Math. Soc. 94 (2013), Prop. 1.9) list seven families of residue
classes that are solvable by polynomials. Each is given by three parameters and a congruence for
n; on such a class one obtains x, y, z as polynomials in k, where n = M·k + r. One family
(II1: e ∣ a + b, n ≡ −e mod 4ab) is a Type II congruence test (`okW`); the other six are built
here by `famOfTag`:

| kind | family | parameters | construction (n = M·k + r) | type |
|---|---|---|---|---|
| 5  | I1  | a, d, f | c = (n + f)/(4ad), b = (na + c)/f | I |
| 6  | I2  | a, c, f | d = (n + f)/(4ac), b = (na + c)/f | I |
| 7  | I3  | c, d, f | a = (n + f)/(4cd), b = ((n² + 4c²d)/f + n)/(4cd) | I |
| 8  | I4  | a, b, e | c = (a + b)/e, d = (ne + 1)/(4ab) | I |
| 9  | II2 | a, d, f | c = (f + 1)/(4ad), b = (nc + a)/f | II |
| 10 | II3 | a, d, e | c = m = (n + 4a²d + e)/(4ade), b = e·m − a | II |

Type I gives 4/n = 1/(abdn) + 1/(acd) + 1/(bcd) when n(a + b) + c = 4abcd, and Type II gives
4/n = 1/(abd) + 1/(acdn) + 1/(bcdn) when nc + a + b = 4abcd (`Congruence.lean`).

Each division must be exact as a polynomial in k (`Poly.divC` checks every coefficient), and the
result is checked by `famOK`, which verifies 4xyz = n(yz + xz + xy) as an identity of polynomials
(`Poly.lean`). So nothing about the construction needs to be trusted: a wrong parameter simply
makes the check fail.
-/

namespace Poly

/-- Exact division of every coefficient by `c`, if possible. -/
def divC (p : Poly) (c : Nat) : Option Poly :=
  if 0 < c ∧ p.all (· % c == 0) then some (p.map (· / c)) else none

/-- Subtract `a` from the constant term, if it stays positive. -/
def subC : Poly → Nat → Option Poly
  | c :: p, a => if a < c then some ((c - a) :: p) else none
  | [], _ => none

end Poly

open Poly in
/-- The polynomials x, y, z of an Elsholtz–Tao family (kind, p, q, s) for n = M·k + r. -/
def famOfTag (M r : Nat) (w : Wit) : Option (Poly × Poly × Poly) :=
  let n : Poly := [r, M]
  let typeI (A B C D : Poly) := some (mul (mul (mul A B) D) n, mul (mul A C) D, mul (mul B C) D)
  let typeII (A B C D : Poly) := some (mul (mul A B) D, mul (mul (mul A C) D) n, mul (mul (mul B C) D) n)
  let (k, p, q, s) := w
  if k = 5 then        -- I1 (a, d, f)
    do let C ← divC (add n [s]) (4 * p * q); let B ← divC (add (smul p n) C) s; typeI [p] B C [q]
  else if k = 6 then   -- I2 (a, c, f)
    do let D ← divC (add n [s]) (4 * p * q); let B ← divC (add (smul p n) [q]) s; typeI [p] B [q] D
  else if k = 7 then   -- I3 (c, d, f)
    do let A ← divC (add n [s]) (4 * p * q)
       let V ← divC (add (mul n n) [4 * p * p * q]) s
       let B ← divC (add V n) (4 * p * q)
       typeI A B [p] [q]
  else if k = 8 then   -- I4 (a, b, e)
    do let C ← divC [p + q] s; let D ← divC (add (smul s n) [1]) (4 * p * q); typeI [p] [q] C D
  else if k = 9 then   -- II2 (a, d, f)
    do let C ← divC [s + 1] (4 * p * q); let B ← divC (add (mul n C) [p]) s; typeII [p] B C [q]
  else if k = 10 then  -- II3 (a, d, e)
    do let m ← divC (add n [4 * p * p * q + s]) (4 * p * q * s); let B ← subC (smul s m) p
       typeII [p] B m [q]
  else none

/-- A family tag that passes `famOK` proves `ES n` for every n in its class. -/
theorem famOfTag_sound {M r n : Nat} {w : Wit} {x y z : Poly}
    (_h : famOfTag M r w = some (x, y, z)) (hok : famOK M r x y z = true) (hn : n % M = r) :
    ES n := by
  have := famOK_sound hok (n / M)
  rwa [← hn, Nat.div_add_mod] at this
