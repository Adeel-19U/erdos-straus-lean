import Erdos7.SlabRange

/-!
# Splitting the range search `go3` into separately checked pieces (Brief 150)

`slabRange slabLeaves 4583103525` (29,130 calls of `go3`) is too large for one `decide +kernel` call on 8 GB
(Brief 144). These two one-step unfolding lemmas let the search tree be cut into subtrees: each subtree is a
separate `decide +kernel` theorem (generated files `SlabRangeP*.lean`), and the nodes above the cut are glued by hand
with `go3_step` (a prime `p` with `m · p^s < N`: the leaf test, the child and the next power) and `go3_skip` (a prime
`p` with `m · p^s ≥ N`: move on to `p + 2`).
-/

namespace Erdos7

/-- One step of `go3` at a prime `p` with `m · p^s < N`: if the leaf test passes and the child call (`m · p^s`,
next prime `p + 2`) and the next call (`p^(s+1)`) are `true`, so is the call. -/
theorem go3_step {L : List ℕ} {f N : ℕ} {fs : List (ℕ × ℕ)} {B C D m p s pk : ℕ}
    (hp : primeB p = true) (hN : ¬ N ≤ m * pk)
    (hleaf : (decide (C * (pk - 1 + ((p - 2) * pk + 1)) <
              2 * (B * ((p - 2) * pk + 1)) + (D * ((p - 2) * pk + 1) + (pk - 1) * B)) ||
            gCheck (m * pk) ((p, s) :: fs).reverse || L.contains (m * pk)) = true)
    (hc : go3 L f N ((p, s) :: fs) (B * ((p - 2) * pk + 1)) (C * (pk - 1 + ((p - 2) * pk + 1)))
              (D * ((p - 2) * pk + 1) + (pk - 1) * B) (m * pk) (p + 2) 1 (p + 2) = true)
    (hn : go3 L f N fs B C D m p (s + 1) (pk * p) = true) :
    go3 L (f + 1) N fs B C D m p s pk = true := by
  simp only [go3, hp, ite_true, hN, ite_false, hleaf, hc, hn, Bool.and_self, Bool.or_true]

/-- One step of `go3` at a prime `p` with `m · p^s ≥ N`: the call is the call at `p + 2`. -/
theorem go3_skip {L : List ℕ} {f N : ℕ} {fs : List (ℕ × ℕ)} {B C D m p s pk : ℕ}
    (hp : primeB p = true) (hN : N ≤ m * pk)
    (h : go3 L f N fs B C D m (p + 2) 1 (p + 2) = true) :
    go3 L (f + 1) N fs B C D m p s pk = true := by
  simp only [go3, hp, ite_true, hN, h, Bool.or_true]

end Erdos7
