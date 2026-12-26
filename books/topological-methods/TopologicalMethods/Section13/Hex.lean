module

public import TopComb.BorsukUlamForms.Hex
public import TopologicalMethods.Section13.Brouwer

/-!
# Section 13: the game of Hex and Brouwer's theorem

A. Björner, *Topological methods*, p. 1863.

The text refers to D. Gale (1979) for the game with `d` players on a board of dimension `d`. The
board is the set of the points with coordinates in `{0, …, k}`. Two points are adjacent if one of
them arises from the other by adding `0` or `1` to every coordinate. The players mark points, and
the player with the number `i` wants to connect the side `z_i = 0` with the side `z_i = k` by a path
of adjacent points with the own mark. A draw is a completely marked board without such a path. For
`d = 2` this is the usual game.
-/

public section

open Metric TopComb.BorsukUlamForms

namespace TopologicalMethods

/-- A draw is impossible in the game of Hex of dimension `d` (p. 1863): on the board of every side
length `k`, for every marking of all points by the `d` players, some player `i` has a path of
adjacent points with the own mark from the side `z_i = 0` to the side `z_i = k`. -/
@[expose] def NoDrawInHex (d : ℕ) : Prop :=
  ∀ (k : ℕ) (L : HexBoard d k → Fin d), ∃ i, HexWins L i

/-- **Section 13, the equivalence of Hex and Brouwer's theorem** (Gale 1979, p. 1863), for every
`d ≥ 0`: a draw is impossible in the game of Hex of dimension `d` if and only if every map of the
ball `Bᵈ` to itself has a fixed point. Both implications are proved without the use of either
theorem. -/
theorem section_13_hex_iff_brouwer (d : ℕ) :
    NoDrawInHex d ↔ ∀ f : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, Continuous f → ∃ x, f x = x :=
  (hex_iff_brouwer d).symm

/-- **Section 13, Hex has no draw** (Gale 1979, p. 1863), as a consequence of Theorem 13.1 (i). -/
theorem section_13_hex (d : ℕ) : NoDrawInHex d :=
  (section_13_hex_iff_brouwer d).2 fun _ hf => theorem_13_1_i hf

end TopologicalMethods
