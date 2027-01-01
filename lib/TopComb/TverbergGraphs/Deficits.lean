module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Star
public import TopComb.Combinatorics.Chessboard.Connectivity
public import TopComb.TverbergGraphs.BlockGraphs

/-!
# The deficits of a graph

For a graph `H` and an integer `b ≥ 1` the number `ε_b(H)` is the sum over the connected components
`C` of the numbers `ε_b(C)`. These numbers measure how far the connectivity bounds for the complexes
of partial proper list colorings of `C` with lists of at least `b` colors are below the bound `|C| -
2` (Section 1 of arXiv:2611.41670). The number `ν(ℓ, b) = min {ℓ, b, ⌊(ℓ + b + 1)/3⌋}` of the paper
is `TopComb.Chessboard.connBound ℓ b`.

* `TopComb.TverbergGraphs.rootedDeficit`: the number `ε_b(C, u)`;
* `TopComb.TverbergGraphs.componentDeficit` and `TopComb.TverbergGraphs.graphDeficit`: the numbers
  `ε_b(C)` and `ε_b(H)`;
* `TopComb.TverbergGraphs.componentDeficitOfCard` and `TopComb.TverbergGraphs.graphDeficitOfCard`:
  the numbers `ε_{b,m}(C)` and `ε_{b,m}(H)`. -/

@[expose] public section

noncomputable section

open Finset TopComb.Chessboard
open scoped Classical

namespace TopComb.TverbergGraphs

variable {V : Type*} [Fintype V] (H : SimpleGraph V)

/-- The number `ε_b(C, u) = ∑_{w ∈ C} max {0, 2 deg_H(w) + χ_u(w) - b}` for a connected component
`C` of `H` and a vertex `u`, where `χ_u(w) = 1` if `w = u` or if `w` lies on an induced cycle of
length at least four, and `χ_u(w) = 0` otherwise. -/
def rootedDeficit (b : ℕ) (C : H.ConnectedComponent) (u : V) : ℕ :=
  ∑ w with w ∈ C.supp,
    (2 * (H.neighborSet w).ncard + (if w = u ∨ OnLongInducedCycle H w then 1 else 0) - b)

/-- The component `C` is a complete graph. -/
def IsCompleteComponent (C : H.ConnectedComponent) : Prop := H.induce C.supp = ⊤

/-- The component `C` is a star `K_{1,k}` with `k + 2 ≤ m`. -/
def IsSmallStarComponent (m : ℕ) (C : H.ConnectedComponent) : Prop :=
  ∃ u : C.supp, H.induce C.supp = SimpleGraph.starGraph u ∧ C.supp.ncard + 1 ≤ m

/-- The number `ε_b(C)` of a connected component `C` of `H`: it is `ℓ - ν(ℓ, b)` if `C` is a
complete graph with `ℓ` vertices, otherwise `0` if `C` is a star `K_{1,k}` with `k ≤ b - 2`, and
otherwise the minimum of the numbers `ε_b(C, u)`, `u ∈ C`. -/
def componentDeficit (b : ℕ) (C : H.ConnectedComponent) : ℕ :=
  if IsCompleteComponent H C then C.supp.ncard - connBound C.supp.ncard b
  else if IsSmallStarComponent H b C then 0
  else ⨅ u : C.supp, rootedDeficit H b C u

/-- The number `ε_b(H) = ∑_C ε_b(C)`, where `C` runs over the connected components of `H`. -/
def graphDeficit (b : ℕ) : ℕ := ∑ C : H.ConnectedComponent, componentDeficit H b C

/-- The number `ε_{b,m}(C)` of a connected component `C` of `H`, for lists that are unions of parts
with `b` elements and have at least `m ≥ b` elements: it is the minimum of `ℓ - ν(ℓ, b)` and of the
numbers `ε_m(C, u)`, `u ∈ C`, if `C` is a complete graph with `ℓ` vertices, otherwise `0` if `C` is
a star `K_{1,k}` with `k ≤ m - 2`, and otherwise the minimum of the numbers `ε_m(C, u)`, `u ∈ C`. -/
def componentDeficitOfCard (b m : ℕ) (C : H.ConnectedComponent) : ℕ :=
  if IsCompleteComponent H C then
    min (C.supp.ncard - connBound C.supp.ncard b) (⨅ u : C.supp, rootedDeficit H m C u)
  else if IsSmallStarComponent H m C then 0
  else ⨅ u : C.supp, rootedDeficit H m C u

/-- The number `ε_{b,m}(H) = ∑_C ε_{b,m}(C)`, where `C` runs over the connected components of `H`.
-/
def graphDeficitOfCard (b m : ℕ) : ℕ :=
  ∑ C : H.ConnectedComponent, componentDeficitOfCard H b m C

end TopComb.TverbergGraphs
