module

public import TopBounds.Attr
public import TopComb.Index.Conn
public import TopComb.Polytope.Connectivity

@[expose] public section

/-!
# Skeleta of polytopes

The `(k+1)`-skeleton of a nonempty polytope is `k`-connected (entry `polytope-skeleton.conn`).
Connectivity is stated with `TopComb.ConnGE X k` (`X` is `k`-connected, for `k : ℤ`) and with
`TopologicalSpace.IsNConnected k` (path-connected, and `π_j = 0` for `1 ≤ j ≤ k`) of the vendored
PaperLib library.
-/

namespace TopBounds.PolytopeSkeleton

open TopComb

/-- **The `(k+1)`-skeleton of a nonempty polytope is `k`-connected.** The polytope is a CW complex
whose cells are its faces, and it is contractible; the inclusion of the `(k+1)`-skeleton of a CW
complex induces injections on `π_j` for `j ≤ k` (A. Hatcher, *Algebraic Topology*,
Corollary 4.12). -/
@[topbounds "polytope-skeleton.conn"]
theorem isNConnected {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : Convex.IsPolytope P) (hne : P.Nonempty) (k : ℕ) :
    TopologicalSpace.IsNConnected k (Polytope.skeleton P (k + 1)) :=
  Polytope.isNConnected_skeleton hP hne k

/-- **The `(k+1)`-skeleton of a nonempty polytope is `k`-connected**, in the form
`conn P^{(k+1)} ≥ k` of `TopComb.ConnGE`. -/
@[topbounds "polytope-skeleton.conn"]
theorem connGE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : Convex.IsPolytope P) (hne : P.Nonempty) (k : ℕ) :
    ConnGE (Polytope.skeleton P (k + 1)) k :=
  connGE_natCast_iff.mpr (isNConnected hP hne k)

end TopBounds.PolytopeSkeleton
