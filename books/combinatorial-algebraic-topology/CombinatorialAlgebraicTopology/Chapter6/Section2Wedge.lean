module

public import Mathlib.Analysis.Normed.Module.Connected
public import TopComb.Homotopy.IntervalAttachment

/-!
# Chapter 6, Section 6.2: Example 6.7 (3) and (4)

D. N. Kozlov, *Combinatorial Algebraic Topology*, p. 91.

The sphere `S²` is `TopComb.Examples.Sphere 2`, the unit sphere of `ℝ³`, and `S¹` is `Circle`. The
glued spaces are quotients of disjoint unions: `AttachedInterval a b` is `S²` with an interval whose
ends are glued to `a` and `b`, `TorusWithDisk` is the torus `S¹ × S¹` with a disk that is glued
along its boundary to the circle `S¹ × {1}`, and `PointWedge x₀ 1` is the wedge of `S²` and `S¹` at
the points `x₀` and `1`.
-/

public section

open TopComb TopComb.Examples
open scoped ContinuousMap

namespace CombinatorialAlgebraicTopology

/-- **Example 6.7 (3)** (p. 91): the space obtained from the sphere `S²` by attaching an interval by
both ends, to arbitrary points `a` and `b`, is homotopy equivalent to the wedge of `S²` and `S¹`. -/
theorem example_6_7_3 (a b x₀ : Sphere 2) :
    Nonempty (AttachedInterval a b ≃ₕ PointWedge x₀ (1 : Circle)) :=
  have : PathConnectedSpace (Sphere 2) := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  ⟨(exists_homotopyEquiv_attachedInterval a b x₀).choose⟩

/-- **Example 6.7 (4)** (p. 91): the space obtained from the torus `S¹ × S¹` by gluing a disk along
its boundary to the generating circle `S¹ × {1}` is homotopy equivalent to the wedge of `S²` and
`S¹`. -/
theorem example_6_7_4 (x₀ : Sphere 2) :
    Nonempty (TorusWithDisk ≃ₕ PointWedge x₀ (1 : Circle)) :=
  nonempty_homotopyEquiv_torusWithDisk x₀

end CombinatorialAlgebraicTopology
