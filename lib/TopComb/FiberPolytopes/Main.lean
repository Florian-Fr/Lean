module

public import TopComb.FiberPolytopes.Cube
public import TopComb.FiberPolytopes.Simplex

/-!
# Fiber polytopes: an overview

Let `P` be a polytope with vertices among the points `p i` and let `π` be a linear map. The fiber
polytope `Σ(P, Q)` for `Q = π(P)` is the set of the mean values of the continuous sections
`γ : Q → P` of `π`. In the results on the faces, on the dimension and on simplices the points
`π (p i)` span the target of `π` as an affine space.

* `TopComb.FiberPolytopes.fiberPolytope`: the definition by sections.
  `TopComb.FiberPolytopes.isPolytope_fiberPolytope`: it is a polytope.
  `TopComb.FiberPolytopes.map_eq_average_of_mem_fiberPolytope`: it lies in the fiber over the mean
  value of the identity of `Q`.
* `TopComb.FiberPolytopes.fiberFaceOrderIso`: **the theorem of Billera and Sturmfels**, the nonempty
  faces of the fiber polytope are the coherent subdivisions of the points `π (p i)`, ordered by
  refinement.
* `TopComb.FiberPolytopes.affineDim_fiberPolytope`: the dimension is `dim P - dim Q`.
* `TopComb.FiberPolytopes.fiberPolytope_simplex`: for a simplex `P` the fiber polytope is the
  secondary polytope up to a positive factor.
* `TopComb.FiberPolytopes.fiberPolytope_cube`: **the monotone path polytope of the cube is a
  permutohedron**.
* `TopComb.FiberPolytopes.monotonePathSimplexOrderIso`: **the monotone path polytope of a simplex is
  a cube**.

The end of this file has the example of the cube of dimension three.
-/

@[expose] public section

open MeasureTheory Set TopComb.Polytopes

namespace TopComb.FiberPolytopes

/-- The monotone path polytope of the cube of dimension three is a polygon. -/
example : Convex.affineDim (permutohedron 3) = 2 ∧ fiberPolytope volume (Icc 0 1) (coordSum 3) =
    (fun x => (3 : ℝ)⁻¹ • (x + fun _ => (1 / 2 : ℝ))) '' permutohedron 3 :=
  ⟨affineDim_permutohedron 3, by simpa using fiberPolytope_cube 3⟩

/-- The path along the edges of the cube that raises the last coordinate first and the first
coordinate last gives a point of the polygon. -/
example : (3 : ℝ)⁻¹ • (permPoint (Equiv.refl (Fin 3)) + fun _ => (1 / 2 : ℝ)) ∈
    fiberPolytope volume (Icc 0 1) (coordSum 3) := by
  rw [fiberPolytope_cube]
  exact ⟨_, permPoint_mem (Equiv.refl _), by simp⟩

end TopComb.FiberPolytopes
