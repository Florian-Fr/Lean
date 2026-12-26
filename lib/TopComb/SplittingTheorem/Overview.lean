module

public import TopComb.SplittingTheorem.EuclideanFactors
public import TopComb.SplittingTheorem.LineAngles
public import TopComb.SplittingTheorem.PlaneLines

/-!
# The splitting theorem for spaces of nonnegative curvature: overview

`X` is a complete geodesic space of nonnegative curvature in the sense of Alexandrov
(`TauCeti.IsCBBZeroSpace`: the comparison with Euclidean triangles holds in the large). A line is an
isometric embedding `γ : ℝ → X`. Local compactness is not assumed, except where `ProperSpace X` is
written.

* `exists_isometryEquiv_prod`: if `X` contains a line, then `X` is isometric to `ℝ × Y` with the
  Euclidean product metric, and `Y` is a space of the same kind. `splitting` is the isometry for a
  given line, and `Slice γ` the factor.
* `exists_isometryEquiv_euclidean_prod`: an isometric copy of a finite-dimensional Euclidean space
  splits off; `exists_isometryEquiv_prod_without_lines`: a proper space is isometric to `ℝⁿ × Y`,
  where `Y` contains no line.
* `dist_line_sq`: `d(p, γ t)² = (t - b)² + h²`; `dist_eq_lineMap`, `hasAngle_of_line`: triangles
  with a side on a line are Euclidean triangles.
* `ParallelLines`, `ParallelLines.range_eq`, `ParallelLines.trans`, `exists_parallelLines`: parallel
  lines; `parallelLines_iff_plane`: comparison with lines in the plane.
* `dense_exists_line`: gradient lines of functions of slope one.

The example at the end computes the splitting of a Euclidean space along the line through a unit
vector `u`: the parameter of the nearest point to `v` is the inner product of `u` and `v`, and the
factor `Y` is the hyperplane orthogonal to `u`.

The theorem is Theorem 10.5.1 in D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*
(2001); it is due to V. Toponogov for Riemannian manifolds and to A. D. Milka in general.
-/

@[expose] public section

namespace TopComb.SplittingTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The line through the origin in the direction of the unit vector `u`. -/
theorem isometry_smul_unit {u : E} (hu : ‖u‖ = 1) : Isometry fun t : ℝ => t • u :=
  Isometry.of_dist_eq fun s t => by rw [dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one]; rfl

/-- **Example**: in a Euclidean space the parameter of the nearest point on the line `ℝ u` is the
inner product with `u`. -/
theorem footParam_smul_unit {u : E} (hu : ‖u‖ = 1) (v : E) :
    footParam (fun t : ℝ => t • u) v = inner ℝ u v :=
  footParam_eq (c := ‖v‖ ^ 2 - inner ℝ u v ^ 2) fun t => by
    rw [dist_eq_norm, norm_sub_sq_real, norm_smul, hu, real_inner_smul_right, real_inner_comm,
      Real.norm_eq_abs, mul_one, sq_abs]
    ring

/-- **Example**: a complete Euclidean space `E` is the product of the line `ℝ u` and the hyperplane
of the vectors orthogonal to `u`. -/
theorem nonempty_isometryEquiv_orthogonal [CompleteSpace E] {u : E} (hu : ‖u‖ = 1) :
    Nonempty (WithLp 2 (ℝ × {v : E // inner ℝ u v = 0}) ≃ᵢ E) := by
  have h : {v : E | inner ℝ u v = 0} = {v : E | footParam (fun t : ℝ => t • u) v = 0} := by
    ext v
    simp only [Set.mem_ofPred_eq, footParam_smul_unit hu]
  change Nonempty (WithLp 2 (ℝ × ↥{v : E | inner ℝ u v = 0}) ≃ᵢ E)
  rw [h]
  exact ⟨splitting (isometry_smul_unit hu)⟩

end TopComb.SplittingTheorem
