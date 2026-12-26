module

public import TopComb.FlatStrips.NegativeCurvature
public import TopComb.FlatStrips.ParallelSet

/-!
# Flat strips and parallel lines in CAT(0) spaces: overview

This module imports the theory of parallel lines in CAT(0) spaces. A **line** is an isometric
embedding of `ℝ`. Two lines `γ` and `σ` are parallel if the distance of `γ t` and `σ t` is bounded.

* `exists_flatStrip`: the **flat strip theorem**: two parallel lines bound a convex set isometric to
  a strip `ℝ × [0, w]` in the Euclidean plane.
* `exists_eq_of_bounded`: under a negative upper curvature bound parallel lines coincide.
* `parallelSet γ`: the union of the lines parallel to `γ`. It is convex
  (`isGeodConvex_parallelSet`), closed if the space is complete (`isClosed_parallelSet`), and
  isometric to `ℝ × CrossSection γ` (`parallelSetSplitting`).
* `exists_isometryEquiv_prod_of_parallelSet_eq_univ`: a complete CAT(0) space that is the union of
  the lines parallel to `γ` is isometric to `ℝ × Z`, where `Z` is a complete CAT(0) space.

The example at the end: in the product of `ℝ` and a CAT(0) space `Z` every point is on a line
parallel to `ℝ × {z}`.

The corresponding theorem for lower curvature bounds, which needs one line only, is
`TopComb.SplittingTheorem.exists_isometryEquiv_prod`. The main source is D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry* (2001), Section 9.2.4.
-/

@[expose] public section

open TopComb.SplittingTheorem

namespace TopComb.FlatStrips

/-- **Example**: in a product `ℝ × Z` the lines parallel to `ℝ × {z}` cover the space. -/
theorem parallelSet_prod {Z : Type*} [MetricSpace Z] (z : Z) :
    parallelSet (fun t : ℝ => WithLp.toLp 2 (t, z)) = Set.univ :=
  Set.eq_univ_of_forall fun p => ⟨fun t => WithLp.toLp 2 (t, p.snd), isometry_toLp_mk_right p.snd,
    ⟨dist z p.snd, fun t => ((isometry_toLp_mk_left t).dist_eq z p.snd).le⟩, p.fst, rfl⟩

end TopComb.FlatStrips
