module

public import TopComb.MetricThickening.Circle.BoundaryRep
public import ThickeningsOrbitopes.Corollary12
public import ThickeningsOrbitopes.BorsukUlam
public import Batteries.Tactic.Alias

@[expose] public section

/-!
# Boundary points of `B_2` and `B_4` as laws on the circle

Section 5 of arXiv:1907.06276 defines the map `ι : ∂B_{2k} → VR^m(S¹; r)` by
`ι(Σ λ_i sm_{2k}(t_i)) = Σ λ_i δ_{t_i}` for a convex combination with all `λ_i > 0` over the
vertices of a face; it is well defined by Corollary 12. For `k ∈ {1, 2}` this file proves the facts
behind that definition, for finitely supported probability laws `μ` on the geodesic circle
(`TopComb.FiniteProbability (GeoSphere 1)`) and the point `Σ_y μ(y) sm_{2k}(y)` of `B_{2k}`:

* every boundary point `x` of `B_{2k}` is `Σ_y μ(y) sm_{2k}(y)` for exactly one law `μ`
  (`exists_unique_rep_of_mem_frontier`, `exists_unique_rep_of_mem_frontier_two`,
  `exists_unique_rep_of_mem_frontier_one`);
* the support of such a law has diameter at most `2π(k − 1)/(2k − 1)` on the circle, that is,
  `2π/3` for `k = 2` (`dist_le_of_mem_support_rep`, `dist_le_of_mem_support_rep_two`), and it is
  a single point for `k = 1` (`rep_eq_dirac_of_mem_frontier_one`);
* its support lies in the vertex set of a proper face, whose moment points are affinely
  independent (`exists_face_vertices_of_mem_frontier`).

Uniqueness holds among all finitely supported probability laws, not only among those supported on
a face: if `x` is a boundary point, a supporting raked polynomial is maximal at every point of the
support of any law representing `x`.

The proofs are in the library module `TopComb.MetricThickening.Circle.BoundaryRep` (namespace
`TopComb.CircleThickening`); the names here are aliases of the library names.
-/

noncomputable section

namespace ThickeningsOrbitopes

@[inherit_doc TopComb.CircleThickening.circlePoint_congr_angle]
alias circlePoint_congr_angle := TopComb.CircleThickening.circlePoint_congr_angle

@[inherit_doc TopComb.CircleThickening.inner_eq_of_mem_support]
alias inner_eq_of_mem_support := TopComb.CircleThickening.inner_eq_of_mem_support

@[inherit_doc TopComb.CircleThickening.AffineIndepOn.eq_zero_of_finset_sum]
alias AffineIndepOn.eq_zero_of_finset_sum :=
  TopComb.CircleThickening.AffineIndepOn.eq_zero_of_finset_sum

@[inherit_doc TopComb.CircleThickening.exists_face_vertices_of_mem_frontier]
alias exists_face_vertices_of_mem_frontier :=
  TopComb.CircleThickening.exists_face_vertices_of_mem_frontier

@[inherit_doc TopComb.CircleThickening.exists_unique_rep_of_mem_frontier]
alias exists_unique_rep_of_mem_frontier :=
  TopComb.CircleThickening.exists_unique_rep_of_mem_frontier

@[inherit_doc TopComb.CircleThickening.dist_le_of_mem_support_rep]
alias dist_le_of_mem_support_rep := TopComb.CircleThickening.dist_le_of_mem_support_rep

@[inherit_doc TopComb.CircleThickening.exists_unique_rep_of_mem_frontier_two]
alias exists_unique_rep_of_mem_frontier_two :=
  TopComb.CircleThickening.exists_unique_rep_of_mem_frontier_two

@[inherit_doc TopComb.CircleThickening.dist_le_of_mem_support_rep_two]
alias dist_le_of_mem_support_rep_two := TopComb.CircleThickening.dist_le_of_mem_support_rep_two

@[inherit_doc TopComb.CircleThickening.exists_unique_rep_of_mem_frontier_one]
alias exists_unique_rep_of_mem_frontier_one :=
  TopComb.CircleThickening.exists_unique_rep_of_mem_frontier_one

@[inherit_doc TopComb.CircleThickening.rep_eq_dirac_of_mem_frontier_one]
alias rep_eq_dirac_of_mem_frontier_one := TopComb.CircleThickening.rep_eq_dirac_of_mem_frontier_one

end ThickeningsOrbitopes
