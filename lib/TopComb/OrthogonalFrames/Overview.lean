module

public import TopComb.OrthogonalFrames.CircumscribedCube

/-!
# Orthogonal frames with equal values

* `TopComb.OrthogonalFrames.exists_orthonormal_eq` (`Spheres.lean`): for each continuous function
  `f : S^n → ℝ` there are `n + 1` pairwise orthogonal points of `S^n` at which `f` has the same
  value (S. Kakutani for `n = 2`; H. Yamabe and Z. Yujobô).
* `TopComb.OrthogonalFrames.exists_orthogonal_diameters`: for `d ≥ 1` and each continuous map
  `f : S^{dn} → ℝ^d` there are `n` pairwise orthogonal diameters whose `2 n` endpoints have the same
  image (C.-T. Yang).
* `TopComb.OrthogonalFrames.exists_circumscribed_cube` (`CircumscribedCube.lean`): each nonempty
  compact subset of an inner product space of finite dimension lies in a cube each of whose facets
  contains a point of the set.
* `TopComb.Z2.HeightGE.exists_orthonormal_eq`, `TopComb.Z2.HeightGE.exists_orthonormal_orbits`
  (`EqualValues.lean`): the first two statements for a compact free `ℤ/2`-space `X` in place of the
  sphere. The hypothesis is that a power of the first Stiefel–Whitney class of `X → X/±` is not
  zero.

There is no condition on `n`, such as being a prime power. The proofs use the involution of `X`, and
not the action of a symmetric group on frames. They are by induction on the number of points, with
the cohomology of open pieces (`Cuts.lean`) and of path components (`PathComponents.lean`).
-/
