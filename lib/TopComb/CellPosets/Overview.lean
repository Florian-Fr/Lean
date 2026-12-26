module

public import TopComb.CellPosets.CWPosets
public import TopComb.CellPosets.EmbeddedBalls
public import TopComb.CellPosets.ShellableExamples
public import TopComb.CellPosets.SphericalIntervals

/-!
# Regular CW complexes from posets

This module collects the results on the finite posets that are face posets of regular CW complexes.
The face poset `TopComb.CW.FacePoset X` consists of the closed cells of `X`, ordered by inclusion,
without an empty face.

* `TopComb.CellPosets.BallFamily`: a finite family of embedded closed balls whose open balls are
  disjoint and whose boundaries are covered by balls of smaller dimension gives a regular CW complex
  (`TopComb.CellPosets.BallFamily.cwComplex`, `TopComb.CellPosets.BallFamily.isRegularCW`).
* `TopComb.CellPosets.exists_isRegularCW`: **Björner's theorem.** If the order complexes of the sets
  `{p | p < q}` are spheres, then `Q` is the face poset of a regular CW structure on the realization
  of the order complex of `Q`.
* `TopComb.CellPosets.isCWPoset_iff`: the characterization of the face posets with an added least
  element as the CW posets `TopComb.CellPosets.IsCWPoset`.
* `TopComb.CellPosets.hasSphericalLowerIntervals_facePoset`,
  `TopComb.CellPosets.lowerFrontierHomeomorph`: the face poset of a regular CW complex has spherical
  lower intervals, which are the boundaries of the cells. The complex itself is homeomorphic to the
  order complex of its face poset by `TopComb.CW.FacePoset.realizationHomeomorph`.
* `TopComb.CellPosets.exists_regular_sphere_of_isThinPoset`,
  `TopComb.CellPosets.exists_regular_sphere_of_hasImprovements`: thin shellable posets, for example
  thin posets with an EL-labeling, are face posets of regular CW spheres.

**Example.** The Bruhat order of a Coxeter group is thin, and its intervals are shellable. By
`TopComb.CellPosets.exists_regular_sphere_bruhat` the open interval `(u, v)` with
`ℓ v = ℓ u + d + 2` is the face poset of a regular CW sphere of dimension `d`. For the symmetric
group on three letters and `u = 1`, `v = w₀` there are two elements of length `1` and two of length
`2`, and the complex is the circle with two vertices and two edges.

## References

* A. Björner, *Posets, regular CW complexes and Bruhat order*, European J. Combin. 5 (1984), 7–16.
-/

@[expose] public section
