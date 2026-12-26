module

public import TopComb.OpenCovers.Connectivity

/-!
# The connectivity version of the nerve theorem for open covers

* `TopComb.OpenCovers.exists_fine_triangulation` (`FineTriangulation.lean`): for an open cover of
  the polyhedron of a finite complex, a subdivision and an assignment of finite sets of indices to
  its faces that reverses inclusions, with a bound for the number of indices.
* `TopComb.OpenCovers.exists_lift_cube` (`Lifting.lean`): maps of cubes to the nerve of a cover lift
  to the space, up to a homotopy and relative to the boundary, if the intersections of `t` sets of
  the cover are `(d - t)`-connected and the dimension of the cube is at most `d`.
* `TopComb.OpenCovers.exists_isNConnected_nerve` (`Connectivity.lean`): under the same condition, an
  open cover of a paracompact Hausdorff space has a `d`-connected map to its nerve.
* `TopComb.OpenCovers.isConnBelow_iff_nerve`: the space is `j`-connected if and only if the nerve
  is, for `j < d`.

## Related files

* `TopComb.Nerve.LevelNSharp`: the homotopy groups of the nerve of an open cover such that the
  intersections of at most `m` sets are contractible.
* `TopComb.ConnectedMaps.NerveTheorem`: the same theorem for covers of a complex by subcomplexes.
* `TopComb.ClosedCovers.Overview`: finite closed covers.
-/
