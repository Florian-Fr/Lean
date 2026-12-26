module

public import TopComb.HomologyInference.Examples
public import TopComb.HomologyInference.RandomSample
public import TopComb.HomologyInference.TwoScales

/-!
# Homology inference: the topology of a set from a sample

Let `X ⊆ ℝᵈ` be a set of reach at least `τ` (`TopComb.HasReachAtLeast`): every point of distance
less than `τ` from `X` has a unique nearest point in `X`. Examples are closed convex sets, the
sphere of radius `τ` (`TopComb.HomologyInference.hasReachAtLeast_sphere`), and compact submanifolds
of class `C²`. The library computes the homotopy type and the homology of `X` from a set `S` of
points on `X` or near `X`. In the following `ε` is a number such that every point of `X` has
distance at most `ε` from `S`, and `η` a number such that every point of `S` has distance at most
`η` from `X`.

**Unions of balls.** If `ε + √2 η ≤ (√2 - 1) τ`, then the union of the open balls of radius
`(τ - η) / √2` about the points of `S` deformation retracts to `X`
(`TopComb.HomologyInference.deformsOnto_thickening_sample_of_le`). For a submanifold and `η = 0` the
condition `ε ≤ (2 - √2) τ` and the radius `√(4 √2 - 5) τ` suffice
(`TopComb.HomologyInference.deformsOnto_thickening_range`). The theorem of Niyogi, Smale and
Weinberger with a free radius `r` and an `r / 2`-dense sample is
`TopComb.HomologyInference.deformsOnto_thickening_of_subset_of_lt_sqrt`.

**Simplicial complexes.**
* The Čech complex of `S`, the nerve of the balls, is homotopy equivalent to the union of the balls,
  so to `X` (`TopComb.HomologyInference.nonempty_homotopyEquiv_nerve_ball_sample`).
* The nerve of the sets `ball s r ∩ X` is homotopy equivalent to `X` for all covering balls of
  radius `r ≤ τ` (`TopComb.HomologyInference.nonempty_homotopyEquiv_nerve_ball_inter`).
* The alpha complex is a subcomplex of the Čech complex and of the Delaunay complex, and it is
  homotopy equivalent to the union of the balls
  (`TopComb.HomologyInference.nonempty_homotopyEquiv_iUnion_closedBall_alphaFiltration`,
  `TopComb.HomologyInference.mem_delaunayComplex_iff_subset_cell`).

**Random samples.** `TopComb.HomologyInference.one_sub_le_measureReal_deformsOnto`: the number of
independent random points after which the union of balls deformation retracts to `X` with
probability at least `1 - δ`, for a measure with a lower bound for the measure of the balls about
the points of `X`.

**Persistent homology.**
* `TopComb.HomologyInference.persistentNerveIso`: the persistent nerve theorem for convex covers.
* `TopComb.HomologyInference.offsetCechIso`, `TopComb.HomologyInference.offsetAlphaIso`: the
  persistent homology of the offsets of a finite set is the persistent homology of the Čech
  filtration and of the alpha filtration.
* `TopComb.HomologyInference.bottleneckDist_infDist_ambientCech_le`: the barcodes of the offsets of
  a set and of the Čech filtration of a sample differ by at most the Hausdorff distance.

**Two scales.** The homology of `X` is the image of the homology of the Čech complex at a scale
`a ≥ ε` in the homology at a scale `b ≥ a + ε + η` with `b + η < τ`
(`TopComb.HomologyInference.exists_epi_mono_cech`). With Jung's theorem there is such a statement
for Vietoris–Rips complexes (`TopComb.HomologyInference.exists_epi_mono_rips`).

**Use.** To apply the theorems to a given set one has to know a lower bound `τ` for the reach and
the numbers `ε` and `η`. `TopComb.HomologyInference.Examples` does this for the unit sphere: for a
finite set `S` of its points with `ε ≤ 2 / 5` the Čech complex and the alpha complex at the scale `1
/ √2` have the homotopy type of the sphere.
-/
