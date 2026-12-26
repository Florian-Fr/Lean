module

public import TopComb.OrientedMatroid.Overview
public import TopComb.PseudosphereArrangements.Classification
public import TopComb.PseudosphereArrangements.Quadrant

/-!
# Arrangements of pseudospheres: overview

This module imports the theory of arrangements of pseudospheres and describes its main results. An
example follows: the arrangement of the coordinate hyperplanes.

## Definitions

* `IsSidedPseudosphere C S P N`: the pair `(C, S)` is homeomorphic to a standard sphere with its
  equator, and `P`, `N` correspond to the closed hemispheres.
* `PseudosphereArrangement I X`: distinct pseudospheres `S i ⊆ X` with their closed sides
  `side i 1`, `side i (-1)`, such that the nonempty intersections are spheres that are cut by the
  other pseudospheres in pseudospheres.
* `PseudosphereArrangement.sign`: the sign vector of a point. `PseudosphereArrangement.ofSign`
  constructs an arrangement from the sign vectors.
* `PseudosphereArrangement.toOrientedMatroid` and `PseudosphereArrangement.toInvolution`: the
  oriented matroid of an arrangement with finite index set, in terms of covectors on `I`, and as a
  set `I × ℤˣ` of closed sides with an involution and circuits.
* `IsArrangement Z σ`: a general form for sign functions `σ` on a subset `Z` of a space, where
  repeated pseudospheres and elements without sides are allowed. It is stable under restriction to a
  flat and to some of the elements.

## Representation theorem

* `PseudosphereArrangement.mem_circuits_iff`: the circuits are the minimal sets `A` of closed sides
  with `A ∩ A* = ∅` that cover the sphere. `PseudosphereArrangement.rank_toInvolution`: the rank of
  an essential arrangement in the sphere of dimension `n` is `n + 1`.
* `exists_pseudosphereArrangement`, `exists_pseudosphereArrangement_iso`: every simple oriented
  matroid of rank `n + 1` comes from an essential arrangement in the unit sphere of `ℝ^{n+1}`.
* `PseudosphereArrangement.equivalent_iff_nonempty_iso`: two arrangements in the sphere of
  dimension `n` are related by a homeomorphism of the sphere if and only if their oriented matroids
  are isomorphic. `PseudosphereArrangement.exists_homeomorph_of_isSignedIso` is the form with labels
  and sides.

## Topology of the cells

* `nonempty_homeomorph_inter_of_isBallPair`: the quadrant theorem for two spheres that cut a sphere
  and each other as in the standard position. The proof uses neither piecewise linear structures nor
  a theorem of Schoenflies.
* `IsArrangement.isBallPair_closedCell`, `IsArrangement.isBallPair_coCell`: the closed cells of an
  arrangement and the complements of the open cells are balls.
* `PseudosphereArrangement.iInter_side_eq_empty_or`: every intersection of closed sides is empty, a
  sphere or a ball.
* `IsArrangement.exists_isSignHomeomorph`: arrangements in spheres of the same dimension with the
  same sign vectors are related by a sign preserving homeomorphism.
-/

public section

open Set

namespace TopComb.PseudosphereArrangements

/-- The arrangement of the coordinate hyperplanes: `n + 1` pseudospheres in the sphere of dimension
`n` such that all nonzero sign vectors occur. -/
example (n : ℕ) : ∃ 𝒜 : PseudosphereArrangement (Fin (n + 1)) (UnitSphere n), 𝒜.IsEssential ∧
    ∀ X : Fin (n + 1) → SignType, X ≠ 0 → ∃ x, 𝒜.sign x = X := by
  obtain ⟨𝒜, h1, h2⟩ := exists_pseudosphereArrangement (OrientedMatroid.coordinate (Fin (n + 1)))
    (by rw [OrientedMatroid.rank_coordinate, Nat.card_fin])
    (fun i => ⟨1, by simp, by simp⟩) (OrientedMatroid.isSimple_coordinate _)
  refine ⟨𝒜, h1, fun X hX => ?_⟩
  have h3 : X ∈ 𝒜.toOrientedMatroid.covectors := by rw [h2]; simp
  exact (𝒜.mem_covectors.1 h3).resolve_left hX

end TopComb.PseudosphereArrangements
