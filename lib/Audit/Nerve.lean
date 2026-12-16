import TopComb.Nerve.Gluing
import TopComb.Nerve.Stable
import TopComb.Nerve.TwoCones
import TopComb.Nerve.Models
import TopComb.Nerve.Wedge
import TopComb.Nerve.Circular.Circle
import TopComb.Nerve.Circular.Suspension
import TopComb.Nerve.Circular.HomotopyType
import TopComb.Nerve.Circular.Clique
import TopComb.Rips.CircleSample
import TopComb.Nerve.FiberLemma
import TopComb.Nerve.NerveLemma
import TopComb.Nerve.OrderComplex
import TopComb.Nerve.NeighborhoodComplex
/-! # Axiom audit of the library: the nerve toolkit

Prints the main results of `TopComb/Nerve/` (the gluing lemma, stable equivalence, the
suspension lemma for two contractible subcomplexes, the fiber lemma, the sphere and wedge models,
the nerve complexes of circular arcs, order complexes of ordinal sums, and the neighbourhood
complex with Lovász's bound) and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/Nerve.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Gluing lemma (Nerve/Gluing.lean).
#check TopComb.Nerve.exists_homotopyEquiv_inclusion_sup

/-- info: 'TopComb.Nerve.exists_homotopyEquiv_inclusion_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_homotopyEquiv_inclusion_sup

#check TopComb.Nerve.polyInclusion

#check TopComb.Nerve.isInclusion_polyInclusion
/-- info: 'TopComb.Nerve.isInclusion_polyInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isInclusion_polyInclusion

-- Removing a vertex with contractible link (Nerve/Gluing.lean).
#check TopComb.Nerve.exists_homotopyEquiv_deletion_of_contractible_link

/-- info: 'TopComb.Nerve.exists_homotopyEquiv_deletion_of_contractible_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_homotopyEquiv_deletion_of_contractible_link

-- Removing a dominated vertex (Nerve/Gluing.lean).
#check TopComb.Nerve.contractibleSpace_of_deletion_dominated

/-- info: 'TopComb.Nerve.contractibleSpace_of_deletion_dominated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.contractibleSpace_of_deletion_dominated

-- A join with a contractible precomplex is contractible (Nerve/Gluing.lean).
#check TopComb.Nerve.contractibleSpace_poly_join

/-- info: 'TopComb.Nerve.contractibleSpace_poly_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.contractibleSpace_poly_join

-- Stable equivalence: the unstable statement, joins, and the stable gluing lemma
-- (Nerve/Stable.lean).
#check TopComb.Nerve.StablyEquiv.nonempty_homotopyEquiv

/-- info: 'TopComb.Nerve.StablyEquiv.nonempty_homotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.StablyEquiv.nonempty_homotopyEquiv

#check TopComb.Nerve.StablyEquiv.join

/-- info: 'TopComb.Nerve.StablyEquiv.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.StablyEquiv.join

-- Stable equivalences survive the simplicial suspension (Nerve/Stable.lean).
#check TopComb.Nerve.StablyEquiv.suspension

/-- info: 'TopComb.Nerve.StablyEquiv.suspension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.StablyEquiv.suspension

#check TopComb.Nerve.stablyEquiv_sup

/-- info: 'TopComb.Nerve.stablyEquiv_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.stablyEquiv_sup

-- Lemma 3.4 of arXiv:1410.4336 (Nerve/TwoCones.lean).
#check TopComb.Nerve.nonempty_homotopyEquiv_suspension_inf

/-- info: 'TopComb.Nerve.nonempty_homotopyEquiv_suspension_inf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.nonempty_homotopyEquiv_suspension_inf

-- Lemma 3.4 of arXiv:1410.4336, stable form (Nerve/TwoCones.lean).
#check TopComb.Nerve.stablyEquiv_suspension_inf

/-- info: 'TopComb.Nerve.stablyEquiv_suspension_inf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.stablyEquiv_suspension_inf

-- The cross-polytope boundary is a sphere (Nerve/Models.lean).
#check TopComb.Nerve.nonempty_homeomorph_crossBoundary

/-- info: 'TopComb.Nerve.nonempty_homeomorph_crossBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.nonempty_homeomorph_crossBoundary

-- N(n, k) ≃ S¹ for 1 ≤ k < n/2 (Nerve/Circular/Circle.lean).
#check TopComb.Nerve.Circular.nonempty_homotopyEquiv_nerveComplex_circle

/-- info: 'TopComb.Nerve.Circular.nonempty_homotopyEquiv_nerveComplex_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Circular.nonempty_homotopyEquiv_nerveComplex_circle

-- N(n, k) ≃ S¹ for 1 ≤ k < n/2, stable form (Nerve/Circular/Circle.lean).
#check TopComb.Nerve.Circular.stablyEquiv_nerveComplex_crossBoundary_two

/-- info: 'TopComb.Nerve.Circular.stablyEquiv_nerveComplex_crossBoundary_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Circular.stablyEquiv_nerveComplex_crossBoundary_two

-- Proposition 3.5 of arXiv:1410.4336, stable form (Nerve/Circular/Suspension.lean).
#check TopComb.Nerve.Circular.stablyEquiv_nerveComplex_suspension_suspension

/-- info: 'TopComb.Nerve.Circular.stablyEquiv_nerveComplex_suspension_suspension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Circular.stablyEquiv_nerveComplex_suspension_suspension

-- Proposition 3.5 of arXiv:1410.4336 (Nerve/Circular/Suspension.lean).
#check TopComb.Nerve.Circular.nonempty_homotopyEquiv_nerveComplex_suspension_suspension

/-- info: 'TopComb.Nerve.Circular.nonempty_homotopyEquiv_nerveComplex_suspension_suspension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Circular.nonempty_homotopyEquiv_nerveComplex_suspension_suspension

-- The regimes k ≥ n - 1 (a simplex) and k = n - 2 (the boundary of a simplex)
-- (Nerve/Circular/Suspension.lean).
#check TopComb.Nerve.Circular.nervePre_eq_simplex

/-- info: 'TopComb.Nerve.Circular.nervePre_eq_simplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Circular.nervePre_eq_simplex

#check TopComb.Nerve.Circular.nervePre_eq_simplexBoundary

/-- info: 'TopComb.Nerve.Circular.nervePre_eq_simplexBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Circular.nervePre_eq_simplexBoundary

-- The regime k = 0: n points (Nerve/Circular/HomotopyType.lean).
#check TopComb.Nerve.Circular.nervePre_zero

/-- info: 'TopComb.Nerve.Circular.nervePre_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Circular.nervePre_zero

-- Theorem 3.6 of arXiv:1410.4336, odd case (Nerve/Circular/HomotopyType.lean).
#check TopComb.Nerve.Circular.nonempty_homotopyEquiv_nerveComplex_odd

/-- info: 'TopComb.Nerve.Circular.nonempty_homotopyEquiv_nerveComplex_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Circular.nonempty_homotopyEquiv_nerveComplex_odd

-- Theorem 3.6 of arXiv:1410.4336, odd case, stable form (Nerve/Circular/HomotopyType.lean).
#check TopComb.Nerve.Circular.stablyEquiv_nerveComplex_odd

/-- info: 'TopComb.Nerve.Circular.stablyEquiv_nerveComplex_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Circular.stablyEquiv_nerveComplex_odd

-- Theorem 3.6 of arXiv:1410.4336, even case, stable form (Nerve/Circular/HomotopyType.lean).
#check TopComb.Nerve.Circular.stablyEquiv_nerveComplex_even

/-- info: 'TopComb.Nerve.Circular.stablyEquiv_nerveComplex_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Circular.stablyEquiv_nerveComplex_even

-- Points joined with a sphere form a wedge of spheres, by Kozlov's theorem (Nerve/Wedge.lean).
#check TopComb.Nerve.nonempty_homotopyEquiv_pointsJoinCross

/-- info: 'TopComb.Nerve.nonempty_homotopyEquiv_pointsJoinCross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.nonempty_homotopyEquiv_pointsJoinCross

-- Theorem 3.6 of arXiv:1410.4336, even case (Nerve/Circular/HomotopyType.lean).
#check TopComb.Nerve.Circular.nonempty_homotopyEquiv_nerveComplex_even

/-- info: 'TopComb.Nerve.Circular.nonempty_homotopyEquiv_nerveComplex_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Circular.nonempty_homotopyEquiv_nerveComplex_even

-- Every k < n lies in a regime of Theorem 3.6 (Nerve/Circular/HomotopyType.lean).
#check TopComb.Nerve.Circular.exists_regime

/-- info: 'TopComb.Nerve.Circular.exists_regime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Circular.exists_regime

-- Theorem 8.5 of arXiv:1410.4336 (Nerve/Circular/Clique.lean).
#check TopComb.Nerve.Circular.exists_homotopyEquiv_modMap

/-- info: 'TopComb.Nerve.Circular.exists_homotopyEquiv_modMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Circular.exists_homotopyEquiv_modMap

-- Theorem 8.5 of arXiv:1410.4336, stable form (Nerve/Circular/Clique.lean).
#check TopComb.Nerve.Circular.stablyEquiv_cliquePre_add

/-- info: 'TopComb.Nerve.Circular.stablyEquiv_cliquePre_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Circular.stablyEquiv_cliquePre_add

-- Theorem 8.5 of arXiv:1410.4336: the map i ↦ i mod n is simplicial, surjective on faces, and
-- the preimage of every face is a cone (Nerve/Circular/Clique.lean).
#check TopComb.Nerve.Circular.modSimplicialMap
#check TopComb.Nerve.Circular.exists_image_modMap_eq

/-- info: 'TopComb.Nerve.Circular.exists_image_modMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Circular.exists_image_modMap_eq

#check TopComb.Nerve.Circular.isCone_fullSub_modMap

/-- info: 'TopComb.Nerve.Circular.isCone_fullSub_modMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Circular.isCone_fullSub_modMap

-- Theorem 8.2 of arXiv:1410.4336, odd case (Nerve/Circular/Clique.lean).
#check TopComb.Nerve.Circular.nonempty_homotopyEquiv_cliqueComplex_odd

/-- info: 'TopComb.Nerve.Circular.nonempty_homotopyEquiv_cliqueComplex_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Circular.nonempty_homotopyEquiv_cliqueComplex_odd

-- Theorem 8.2 of arXiv:1410.4336, even case (Nerve/Circular/Clique.lean).
#check TopComb.Nerve.Circular.nonempty_homotopyEquiv_cliqueComplex_even

/-- info: 'TopComb.Nerve.Circular.nonempty_homotopyEquiv_cliqueComplex_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Circular.nonempty_homotopyEquiv_cliqueComplex_even

-- Theorem 8.2 of arXiv:1410.4336, odd case, stable form (Nerve/Circular/Clique.lean).
#check TopComb.Nerve.Circular.stablyEquiv_cliqueComplex_odd

/-- info: 'TopComb.Nerve.Circular.stablyEquiv_cliqueComplex_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Circular.stablyEquiv_cliqueComplex_odd

-- Theorem 8.2 of arXiv:1410.4336, even case, stable form (Nerve/Circular/Clique.lean).
#check TopComb.Nerve.Circular.stablyEquiv_cliqueComplex_even

/-- info: 'TopComb.Nerve.Circular.stablyEquiv_cliqueComplex_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Circular.stablyEquiv_cliqueComplex_even

-- Points of the circle and their angles (Rips/CircleSample.lean).
#check TopComb.Rips.circlePoint
#check TopComb.Rips.angle_circlePoint

/-- info: 'TopComb.Rips.angle_circlePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.angle_circlePoint

-- Angles between evenly spaced points of the circle (Rips/CircleSample.lean).
#check TopComb.Rips.angle_samplePoint

/-- info: 'TopComb.Rips.angle_samplePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.angle_samplePoint

-- The Vietoris–Rips complex of an evenly spaced circle sample is N̄(N, j) (Rips/CircleSample.lean).
#check TopComb.Rips.vr_circleSample_eq_map

/-- info: 'TopComb.Rips.vr_circleSample_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.vr_circleSample_eq_map

-- Connectivity of the Vietoris–Rips complexes of evenly spaced circle samples (Rips/CircleSample.lean).
#check TopComb.Rips.connectedBelow_vr_circleSample

/-- info: 'TopComb.Rips.connectedBelow_vr_circleSample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.connectedBelow_vr_circleSample

/-! ## The fiber lemma and the nerve lemma

The fiber lemma (posets and simplicial maps, with its stable form) and the nerve lemma for finite
covers by subcomplexes, also of complexes with infinitely many faces, from
`TopComb/Nerve/MappingCylinder.lean`, `TopComb/Nerve/FiberLemma.lean` and
`TopComb/Nerve/NerveLemma.lean`. -/

-- The fiber lemma for finite targets, Theorem 1.1 of arXiv:1005.0538 (Nerve/FiberLemma.lean).
#check TopComb.Nerve.exists_homotopyEquiv_orderComplexMap

/-- info: 'TopComb.Nerve.exists_homotopyEquiv_orderComplexMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_homotopyEquiv_orderComplexMap

-- The simplicial fiber lemma, Theorem 4.2 of arXiv:1005.0538 (Nerve/FiberLemma.lean).
#check TopComb.Nerve.exists_homotopyEquiv_realizationMap_of_contractible_preimage

/-- info: 'TopComb.Nerve.exists_homotopyEquiv_realizationMap_of_contractible_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_homotopyEquiv_realizationMap_of_contractible_preimage

-- The simplicial fiber lemma for precomplexes (Nerve/FiberLemma.lean).
#check TopComb.Nerve.nonempty_homotopyEquiv_of_contractible_preimage

/-- info: 'TopComb.Nerve.nonempty_homotopyEquiv_of_contractible_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.nonempty_homotopyEquiv_of_contractible_preimage

-- The simplicial fiber lemma, stable form (Nerve/FiberLemma.lean).
#check TopComb.Nerve.stablyEquiv_of_contractible_preimage

/-- info: 'TopComb.Nerve.stablyEquiv_of_contractible_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.stablyEquiv_of_contractible_preimage

-- Removing a point of a subposet with contractible link (Nerve/MappingCylinder.lean).
#check TopComb.Nerve.inclusionHomotopyEquiv_fullSub_diff

/-- info: 'TopComb.Nerve.inclusionHomotopyEquiv_fullSub_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.inclusionHomotopyEquiv_fullSub_diff

-- The nerve lemma, Theorem 4.3 of arXiv:1005.0538 (Nerve/NerveLemma.lean).
#check TopComb.Nerve.nonempty_homotopyEquiv_nerve

/-- info: 'TopComb.Nerve.nonempty_homotopyEquiv_nerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.nonempty_homotopyEquiv_nerve

-- The nerve lemma for finite covers of arbitrary precomplexes (Nerve/NerveLemma.lean).
#check TopComb.Nerve.nonempty_homotopyEquiv_nerve_of_finite_cover

/-- info: 'TopComb.Nerve.nonempty_homotopyEquiv_nerve_of_finite_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.nonempty_homotopyEquiv_nerve_of_finite_cover

-- The nerve lemma for realizations (Nerve/NerveLemma.lean).
#check TopComb.Nerve.nonempty_homotopyEquiv_realization_nerve

/-- info: 'TopComb.Nerve.nonempty_homotopyEquiv_realization_nerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.nonempty_homotopyEquiv_realization_nerve

-- The order complex of an ordinal sum is the join (Nerve/OrderComplex.lean).
#check TopComb.Nerve.orderComplex_sumLex

/-- info: 'TopComb.Nerve.orderComplex_sumLex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.orderComplex_sumLex

-- A poset with a greatest element has a contractible order complex (Nerve/OrderComplex.lean).
#check TopComb.Nerve.contractibleSpace_realization_orderComplex_of_forall_le

/-- info: 'TopComb.Nerve.contractibleSpace_realization_orderComplex_of_forall_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.contractibleSpace_realization_orderComplex_of_forall_le

-- A zigzag id ≤ f₁ ≥ f₂ ≤ const makes the order complex contractible (Nerve/OrderComplex.lean).
#check TopComb.Nerve.contractibleSpace_realization_orderComplex_of_zigzag'

/-- info: 'TopComb.Nerve.contractibleSpace_realization_orderComplex_of_zigzag'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.contractibleSpace_realization_orderComplex_of_zigzag'

-- Inverse antitone maps induce inverse maps of realizations (Nerve/OrderComplex.lean).
#check TopComb.Nerve.realizationMap_orderComplexMapOfAntitone_comp

/-- info: 'TopComb.Nerve.realizationMap_orderComplexMapOfAntitone_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.realizationMap_orderComplexMapOfAntitone_comp

-- The coordinate model of a reflexive flag complex is its realization
-- (Nerve/NeighborhoodComplex.lean).
#check TopComb.FlagComplex.pointsHomeomorph

/-- info: 'TopComb.FlagComplex.pointsHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagComplex.pointsHomeomorph

-- If N(G) is (m - 1)-connected, then B₀(G) is m-connected (Nerve/NeighborhoodComplex.lean).
#check TopComb.NeighborhoodComplex.connGE_points

/-- info: 'TopComb.NeighborhoodComplex.connGE_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeighborhoodComplex.connGE_points

-- Lovász's bound χ(G) ≥ conn N(G) + 3 (Nerve/NeighborhoodComplex.lean).
#check TopComb.NeighborhoodComplex.natCast_le_chromaticNumber

/-- info: 'TopComb.NeighborhoodComplex.natCast_le_chromaticNumber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeighborhoodComplex.natCast_le_chromaticNumber

-- N(KG(n, k)) is (n - 2k - 1)-connected (Nerve/NeighborhoodComplex.lean).
#check TopComb.NeighborhoodComplex.connGE_kneser

/-- info: 'TopComb.NeighborhoodComplex.connGE_kneser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeighborhoodComplex.connGE_kneser

-- Kneser's conjecture χ(KG(n, k)) ≥ n - 2k + 2 (Nerve/NeighborhoodComplex.lean).
#check TopComb.NeighborhoodComplex.chromaticNumber_kneser_ge

/-- info: 'TopComb.NeighborhoodComplex.chromaticNumber_kneser_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeighborhoodComplex.chromaticNumber_kneser_ge
