import TopComb.Kneser.Greedy
import TopComb.Kneser.Sarkaria
import TopComb.Kneser.Hypergraph
import TopComb.Kneser.AlmostBounds
import TopComb.Kneser.StableBounds
import TopComb.Kneser.StableProduct
import TopComb.Kneser.CompleteBox
import TopComb.Kneser.SphereTransfer
import TopComb.Tverberg.HellMatching
import TopComb.Kneser.ThreeStable
import TopComb.Kneser.KrizWidth
import TopComb.Kneser.StableConjecture
import TopComb.Kneser.SchrijverCritical
import TopComb.Kneser.SphereKneser

/-!
# Kneser hypergraphs and generalized Sarkaria: statement and axiom audit

The main library statements from arXiv:1607.01003, arXiv:1710.09434, arXiv:1712.03456 and
arXiv:2310.17065 depend only on the axioms listed in the guards. Those from arXiv:1710.09434 and
arXiv:1712.03456 cover ordinary and topological colorability defects, stable and transversal
families, matching, path and graph constraints (Hell, Engström), box complexes, and sphere maps
from deleted joins; those from arXiv:2310.17065 cover Sarkaria's linear Borsuk–Ulam theorem and
deleted-join maps with an abstract constraint.
-/

#check TopComb.NoDisjointFamily

#check TopComb.FamilyColorable

#check TopComb.familyChromatic

#check TopComb.kneserGraph

#check TopComb.Cx.minNonfaces

#check TopComb.KGColorable

#check TopComb.Cx.avoid

#check TopComb.Cx.ofMissing

#check TopComb.TverbergCx

#check TopComb.CxUnavoidable

#check TopComb.CxUnavoidable.tvUnavoidable

/--
info: 'TopComb.CxUnavoidable.tvUnavoidable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CxUnavoidable.tvUnavoidable

#check TopComb.familyColorable_iff_cover

/--
info: 'TopComb.familyColorable_iff_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyColorable_iff_cover

#check TopComb.noDisjointFamily_two_iff

/--
info: 'TopComb.noDisjointFamily_two_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.noDisjointFamily_two_iff

#check TopComb.familyColorable_minimals

/--
info: 'TopComb.familyColorable_minimals' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyColorable_minimals

#check TopComb.familyChromatic_minimals

/--
info: 'TopComb.familyChromatic_minimals' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyChromatic_minimals

#check TopComb.familyColorable_two_iff

/--
info: 'TopComb.familyColorable_two_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyColorable_two_iff

#check TopComb.exists_familyColorable

/--
info: 'TopComb.exists_familyColorable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_familyColorable

#check TopComb.familyColorable_familyChromatic

/--
info: 'TopComb.familyColorable_familyChromatic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyColorable_familyChromatic

#check TopComb.familyChromatic_le_iff

/--
info: 'TopComb.familyChromatic_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyChromatic_le_iff

#check TopComb.lt_familyChromatic_iff

/--
info: 'TopComb.lt_familyChromatic_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lt_familyChromatic_iff

#check TopComb.Cx.exists_minNonfaces_subset

/--
info: 'TopComb.Cx.exists_minNonfaces_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cx.exists_minNonfaces_subset

#check TopComb.Cx.avoid_minNonfaces

/--
info: 'TopComb.Cx.avoid_minNonfaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cx.avoid_minNonfaces

#check TopComb.Cx.ofMissing_nonfaces

/--
info: 'TopComb.Cx.ofMissing_nonfaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cx.ofMissing_nonfaces

#check TopComb.Cx.minNonfaces_ofMissing

/--
info: 'TopComb.Cx.minNonfaces_ofMissing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cx.minNonfaces_ofMissing

#check TopComb.Cx.minNonfaces_skel

/--
info: 'TopComb.Cx.minNonfaces_skel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cx.minNonfaces_skel

#check TopComb.tverbergCx_full_iff

/--
info: 'TopComb.tverbergCx_full_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tverbergCx_full_iff

#check TopComb.Cx.exists_zero_constraint

/--
info: 'TopComb.Cx.exists_zero_constraint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cx.exists_zero_constraint

#check TopComb.exists_unavoidableConstraint

/--
info: 'TopComb.exists_unavoidableConstraint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_unavoidableConstraint

#check TopComb.exists_tverberg_of_unavoidable

/--
info: 'TopComb.exists_tverberg_of_unavoidable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_tverberg_of_unavoidable

#check TopComb.Cx.unavoidable_avoid

/--
info: 'TopComb.Cx.unavoidable_avoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cx.unavoidable_avoid

#check TopComb.Cx.interAll_avoid

/--
info: 'TopComb.Cx.interAll_avoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cx.interAll_avoid

#check TopComb.exists_unavoidable_of_kgColorable

/--
info: 'TopComb.exists_unavoidable_of_kgColorable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_unavoidable_of_kgColorable

#check TopComb.exists_kgConstraint

/--
info: 'TopComb.exists_kgConstraint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_kgConstraint

#check TopComb.exists_tverberg_of_kgColorable

/--
info: 'TopComb.exists_tverberg_of_kgColorable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_tverberg_of_kgColorable

#check TopComb.sarkaria

/--
info: 'TopComb.sarkaria' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sarkaria

#check TopComb.exists_tverberg_of_kgColorable_simplex

/--
info: 'TopComb.exists_tverberg_of_kgColorable_simplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_tverberg_of_kgColorable_simplex

#check TopComb.not_kgColorable_of_noCoincidence

/--
info: 'TopComb.not_kgColorable_of_noCoincidence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_kgColorable_of_noCoincidence

#check TopComb.le_familyChromatic_of_noCoincidence

/--
info: 'TopComb.le_familyChromatic_of_noCoincidence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_familyChromatic_of_noCoincidence

#check TopComb.noDisjointFamily_of_card_le

/--
info: 'TopComb.noDisjointFamily_of_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.noDisjointFamily_of_card_le

#check TopComb.noDisjointFamily_card

/--
info: 'TopComb.noDisjointFamily_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.noDisjointFamily_card

#check TopComb.familyColorable_one_of_card_le

/--
info: 'TopComb.familyColorable_one_of_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyColorable_one_of_card_le

#check TopComb.familyColorable_of_meets_initial

/--
info: 'TopComb.familyColorable_of_meets_initial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyColorable_of_meets_initial

#check TopComb.familyColorable_minNonfaces_of_tail_face

/--
info: 'TopComb.familyColorable_minNonfaces_of_tail_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyColorable_minNonfaces_of_tail_face

#check TopComb.familyColorable_minNonfaces_of_tail_face_div

/--
info: 'TopComb.familyColorable_minNonfaces_of_tail_face_div' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyColorable_minNonfaces_of_tail_face_div

#check TopComb.familyChromatic_minNonfaces_le_of_tail_face_div

/--
info: 'TopComb.familyChromatic_minNonfaces_le_of_tail_face_div' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyChromatic_minNonfaces_le_of_tail_face_div

#check TopComb.familyColorable_of_meets_finset

/--
info: 'TopComb.familyColorable_of_meets_finset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyColorable_of_meets_finset

#check TopComb.familyColorable_minNonfaces_of_face

/--
info: 'TopComb.familyColorable_minNonfaces_of_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyColorable_minNonfaces_of_face

#check TopComb.familyColorable_minNonfaces_of_large_face_div

/--
info: 'TopComb.familyColorable_minNonfaces_of_large_face_div' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyColorable_minNonfaces_of_large_face_div

#check TopComb.familyChromatic_minNonfaces_le_of_large_face_div

/--
info: 'TopComb.familyChromatic_minNonfaces_le_of_large_face_div' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyChromatic_minNonfaces_le_of_large_face_div

#check TopComb.exists_noCoincidence_skeleton

/--
info: 'TopComb.exists_noCoincidence_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_noCoincidence_skeleton

#check TopComb.not_familyColorable_kneserHypergraph

/--
info: 'TopComb.not_familyColorable_kneserHypergraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_familyColorable_kneserHypergraph

#check TopComb.le_familyChromatic_kneserHypergraph

/--
info: 'TopComb.le_familyChromatic_kneserHypergraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_familyChromatic_kneserHypergraph

/-! ## Stable Kneser hypergraphs (arXiv:1710.09434, arXiv:1712.03456) -/

#check TopComb.kSets

#check TopComb.IsStable

#check TopComb.IsAlmostStable

#check TopComb.IsTransversal

#check TopComb.liftFamily

#check TopComb.TcdWitness

#check TopComb.AvoidingTupleOn

#check TopComb.maxAvoidingCardOn

#check TopComb.colorabilityDefectOn

#check TopComb.colorabilityDefect

#check TopComb.restrictFamily

#check TopComb.StableKneserBound

#check TopComb.chessboardCx

#check TopComb.matchingSetoid

#check TopComb.matchingJoin

#check TopComb.matchingJoinToJ

#check TopComb.IsHypergraphColoring

#check TopComb.HypergraphColorable

#check TopComb.hypergraphChromatic

#check TopComb.boxSpace

#check TopComb.boxColorLin

#check TopComb.boxColorMap

/-! ### Families and topological-defect witnesses -/

#check TopComb.not_familyColorable_iff

/--
info: 'TopComb.not_familyColorable_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_familyColorable_iff

#check TopComb.not_familyColorable_zero

/--
info: 'TopComb.not_familyColorable_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_familyColorable_zero

#check TopComb.not_familyColorable_one_of_mem

/--
info: 'TopComb.not_familyColorable_one_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_familyColorable_one_of_mem

#check TopComb.isTransversal_of_card_le_one

/--
info: 'TopComb.isTransversal_of_card_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTransversal_of_card_le_one

#check TopComb.IsStable.exists_between

/--
info: 'TopComb.IsStable.exists_between' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStable.exists_between

#check TopComb.mem_liftFamily

#check TopComb.liftFamily_refl

/--
info: 'TopComb.liftFamily_refl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.liftFamily_refl

#check TopComb.TcdWitness.mono

/--
info: 'TopComb.TcdWitness.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TcdWitness.mono

#check TopComb.TcdWitness.of_subset

/--
info: 'TopComb.TcdWitness.of_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TcdWitness.of_subset

#check TopComb.imagesMeet_affMap_stretched_iff

/--
info: 'TopComb.imagesMeet_affMap_stretched_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.imagesMeet_affMap_stretched_iff

#check TopComb.FamilyColorable.of_forall_exists_subset

/--
info: 'TopComb.FamilyColorable.of_forall_exists_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FamilyColorable.of_forall_exists_subset

#check TopComb.FamilyColorable.union

/--
info: 'TopComb.FamilyColorable.union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FamilyColorable.union

#check TopComb.FamilyColorable.map

/--
info: 'TopComb.FamilyColorable.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FamilyColorable.map

#check TopComb.FamilyColorable.comap

/--
info: 'TopComb.FamilyColorable.comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FamilyColorable.comap

#check TopComb.familyChromatic_eq_of_bounds

/--
info: 'TopComb.familyChromatic_eq_of_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyChromatic_eq_of_bounds

#check TopComb.familyColorable_minNonfaces_avoid

/--
info: 'TopComb.familyColorable_minNonfaces_avoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyColorable_minNonfaces_avoid

#check TopComb.not_familyColorable_of_tcdWitness

/--
info: 'TopComb.not_familyColorable_of_tcdWitness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_familyColorable_of_tcdWitness

#check TopComb.imagesMeet_affMap_iff

/--
info: 'TopComb.imagesMeet_affMap_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.imagesMeet_affMap_iff

#check TopComb.not_imagesMeet_affMap_stretched

/--
info: 'TopComb.not_imagesMeet_affMap_stretched' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_imagesMeet_affMap_stretched

#check TopComb.exists_isColorfulTuple_of_imagesMeet_affMap_stretched

/--
info: 'TopComb.exists_isColorfulTuple_of_imagesMeet_affMap_stretched' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isColorfulTuple_of_imagesMeet_affMap_stretched

#check TopComb.familyColorable_kSets

/--
info: 'TopComb.familyColorable_kSets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyColorable_kSets

#check TopComb.tcdWitness_kSets

/--
info: 'TopComb.tcdWitness_kSets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tcdWitness_kSets

#check TopComb.familyChromatic_eq_of_subset_kSets

/--
info: 'TopComb.familyChromatic_eq_of_subset_kSets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyChromatic_eq_of_subset_kSets

#check TopComb.familyChromatic_kSets_of_isPrimePow

/--
info: 'TopComb.familyChromatic_kSets_of_isPrimePow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyChromatic_kSets_of_isPrimePow

#check TopComb.not_familyColorable_two_cyclicallyStableSubsets

/--
info: 'TopComb.not_familyColorable_two_cyclicallyStableSubsets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_familyColorable_two_cyclicallyStableSubsets

#check TopComb.not_familyColorable_two_stable

/--
info: 'TopComb.not_familyColorable_two_stable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_familyColorable_two_stable

/-! ### Combinatorial defect and restriction -/

#check TopComb.exists_avoidingTupleOn_max

/--
info: 'TopComb.exists_avoidingTupleOn_max' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_avoidingTupleOn_max

#check TopComb.colorabilityDefectOn_le_iff

/--
info: 'TopComb.colorabilityDefectOn_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.colorabilityDefectOn_le_iff

#check TopComb.colorabilityDefect_le_iff

/--
info: 'TopComb.colorabilityDefect_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.colorabilityDefect_le_iff

#check TopComb.tcdWitness_colorabilityDefect

/--
info: 'TopComb.tcdWitness_colorabilityDefect' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tcdWitness_colorabilityDefect

#check TopComb.not_familyColorable_of_colorabilityDefect_primePow

/--
info: 'TopComb.not_familyColorable_of_colorabilityDefect_primePow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_familyColorable_of_colorabilityDefect_primePow

#check TopComb.colorabilityDefect_kSets

/--
info: 'TopComb.colorabilityDefect_kSets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.colorabilityDefect_kSets

#check TopComb.tcdWitness_almost_colorabilityDefect

/--
info: 'TopComb.tcdWitness_almost_colorabilityDefect' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tcdWitness_almost_colorabilityDefect

#check TopComb.not_familyColorable_almost_of_colorabilityDefect_primePow

/--
info: 'TopComb.not_familyColorable_almost_of_colorabilityDefect_primePow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_familyColorable_almost_of_colorabilityDefect_primePow

#check TopComb.IsStable.map_orderEmbedding

/--
info: 'TopComb.IsStable.map_orderEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStable.map_orderEmbedding

#check TopComb.familyColorable_restrict_iff

/--
info: 'TopComb.familyColorable_restrict_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyColorable_restrict_iff

#check TopComb.colorabilityDefect_restrictFamily

/--
info: 'TopComb.colorabilityDefect_restrictFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.colorabilityDefect_restrictFamily

/-! ### Product bounds and stable chromatic numbers -/

#check TopComb.colorabilityDefect_mul_le

/--
info: 'TopComb.colorabilityDefect_mul_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.colorabilityDefect_mul_le

#check TopComb.not_familyColorable_mul

/--
info: 'TopComb.not_familyColorable_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_familyColorable_mul

#check TopComb.not_familyColorable_of_colorabilityDefect

/--
info: 'TopComb.not_familyColorable_of_colorabilityDefect' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_familyColorable_of_colorabilityDefect

#check TopComb.colorabilityDefect_le_familyChromatic

/--
info: 'TopComb.colorabilityDefect_le_familyChromatic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.colorabilityDefect_le_familyChromatic

#check TopComb.not_familyColorable_stable_mul

/--
info: 'TopComb.not_familyColorable_stable_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_familyColorable_stable_mul

#check TopComb.stableKneserBound_mul

/--
info: 'TopComb.stableKneserBound_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableKneserBound_mul

#check TopComb.stableKneserBound_of_familyChromatic

/--
info: 'TopComb.stableKneserBound_of_familyChromatic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableKneserBound_of_familyChromatic

#check TopComb.StableKneserBound.familyChromatic

/--
info: 'TopComb.StableKneserBound.familyChromatic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableKneserBound.familyChromatic

#check TopComb.familyChromatic_kSets

/--
info: 'TopComb.familyChromatic_kSets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyChromatic_kSets

#check TopComb.familyChromatic_almost_transversal_kSets

/--
info: 'TopComb.familyChromatic_almost_transversal_kSets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyChromatic_almost_transversal_kSets

#check TopComb.not_familyColorable_two_almost

/--
info: 'TopComb.not_familyColorable_two_almost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_familyColorable_two_almost

#check TopComb.colorabilityDefect_two_le_familyChromatic_almost

/--
info: 'TopComb.colorabilityDefect_two_le_familyChromatic_almost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.colorabilityDefect_two_le_familyChromatic_almost

#check TopComb.not_familyColorable_stable_of_colorabilityDefect_primePow

/--
info: 'TopComb.not_familyColorable_stable_of_colorabilityDefect_primePow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_familyColorable_stable_of_colorabilityDefect_primePow

#check TopComb.not_familyColorable_stable_of_colorabilityDefect

/--
info: 'TopComb.not_familyColorable_stable_of_colorabilityDefect' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_familyColorable_stable_of_colorabilityDefect

#check TopComb.colorabilityDefect_le_familyChromatic_stable

/--
info: 'TopComb.colorabilityDefect_le_familyChromatic_stable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.colorabilityDefect_le_familyChromatic_stable

#check TopComb.familyChromatic_two_stable_kSets

/--
info: 'TopComb.familyChromatic_two_stable_kSets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyChromatic_two_stable_kSets

#check TopComb.not_familyColorable_transversal_of_tcdWitness

/--
info: 'TopComb.not_familyColorable_transversal_of_tcdWitness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_familyColorable_transversal_of_tcdWitness

/-! ### Matching constraints and their connectivity -/

#check TopComb.isConnBelow_one_chessboardCx

/--
info: 'TopComb.isConnBelow_one_chessboardCx' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_one_chessboardCx

#check TopComb.isConnBelow_chessboardCx

/--
info: 'TopComb.isConnBelow_chessboardCx' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_chessboardCx

#check TopComb.exists_matching_partition

/--
info: 'TopComb.exists_matching_partition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_matching_partition

#check TopComb.continuous_matchingJoinToJ

/--
info: 'TopComb.continuous_matchingJoinToJ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_matchingJoinToJ

#check TopComb.matchingJoinToJ_mem_J

/--
info: 'TopComb.matchingJoinToJ_mem_J' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.matchingJoinToJ_mem_J

#check TopComb.matchingJoinToJ_same_row

/--
info: 'TopComb.matchingJoinToJ_same_row' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.matchingJoinToJ_same_row

#check TopComb.matchingJoinToJ_mem_SigmaK

/--
info: 'TopComb.matchingJoinToJ_mem_SigmaK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.matchingJoinToJ_mem_SigmaK

#check TopComb.matchingJoinToJ_eq_tupAct

/--
info: 'TopComb.matchingJoinToJ_eq_tupAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.matchingJoinToJ_eq_tupAct

#check TopComb.isConnBelow_matchingJoin

/--
info: 'TopComb.isConnBelow_matchingJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_matchingJoin

#check TopComb.tverbergCx_avoidMatching

/--
info: 'TopComb.tverbergCx_avoidMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tverbergCx_avoidMatching

#check TopComb.tverbergCx_avoidEdge

/--
info: 'TopComb.tverbergCx_avoidEdge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tverbergCx_avoidEdge

#check TopComb.IndCx.isConnBelow_indCx_boxGraph_of_engstrom

/--
info: 'TopComb.IndCx.isConnBelow_indCx_boxGraph_of_engstrom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.isConnBelow_indCx_boxGraph_of_engstrom

#check TopComb.IndCx.isConnBelow_indCx_boxGraph_of_paths

/--
info: 'TopComb.IndCx.isConnBelow_indCx_boxGraph_of_paths' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.isConnBelow_indCx_boxGraph_of_paths

#check TopComb.not_exists_srMap_deletedJoin_avoidEdges

/--
info: 'TopComb.not_exists_srMap_deletedJoin_avoidEdges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_exists_srMap_deletedJoin_avoidEdges

#check TopComb.tverbergCx_avoidGraph

/--
info: 'TopComb.tverbergCx_avoidGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tverbergCx_avoidGraph

#check TopComb.tverbergCx_engstrom

/--
info: 'TopComb.tverbergCx_engstrom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tverbergCx_engstrom

#check TopComb.tverbergCx_avoidMaxDegTwo

/--
info: 'TopComb.tverbergCx_avoidMaxDegTwo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tverbergCx_avoidMaxDegTwo

#check TopComb.tverbergCx_avoidPaths

/--
info: 'TopComb.tverbergCx_avoidPaths' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tverbergCx_avoidPaths

#check TopComb.tverbergCx_avoidPaths_of_rank

/--
info: 'TopComb.tverbergCx_avoidPaths_of_rank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tverbergCx_avoidPaths_of_rank

#check TopComb.tverbergCx_avoidLinearForest

/--
info: 'TopComb.tverbergCx_avoidLinearForest' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tverbergCx_avoidLinearForest

#check TopComb.not_familyColorable_stable_of_tcdWitness

/--
info: 'TopComb.not_familyColorable_stable_of_tcdWitness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_familyColorable_stable_of_tcdWitness

#check TopComb.familyChromatic_stable_kSets

/--
info: 'TopComb.familyChromatic_stable_kSets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyChromatic_stable_kSets

#check TopComb.tverbergCx_threeStableGraph

/--
info: 'TopComb.tverbergCx_threeStableGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tverbergCx_threeStableGraph

#check TopComb.not_familyColorable_threeStable_primePow

/--
info: 'TopComb.not_familyColorable_threeStable_primePow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_familyColorable_threeStable_primePow

#check TopComb.not_familyColorable_threeStable

/--
info: 'TopComb.not_familyColorable_threeStable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_familyColorable_threeStable

#check TopComb.familyChromatic_threeStable_kSets

/--
info: 'TopComb.familyChromatic_threeStable_kSets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyChromatic_threeStable_kSets

/-! ### Box complexes and chromatic bounds -/

#check TopComb.exists_hypergraphColorable

/--
info: 'TopComb.exists_hypergraphColorable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_hypergraphColorable

#check TopComb.hypergraphColorable_chromatic

/--
info: 'TopComb.hypergraphColorable_chromatic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hypergraphColorable_chromatic

#check TopComb.exists_linear_boxMap_of_colorable

/--
info: 'TopComb.exists_linear_boxMap_of_colorable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_linear_boxMap_of_colorable

#check TopComb.not_hypergraphColorable_of_box_connBelow

/--
info: 'TopComb.not_hypergraphColorable_of_box_connBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_hypergraphColorable_of_box_connBelow

#check TopComb.le_hypergraphChromatic_of_box_connBelow

/--
info: 'TopComb.le_hypergraphChromatic_of_box_connBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_hypergraphChromatic_of_box_connBelow

#check TopComb.not_hypergraphColorable_of_box_connected

/--
info: 'TopComb.not_hypergraphColorable_of_box_connected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_hypergraphColorable_of_box_connected

#check TopComb.le_hypergraphChromatic_of_box_connected

/--
info: 'TopComb.le_hypergraphChromatic_of_box_connected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_hypergraphChromatic_of_box_connected

#check TopComb.hypergraphColorable_complete_iff

/--
info: 'TopComb.hypergraphColorable_complete_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hypergraphColorable_complete_iff

#check TopComb.hypergraphChromatic_complete

/--
info: 'TopComb.hypergraphChromatic_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hypergraphChromatic_complete

#check TopComb.boxSpace_empty

/--
info: 'TopComb.boxSpace_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boxSpace_empty

#check TopComb.boxSpace_complete_empty

/--
info: 'TopComb.boxSpace_complete_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boxSpace_complete_empty

#check TopComb.not_hypergraphColorable_singletons

/--
info: 'TopComb.not_hypergraphColorable_singletons' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_hypergraphColorable_singletons

#check TopComb.boxSpace_complete_eq_J

/--
info: 'TopComb.boxSpace_complete_eq_J' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boxSpace_complete_eq_J

/-! ### Auxiliary interfaces -/

#check TopComb.Colorful.ne_of_consecutive

#check TopComb.IsColorfulTuple.isAlmostStable

#check TopComb.IsAlmostStable.mono

#check TopComb.IsAlmostStable.preimage_castLE

#check TopComb.IsAlmostStable.isStable_two

#check TopComb.FamilyColorable.restrict

#check TopComb.FamilyColorable.restrict_stable

#check TopComb.sum_card_le_sum_preimage_add

#check TopComb.sum_card_le_card_sub_colorabilityDefect

#check TopComb.boxColorMap_tupAct

#check TopComb.boxColorMap_ne_zero

/-! ### Affine obstruction for complete hypergraphs -/

#check TopComb.not_exists_affine_J_map_Wne

/--
info: 'TopComb.not_exists_affine_J_map_Wne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_exists_affine_J_map_Wne

#check TopComb.not_exists_affine_complete_boxMap

/--
info: 'TopComb.not_exists_affine_complete_boxMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_exists_affine_complete_boxMap

#check TopComb.groupDeletedJoin

#check TopComb.partShift

#check TopComb.exists_zero_of_affine_groupDeletedJoin

/--
info: 'TopComb.exists_zero_of_affine_groupDeletedJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_zero_of_affine_groupDeletedJoin

#check TopComb.exists_deletedJoinMap_of_constraint

/--
info: 'TopComb.exists_deletedJoinMap_of_constraint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_deletedJoinMap_of_constraint

#check TopComb.deletedJoinVertex

#check TopComb.deletedJoinVertex_mem_J

#check TopComb.tupAct_deletedJoinVertex

#check TopComb.convexHull_deletedJoinVertex_subset_J

#check TopComb.sum_map_deletedJoinVertex_eq_zero

/-! ### Equivariant maps from deleted joins -/

#check TopComb.deletedJoin

#check TopComb.Cx.coordinateUnion

#check TopComb.finiteLinearAverage

#check TopComb.cyclicLabelPerm

#check TopComb.WsubPermutation

#check TopComb.FreeLinearSphereAction

#check TopComb.sumSphereRepresentation

#check TopComb.linearUnitSphereHomeomorph

#check TopComb.unitSphereRepresentation

#check TopComb.transferredSphereRepresentation

#check TopComb.deletedJoinTargetEquiv

#check TopComb.cyclicDeletedJoinAction

#check TopComb.exists_deletedJoinConstraint

/--
info: 'TopComb.exists_deletedJoinConstraint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_deletedJoinConstraint

#check TopComb.exists_deletedJoin_equivariant_extension

/--
info: 'TopComb.exists_deletedJoin_equivariant_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_deletedJoin_equivariant_extension

#check TopComb.exists_deletedJoinMap

/--
info: 'TopComb.exists_deletedJoinMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_deletedJoinMap

#check TopComb.eq_zero_of_cyclic_fixed_W

/--
info: 'TopComb.eq_zero_of_cyclic_fixed_W' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_cyclic_fixed_W

#check TopComb.free_sumSphereRepresentation

/--
info: 'TopComb.free_sumSphereRepresentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.free_sumSphereRepresentation

#check TopComb.transferredSphereRepresentation_free

/--
info: 'TopComb.transferredSphereRepresentation_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transferredSphereRepresentation_free

#check TopComb.exists_deletedJoin_sphereMap

/--
info: 'TopComb.exists_deletedJoin_sphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_deletedJoin_sphereMap

#check TopComb.isClosed_deletedJoin

#check TopComb.deletedJoin_mono

#check TopComb.tupAct_mem_deletedJoin

#check TopComb.finiteLinearAverage_equivariant

#check TopComb.finiteLinearAverage_eq

#check TopComb.continuous_finiteLinearAverage

-- Kříž's width and Theorem 4.3 [1607.01003, Theorem 4.3].
#check TopComb.krizWidth

#check TopComb.StableKneserConjecture

#check TopComb.exists_disjoint_shrink

/--
info: 'TopComb.exists_disjoint_shrink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_disjoint_shrink

#check TopComb.maxKrizUnion_eq

/--
info: 'TopComb.maxKrizUnion_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.maxKrizUnion_eq

#check TopComb.krizWidth_eq_colorabilityDefect

/--
info: 'TopComb.krizWidth_eq_colorabilityDefect' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.krizWidth_eq_colorabilityDefect

#check TopComb.not_familyColorable_of_krizWidth

/--
info: 'TopComb.not_familyColorable_of_krizWidth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_familyColorable_of_krizWidth

#check TopComb.krizWidth_le_familyChromatic

/--
info: 'TopComb.krizWidth_le_familyChromatic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.krizWidth_le_familyChromatic

-- The stable Kneser conjecture, the product step, powers of two, primes [1607.01003, §6].
#check TopComb.orderEmbedding_mul_gap_le

/--
info: 'TopComb.orderEmbedding_mul_gap_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orderEmbedding_mul_gap_le

#check TopComb.IsStable.map_orderEmbOfFin_mul

/--
info: 'TopComb.IsStable.map_orderEmbOfFin_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStable.map_orderEmbOfFin_mul

#check TopComb.stableKneserBound_mul_stable

/--
info: 'TopComb.stableKneserBound_mul_stable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableKneserBound_mul_stable

#check TopComb.StableKneserConjecture.stableKneserBound

/--
info: 'TopComb.StableKneserConjecture.stableKneserBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableKneserConjecture.stableKneserBound

#check TopComb.stableKneserConjecture_of_bound

/--
info: 'TopComb.stableKneserConjecture_of_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableKneserConjecture_of_bound

#check TopComb.stableKneserConjecture_mul

/--
info: 'TopComb.stableKneserConjecture_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableKneserConjecture_mul

#check TopComb.stableKneserConjecture_two

/--
info: 'TopComb.stableKneserConjecture_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableKneserConjecture_two

#check TopComb.stableKneserConjecture_two_pow

/--
info: 'TopComb.stableKneserConjecture_two_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableKneserConjecture_two_pow

#check TopComb.stableKneserConjecture_of_prime

/--
info: 'TopComb.stableKneserConjecture_of_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableKneserConjecture_of_prime

-- Schrijver's vertex-criticality [1607.01003, Theorem 5.1].
#check TopComb.familyColorable_biUnion

/--
info: 'TopComb.familyColorable_biUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyColorable_biUnion

#check TopComb.SchrijverCritical.Stab.eq_image

/--
info: 'TopComb.SchrijverCritical.Stab.eq_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SchrijverCritical.Stab.eq_image

#check TopComb.SchrijverCritical.Stab.familyColorable

/--
info: 'TopComb.SchrijverCritical.Stab.familyColorable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SchrijverCritical.Stab.familyColorable

#check TopComb.familyColorable_isStable_ne

/--
info: 'TopComb.familyColorable_isStable_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyColorable_isStable_ne

#check TopComb.familyColorable_stable_ne

/--
info: 'TopComb.familyColorable_stable_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyColorable_stable_ne

-- The cone over a sphere and Theorem 5.3 [1607.01003, Theorem 5.3].
#check TopComb.Cx.minNonfaces_cone
/-- info: 'TopComb.Cx.minNonfaces_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cx.minNonfaces_cone

#check TopComb.Cx.familyChromatic_minNonfaces_cone
/-- info: 'TopComb.Cx.familyChromatic_minNonfaces_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cx.familyChromatic_minNonfaces_cone

#check TopComb.exists_coneEmbedding
/-- info: 'TopComb.exists_coneEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_coneEmbedding

#check TopComb.exists_face_card_ge_of_homeomorph_sphere
/-- info: 'TopComb.exists_face_card_ge_of_homeomorph_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_face_card_ge_of_homeomorph_sphere

#check TopComb.familyChromatic_minNonfaces_of_homeomorph_sphere
/-- info: 'TopComb.familyChromatic_minNonfaces_of_homeomorph_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyChromatic_minNonfaces_of_homeomorph_sphere

-- Monotonicity of the chromatic number of missing faces [1607.01003, Ex. 4.9].
#check TopComb.Cx.familyChromatic_minNonfaces_anti
/-- info: 'TopComb.Cx.familyChromatic_minNonfaces_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cx.familyChromatic_minNonfaces_anti
