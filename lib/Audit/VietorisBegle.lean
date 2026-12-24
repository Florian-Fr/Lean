module

import TopComb.Cech.ClosedInduction
import TopComb.Cech.ClosedRestriction
import TopComb.Cech.VietorisBegle
import TopComb.BorelCech.OrbitSpaceComparison
import TopComb.BorelCech.CircleOrbitSpace

/-! # Axiom audit of the library: the theorem of Vietoris and Begle

Prints the statements on closed sets of paracompact spaces, the theorem of Vietoris and Begle in
Čech cohomology and its use for the orbit space of a circle action, and checks that each depends on
no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run
with `lake env lean -DwarningAsError=true Audit/VietorisBegle.lean`. -/

#check TopComb.Cech.heightFunction
/-- info: 'TopComb.Cech.heightFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.heightFunction

#check TopComb.Cech.continuous_heightFunction
/-- info: 'TopComb.Cech.continuous_heightFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_heightFunction

#check TopComb.Cech.heightFunction_nonneg
/-- info: 'TopComb.Cech.heightFunction_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.heightFunction_nonneg

#check TopComb.Cech.exists_mem_tsupport_of_heightFunction_le
/-- info: 'TopComb.Cech.exists_mem_tsupport_of_heightFunction_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_mem_tsupport_of_heightFunction_le

#check TopComb.Cech.isClosed_and_locallyFinite_of_disjoint_open
/-- info: 'TopComb.Cech.isClosed_and_locallyFinite_of_disjoint_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_and_locallyFinite_of_disjoint_open

#check TopComb.Cech.closed_induction_univ
/-- info: 'TopComb.Cech.closed_induction_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.closed_induction_univ

#check TopComb.Cech.closed_induction
/-- info: 'TopComb.Cech.closed_induction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.closed_induction

#check TopComb.Cech.exists_isOpen_subsetRestrict_eq_zero
/-- info: 'TopComb.Cech.exists_isOpen_subsetRestrict_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isOpen_subsetRestrict_eq_zero

#check TopComb.Cech.isOpen_preimage_of_locallyFinite
/-- info: 'TopComb.Cech.isOpen_preimage_of_locallyFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOpen_preimage_of_locallyFinite

#check TopComb.Cech.preimageSubtypeHomeomorph
/-- info: 'TopComb.Cech.preimageSubtypeHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimageSubtypeHomeomorph

#check TopComb.Cech.eq_zero_of_locallyFinite
/-- info: 'TopComb.Cech.eq_zero_of_locallyFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_zero_of_locallyFinite

#check TopComb.Cech.exists_subsetRestrict_eq_of_locallyFinite
/-- info: 'TopComb.Cech.exists_subsetRestrict_eq_of_locallyFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_subsetRestrict_eq_of_locallyFinite

#check TopComb.Cech.subsingleton_cohomology_singleton_succ
/-- info: 'TopComb.Cech.subsingleton_cohomology_singleton_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_singleton_succ

#check TopComb.Cech.overMap
/-- info: 'TopComb.Cech.overMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.overMap

#check TopComb.Cech.isBijectiveOver_iff
/-- info: 'TopComb.Cech.isBijectiveOver_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isBijectiveOver_iff

#check TopComb.Cech.overMap_subsetRestrict
/-- info: 'TopComb.Cech.overMap_subsetRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.overMap_subsetRestrict

#check TopComb.Cech.exists_subsetRestrict_singleton_eq
/-- info: 'TopComb.Cech.exists_subsetRestrict_singleton_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_subsetRestrict_singleton_eq

#check TopComb.Cech.injective_overMap_of_prev
/-- info: 'TopComb.Cech.injective_overMap_of_prev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_overMap_of_prev

#check TopComb.Cech.surjective_overMap_of_prev
/-- info: 'TopComb.Cech.surjective_overMap_of_prev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_overMap_of_prev

#check TopComb.Cech.bijective_overMap_empty_of_fibres
/-- info: 'TopComb.Cech.bijective_overMap_empty_of_fibres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_overMap_empty_of_fibres

#check TopComb.Cech.injective_overMap_empty_of_fibres
/-- info: 'TopComb.Cech.injective_overMap_empty_of_fibres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_overMap_empty_of_fibres

#check TopComb.Cech.interIncl
/-- info: 'TopComb.Cech.interIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.interIncl

#check TopComb.Cech.range_interIncl
/-- info: 'TopComb.Cech.range_interIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.range_interIncl

#check TopComb.Cech.isClosedEmbedding_interIncl
/-- info: 'TopComb.Cech.isClosedEmbedding_interIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosedEmbedding_interIncl

#check TopComb.Cech.forgetPair
/-- info: 'TopComb.Cech.forgetPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.forgetPair

#check TopComb.Cech.overMap_forgetPair
/-- info: 'TopComb.Cech.overMap_forgetPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.overMap_forgetPair

#check TopComb.Cech.interConnecting
/-- info: 'TopComb.Cech.interConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.interConnecting

#check TopComb.Cech.exact_forgetPair
/-- info: 'TopComb.Cech.exact_forgetPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_forgetPair

#check TopComb.Cech.exact_subsetRestrict_interConnecting
/-- info: 'TopComb.Cech.exact_subsetRestrict_interConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_subsetRestrict_interConnecting

#check TopComb.Cech.exact_interConnecting_forgetPair
/-- info: 'TopComb.Cech.exact_interConnecting_forgetPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_interConnecting_forgetPair

#check TopComb.Cech.injective_forgetPair_zero
/-- info: 'TopComb.Cech.injective_forgetPair_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_forgetPair_zero

#check TopComb.Cech.overMap_interConnecting
/-- info: 'TopComb.Cech.overMap_interConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.overMap_interConnecting

#check TopComb.Cech.injective_overMap_succ
/-- info: 'TopComb.Cech.injective_overMap_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_overMap_succ

#check TopComb.Cech.bijective_overMap_of_empty
/-- info: 'TopComb.Cech.bijective_overMap_of_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_overMap_of_empty

#check TopComb.Cech.isBijectiveOver_of_fibres
/-- info: 'TopComb.Cech.isBijectiveOver_of_fibres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isBijectiveOver_of_fibres

#check TopComb.Cech.injective_overMap_of_fibres
/-- info: 'TopComb.Cech.injective_overMap_of_fibres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_overMap_of_fibres

#check TopComb.Cech.cohomologyMap_eq_overMap_univ
/-- info: 'TopComb.Cech.cohomologyMap_eq_overMap_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_eq_overMap_univ

#check TopComb.Cech.vietorisBegle_bijective
/-- info: 'TopComb.Cech.vietorisBegle_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.vietorisBegle_bijective

#check TopComb.Cech.vietorisBegle_injective
/-- info: 'TopComb.Cech.vietorisBegle_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.vietorisBegle_injective

#check TopComb.Cech.isBijectiveOver_singleton_iff
/-- info: 'TopComb.Cech.isBijectiveOver_singleton_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isBijectiveOver_singleton_iff

#check TopComb.Cech.vietorisBegle_of_acyclic
/-- info: 'TopComb.Cech.vietorisBegle_of_acyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.vietorisBegle_of_acyclic

#check TopComb.BorelCech.bijective_toOrbitsOver_of_fibres
/-- info: 'TopComb.BorelCech.bijective_toOrbitsOver_of_fibres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_toOrbitsOver_of_fibres

#check TopComb.BorelCech.bijective_fromOrbits_of_fibres
/-- info: 'TopComb.BorelCech.bijective_fromOrbits_of_fibres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_fromOrbits_of_fibres

#check TopComb.BorelCech.orbitsEquiv
/-- info: 'TopComb.BorelCech.orbitsEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.orbitsEquiv

#check TopComb.BorelCech.orbitsAct
/-- info: 'TopComb.BorelCech.orbitsAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.orbitsAct

#check TopComb.BorelCech.orbitProjection_orbitsEquiv_symm
/-- info: 'TopComb.BorelCech.orbitProjection_orbitsEquiv_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.orbitProjection_orbitsEquiv_symm

#check TopComb.BorelCech.orbitProjection_orbitsAct
/-- info: 'TopComb.BorelCech.orbitProjection_orbitsAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.orbitProjection_orbitsAct

#check TopComb.BorelCech.injective_orbitProjection_zero_of_bijective
/-- info: 'TopComb.BorelCech.injective_orbitProjection_zero_of_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.injective_orbitProjection_zero_of_bijective

#check TopComb.BorelCech.orbitsConnecting
/-- info: 'TopComb.BorelCech.orbitsConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.orbitsConnecting

#check TopComb.BorelCech.orbitsConnecting_act
/-- info: 'TopComb.BorelCech.orbitsConnecting_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.orbitsConnecting_act

#check TopComb.BorelCech.exact_orbits₁
/-- info: 'TopComb.BorelCech.exact_orbits₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exact_orbits₁

#check TopComb.BorelCech.exact_orbits₂
/-- info: 'TopComb.BorelCech.exact_orbits₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exact_orbits₂

#check TopComb.BorelCech.exact_orbits₃
/-- info: 'TopComb.BorelCech.exact_orbits₃' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exact_orbits₃

#check TopComb.BorelCech.isBijectiveOver_toOrbitsOver_singleton
/-- info: 'TopComb.BorelCech.isBijectiveOver_toOrbitsOver_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.isBijectiveOver_toOrbitsOver_singleton

#check TopComb.BorelCech.bijective_fromOrbits_circle_of_paracompact
/-- info: 'TopComb.BorelCech.bijective_fromOrbits_circle_of_paracompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_fromOrbits_circle_of_paracompact

#check TopComb.BorelCech.bijective_fromOrbits_circle_union
/-- info: 'TopComb.BorelCech.bijective_fromOrbits_circle_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_fromOrbits_circle_union

#check TopComb.BorelCech.circleConnecting
/-- info: 'TopComb.BorelCech.circleConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleConnecting

#check TopComb.BorelCech.circleAct
/-- info: 'TopComb.BorelCech.circleAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleAct

#check TopComb.BorelCech.circleConnecting_eq
/-- info: 'TopComb.BorelCech.circleConnecting_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleConnecting_eq

#check TopComb.BorelCech.circleAct_eq
/-- info: 'TopComb.BorelCech.circleAct_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleAct_eq

#check TopComb.BorelCech.exact_circle_sequence
/-- info: 'TopComb.BorelCech.exact_circle_sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exact_circle_sequence

#check TopComb.BorelCech.circle_sequence_act
/-- info: 'TopComb.BorelCech.circle_sequence_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circle_sequence_act
