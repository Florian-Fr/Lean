module

import TopComb.CompactClassifyingFiltration.ClassifyingHomology

/-!
# Axiom audit for the homology of classifying spaces of compact Lie groups

Direct limits, skeleton filtrations of equivariant complexes and classifying spaces in equivariant
homology theories. Every guarded axiom list is contained in
`[propext, Classical.choice, Quot.sound]`.
-/

/-! ### `ExhaustionColimit` -/

#check @TopComb.GHomologyTheory.surjective_map_toPair_of_isClopen
/--
info: 'TopComb.GHomologyTheory.surjective_map_toPair_of_isClopen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.surjective_map_toPair_of_isClopen

#check @TopComb.GHomologyTheory.injective_map_inclMap_of_isClopen
/--
info: 'TopComb.GHomologyTheory.injective_map_inclMap_of_isClopen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.injective_map_inclMap_of_isClopen

#check @TopComb.GHomologyTheory.injective_map_of_space
/--
info: 'TopComb.GHomologyTheory.injective_map_of_space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.injective_map_of_space

#check @TopComb.GHomologyTheory.mem_iSup_range_of_disjoint
/--
info: 'TopComb.GHomologyTheory.mem_iSup_range_of_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.mem_iSup_range_of_disjoint

#check @TopComb.GHomologyTheory.exists_map_valueSub_eq
/--
info: 'TopComb.GHomologyTheory.exists_map_valueSub_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.exists_map_valueSub_eq

/-! ### `HaloFiltration` -/

#check @TopComb.IsHaloFiltration.exists_function
/--
info: 'TopComb.IsHaloFiltration.exists_function' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHaloFiltration.exists_function

#check @TopComb.IsHaloFiltration.exists_map_inclMap_eq
/--
info: 'TopComb.IsHaloFiltration.exists_map_inclMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHaloFiltration.exists_map_inclMap_eq

#check @TopComb.IsHaloFiltration.exists_map_subIncl_eq_zero
/--
info: 'TopComb.IsHaloFiltration.exists_map_subIncl_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHaloFiltration.exists_map_subIncl_eq_zero

#check @TopComb.IsHaloFiltration.exists_map_eq
/--
info: 'TopComb.IsHaloFiltration.exists_map_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHaloFiltration.exists_map_eq

#check @TopComb.IsHaloFiltration.exists_map_eq_zero
/--
info: 'TopComb.IsHaloFiltration.exists_map_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHaloFiltration.exists_map_eq_zero

/-! ### `SkeletonFiltration` -/

#check @TopComb.GHomologyTheory.tripleSeq
/--
info: 'TopComb.GHomologyTheory.tripleSeq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.tripleSeq

#check @TopComb.GHomologyTheory.bijective_map_nested
/--
info: 'TopComb.GHomologyTheory.bijective_map_nested' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.bijective_map_nested

#check @TopComb.GHomologyTheory.subsingleton_within_trans
/--
info: 'TopComb.GHomologyTheory.subsingleton_within_trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.subsingleton_within_trans

#check @TopComb.GHomologyTheory.Hom.isIsoOn_triple
/--
info: 'TopComb.GHomologyTheory.Hom.isIsoOn_triple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.isIsoOn_triple

#check @TopComb.GHomologyTheory.Hom.IsIsoOn.of_iso
/--
info: 'TopComb.GHomologyTheory.Hom.IsIsoOn.of_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.IsIsoOn.of_iso

#check @TopComb.GHomologyTheory.Hom.isIsoOn_within_trans
/--
info: 'TopComb.GHomologyTheory.Hom.isIsoOn_within_trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.isIsoOn_within_trans

#check @TopComb.GHomologyTheory.Hom.IsIsoOn.suspend
/--
info: 'TopComb.GHomologyTheory.Hom.IsIsoOn.suspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.IsIsoOn.suspend

#check @TopComb.GHomologyTheory.Hom.IsIsoOn.diskPair
/--
info: 'TopComb.GHomologyTheory.Hom.IsIsoOn.diskPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.IsIsoOn.diskPair

#check @TopComb.GHomologyTheory.degreeCongr
/--
info: 'TopComb.GHomologyTheory.degreeCongr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.degreeCongr

#check @TopComb.GHomologyTheory.diskPairEquiv
/--
info: 'TopComb.GHomologyTheory.diskPairEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.diskPairEquiv

#check @TopComb.RelGCWComplex.isHaloFiltration_skel
/--
info: 'TopComb.RelGCWComplex.isHaloFiltration_skel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isHaloFiltration_skel

#check @TopComb.RelGCWComplex.exists_map_skel_eq
/--
info: 'TopComb.RelGCWComplex.exists_map_skel_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_map_skel_eq

#check @TopComb.RelGCWComplex.exists_map_skel_eq_zero
/--
info: 'TopComb.RelGCWComplex.exists_map_skel_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_map_skel_eq_zero

#check @TopComb.RelGCWComplex.subsingleton_skel_zero
/--
info: 'TopComb.RelGCWComplex.subsingleton_skel_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.subsingleton_skel_zero

#check @TopComb.RelGCWComplex.subsingleton_of_layers
/--
info: 'TopComb.RelGCWComplex.subsingleton_of_layers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.subsingleton_of_layers

#check @TopComb.RelGCWComplex.isIsoOn_of_layers
/--
info: 'TopComb.RelGCWComplex.isIsoOn_of_layers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isIsoOn_of_layers

#check @TopComb.RelGCWComplex.layerEquiv
/--
info: 'TopComb.RelGCWComplex.layerEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.layerEquiv

#check @TopComb.RelGCWComplex.subsingleton_layer_of_orbits
/--
info: 'TopComb.RelGCWComplex.subsingleton_layer_of_orbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.subsingleton_layer_of_orbits

#check @TopComb.RelGCWComplex.subsingleton_of_orbits
/--
info: 'TopComb.RelGCWComplex.subsingleton_of_orbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.subsingleton_of_orbits

#check @TopComb.RelGCWComplex.isIsoOn_of_orbits
/--
info: 'TopComb.RelGCWComplex.isIsoOn_of_orbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isIsoOn_of_orbits

/-! ### `ClassifyingHomology` -/

#check @TopComb.GTopPair.gHomotopic_ofMap
/--
info: 'TopComb.GTopPair.gHomotopic_ofMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.gHomotopic_ofMap

#check @TopComb.GHomologyTheory.subsingleton_of_homotopyEquiv
/--
info: 'TopComb.GHomologyTheory.subsingleton_of_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.subsingleton_of_homotopyEquiv

#check @TopComb.GHomologyTheory.Hom.IsIsoOn.of_homotopyEquiv
/--
info: 'TopComb.GHomologyTheory.Hom.IsIsoOn.of_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.IsIsoOn.of_homotopyEquiv

#check @TopComb.IsFamilyClassifying.nonempty_homotopyEquiv
/--
info: 'TopComb.IsFamilyClassifying.nonempty_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyClassifying.nonempty_homotopyEquiv

#check @TopComb.orbitConjIso
/--
info: 'TopComb.orbitConjIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitConjIso

#check @TopComb.orbitBotIso
/--
info: 'TopComb.orbitBotIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitBotIso

#check @TopComb.RelGCWComplex.freeLayerEquiv
/--
info: 'TopComb.RelGCWComplex.freeLayerEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.freeLayerEquiv

#check @TopComb.RelGCWComplex.subsingleton_of_orbit
/--
info: 'TopComb.RelGCWComplex.subsingleton_of_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.subsingleton_of_orbit

#check @TopComb.RelGCWComplex.isIsoOn_of_orbit
/--
info: 'TopComb.RelGCWComplex.isIsoOn_of_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isIsoOn_of_orbit

#check @TopComb.isFamilyClassifying_milnorJoin
/--
info: 'TopComb.isFamilyClassifying_milnorJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyClassifying_milnorJoin

#check @TopComb.exists_classifying_complex_lie
/--
info: 'TopComb.exists_classifying_complex_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_classifying_complex_lie

#check @TopComb.GHomologyTheory.subsingleton_classifying_lie
/--
info: 'TopComb.GHomologyTheory.subsingleton_classifying_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.subsingleton_classifying_lie

#check @TopComb.GHomologyTheory.Hom.isIsoOn_classifying_lie
/--
info: 'TopComb.GHomologyTheory.Hom.isIsoOn_classifying_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.isIsoOn_classifying_lie

#check @TopComb.GHomologyTheory.subsingleton_prod_classifying_lie
/--
info: 'TopComb.GHomologyTheory.subsingleton_prod_classifying_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.subsingleton_prod_classifying_lie

#check @TopComb.GHomologyTheory.Hom.isIsoOn_prod_classifying_lie
/--
info: 'TopComb.GHomologyTheory.Hom.isIsoOn_prod_classifying_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.isIsoOn_prod_classifying_lie

#check @TopComb.twistedProductMap
/--
info: 'TopComb.twistedProductMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedProductMap

#check @TopComb.twistedProductMap_mk
/--
info: 'TopComb.twistedProductMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedProductMap_mk

#check @TopComb.equivariantHomotopic_twistedProductMap
/--
info: 'TopComb.equivariantHomotopic_twistedProductMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantHomotopic_twistedProductMap

#check @TopComb.twistedProductHomotopyEquiv
/--
info: 'TopComb.twistedProductHomotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedProductHomotopyEquiv

#check @TopComb.stabilizer_twistedProduct_mk
/--
info: 'TopComb.stabilizer_twistedProduct_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_twistedProduct_mk

#check @TopComb.exists_complex_twistedProduct_classifying
/--
info: 'TopComb.exists_complex_twistedProduct_classifying' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_complex_twistedProduct_classifying

#check @TopComb.GHomologyTheory.subsingleton_prod_twistedProduct_classifying
/--
info: 'TopComb.GHomologyTheory.subsingleton_prod_twistedProduct_classifying' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.subsingleton_prod_twistedProduct_classifying

#check @TopComb.GHomologyTheory.Hom.isIsoOn_prod_twistedProduct_classifying
/--
info: 'TopComb.GHomologyTheory.Hom.isIsoOn_prod_twistedProduct_classifying' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.isIsoOn_prod_twistedProduct_classifying
