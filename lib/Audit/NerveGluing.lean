module

import TopComb.Nerve.CategoricalProduct
import TopComb.Nerve.CofibrationNerve
import TopComb.Nerve.FinitePosetCover
import TopComb.Nerve.Generalized
import TopComb.Nerve.OpenGluing

/-! # Axiom audit: gluing lemmas and nerve lemmas

Unions of closed cofibrations (`Homotopy/CofibrationUnion.lean`), the gluing lemma for closed
cofibrations and for subcomplexes (`Homotopy/CofibrationGluing.lean`) and for finite open covers of
normal spaces (`Nerve/OpenGluing.lean`), the nerve lemma for finite closed covers and for CW
complexes (`Nerve/CofibrationNerve.lean`), the generalized nerve lemma in both directions
(`Nerve/Generalized.lean`), the categorical product of complexes (`Nerve/CategoricalProduct.lean`)
and a finite space for which the nerve lemma does not hold (`Nerve/FinitePosetCover.lean`). Run with
`lake env lean -DautoImplicit=false -DwarningAsError=true Audit/NerveGluing.lean`. -/

#check TopComb.hasHomotopyExtensionProperty_preimage_val
/--
info: 'TopComb.hasHomotopyExtensionProperty_preimage_val' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasHomotopyExtensionProperty_preimage_val

#check TopComb.hasHomotopyExtensionProperty_union
/--
info: 'TopComb.hasHomotopyExtensionProperty_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasHomotopyExtensionProperty_union

#check TopComb.hasHomotopyExtensionProperty_biUnion
/--
info: 'TopComb.hasHomotopyExtensionProperty_biUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasHomotopyExtensionProperty_biUnion

#check TopComb.exists_homotopyEquiv_of_isPushout_of_isPushout
/--
info: 'TopComb.exists_homotopyEquiv_of_isPushout_of_isPushout' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_of_isPushout_of_isPushout

#check TopComb.IsHomotopyEquivOn
/--
info: 'TopComb.IsHomotopyEquivOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHomotopyEquivOn

#check TopComb.IsHomotopyEquivOn.mapsTo
/--
info: 'TopComb.IsHomotopyEquivOn.mapsTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHomotopyEquivOn.mapsTo

#check TopComb.isHomotopyEquivOn_of_contractibleSpace
/--
info: 'TopComb.isHomotopyEquivOn_of_contractibleSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomotopyEquivOn_of_contractibleSpace

#check TopComb.IsHomotopyEquivOn.exists_homotopyEquiv
/--
info: 'TopComb.IsHomotopyEquivOn.exists_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHomotopyEquivOn.exists_homotopyEquiv

#check TopComb.isPushout_union
/--
info: 'TopComb.isPushout_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPushout_union

#check TopComb.IsHomotopyEquivOn.union
/--
info: 'TopComb.IsHomotopyEquivOn.union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHomotopyEquivOn.union

#check TopComb.exists_homotopyEquiv_of_union_eq_univ
/--
info: 'TopComb.exists_homotopyEquiv_of_union_eq_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_of_union_eq_univ

#check TopComb.IsHomotopyEquivOn.biUnion
/--
info: 'TopComb.IsHomotopyEquivOn.biUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHomotopyEquivOn.biUnion

#check TopComb.exists_homotopyEquiv_of_iUnion_eq_univ
/--
info: 'TopComb.exists_homotopyEquiv_of_iUnion_eq_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_of_iUnion_eq_univ

#check TopComb.hasHomotopyExtensionProperty_subcomplex
/--
info: 'TopComb.hasHomotopyExtensionProperty_subcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasHomotopyExtensionProperty_subcomplex

#check TopComb.exists_subcomplex_eq_biInter
/--
info: 'TopComb.exists_subcomplex_eq_biInter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_subcomplex_eq_biInter

#check TopComb.hasHomotopyExtensionProperty_biInter_subcomplex
/--
info: 'TopComb.hasHomotopyExtensionProperty_biInter_subcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasHomotopyExtensionProperty_biInter_subcomplex

#check TopComb.hasHomotopyExtensionProperty_preimage_subcomplex
/--
info: 'TopComb.hasHomotopyExtensionProperty_preimage_subcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasHomotopyExtensionProperty_preimage_subcomplex

#check TopComb.exists_homotopyEquiv_of_subcomplexes
/--
info: 'TopComb.exists_homotopyEquiv_of_subcomplexes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_of_subcomplexes

#check TopComb.exists_homotopyEquiv_of_two_subcomplexes
/--
info: 'TopComb.exists_homotopyEquiv_of_two_subcomplexes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_of_two_subcomplexes

#check TopComb.Nerve.simplexOn
/--
info: 'TopComb.Nerve.simplexOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.simplexOn

#check TopComb.Nerve.mem_simplexOn
/--
info: 'TopComb.Nerve.mem_simplexOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.mem_simplexOn

#check TopComb.Nerve.contractibleSpace_poly_simplexOn
/--
info: 'TopComb.Nerve.contractibleSpace_poly_simplexOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.contractibleSpace_poly_simplexOn

#check TopComb.Nerve.iInf_simplexOn
/--
info: 'TopComb.Nerve.iInf_simplexOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.iInf_simplexOn

#check TopComb.Nerve.fullSub_sup_simplexOn
/--
info: 'TopComb.Nerve.fullSub_sup_simplexOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.fullSub_sup_simplexOn

#check TopComb.Nerve.fullSub_inf_simplexOn
/--
info: 'TopComb.Nerve.fullSub_inf_simplexOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.fullSub_inf_simplexOn

#check TopComb.Nerve.isConnBelow_poly_sup_simplexOn_iff
/--
info: 'TopComb.Nerve.isConnBelow_poly_sup_simplexOn_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isConnBelow_poly_sup_simplexOn_iff

#check TopComb.Nerve.isConnBelow_poly_iff_of_fullSub
/--
info: 'TopComb.Nerve.isConnBelow_poly_iff_of_fullSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isConnBelow_poly_iff_of_fullSub

#check TopComb.Nerve.nonempty_homeomorph_poly_fullSub_face
/--
info: 'TopComb.Nerve.nonempty_homeomorph_poly_fullSub_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.nonempty_homeomorph_poly_fullSub_face

#check TopComb.Nerve.isConnBelow_poly_iff_nerve
/--
info: 'TopComb.Nerve.isConnBelow_poly_iff_nerve' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isConnBelow_poly_iff_nerve

#check TopComb.Nerve.connGE_realization_iff_nerve
/--
info: 'TopComb.Nerve.connGE_realization_iff_nerve' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.connGE_realization_iff_nerve

#check TopComb.Nerve.connGE_nerve_of_realization
/--
info: 'TopComb.Nerve.connGE_nerve_of_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.connGE_nerve_of_realization

#check TopComb.exists_homotopyEquiv_categoricalProduct
/--
info: 'TopComb.exists_homotopyEquiv_categoricalProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_categoricalProduct

#check TopComb.Nerve.maximalCoord
/--
info: 'TopComb.Nerve.maximalCoord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.maximalCoord

#check TopComb.Nerve.mem_maximalCoord
/--
info: 'TopComb.Nerve.mem_maximalCoord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.mem_maximalCoord

#check TopComb.Nerve.biInter_maximalCoord
/--
info: 'TopComb.Nerve.biInter_maximalCoord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.biInter_maximalCoord

#check TopComb.Nerve.isClosed_maximalCoord
/--
info: 'TopComb.Nerve.isClosed_maximalCoord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isClosed_maximalCoord

#check TopComb.Nerve.subset_support_of_mem_maximalCoord
/--
info: 'TopComb.Nerve.subset_support_of_mem_maximalCoord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.subset_support_of_mem_maximalCoord

#check TopComb.Nerve.maximalCoord_eq_empty
/--
info: 'TopComb.Nerve.maximalCoord_eq_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.maximalCoord_eq_empty

#check TopComb.Nerve.iUnion_maximalCoord
/--
info: 'TopComb.Nerve.iUnion_maximalCoord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.iUnion_maximalCoord

#check TopComb.Nerve.exists_contraction_maximalCoord
/--
info: 'TopComb.Nerve.exists_contraction_maximalCoord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_contraction_maximalCoord

#check TopComb.Nerve.contractibleSpace_maximalCoord
/--
info: 'TopComb.Nerve.contractibleSpace_maximalCoord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.contractibleSpace_maximalCoord

#check TopComb.Nerve.exists_ndrPair_maximalCoord
/--
info: 'TopComb.Nerve.exists_ndrPair_maximalCoord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_ndrPair_maximalCoord

#check TopComb.Nerve.hasHomotopyExtensionProperty_maximalCoord
/--
info: 'TopComb.Nerve.hasHomotopyExtensionProperty_maximalCoord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.hasHomotopyExtensionProperty_maximalCoord

#check TopComb.Nerve.exists_map_nerve_mapsTo_maximalCoord
/--
info: 'TopComb.Nerve.exists_map_nerve_mapsTo_maximalCoord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_map_nerve_mapsTo_maximalCoord

#check TopComb.Nerve.exists_homotopyEquiv_nerve_of_isClosed
/--
info: 'TopComb.Nerve.exists_homotopyEquiv_nerve_of_isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_homotopyEquiv_nerve_of_isClosed

#check TopComb.Nerve.nonempty_homotopyEquiv_nerve_of_subcomplexes
/--
info: 'TopComb.Nerve.nonempty_homotopyEquiv_nerve_of_subcomplexes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.nonempty_homotopyEquiv_nerve_of_subcomplexes

#check TopComb.isHomotopyEquivOn_iff
/--
info: 'TopComb.isHomotopyEquivOn_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomotopyEquivOn_iff

#check TopComb.IsHomotopyEquivOn.comp
/--
info: 'TopComb.IsHomotopyEquivOn.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHomotopyEquivOn.comp

#check TopComb.IsHomotopyEquivOn.of_comp_left
/--
info: 'TopComb.IsHomotopyEquivOn.of_comp_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHomotopyEquivOn.of_comp_left

#check TopComb.Nerve.coverCylinder
/--
info: 'TopComb.Nerve.coverCylinder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.coverCylinder

#check TopComb.Nerve.coverProj
/--
info: 'TopComb.Nerve.coverProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.coverProj

#check TopComb.Nerve.coverPiece
/--
info: 'TopComb.Nerve.coverPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.coverPiece

#check TopComb.Nerve.mem_coverPiece
/--
info: 'TopComb.Nerve.mem_coverPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.mem_coverPiece

#check TopComb.Nerve.biInter_coverPiece
/--
info: 'TopComb.Nerve.biInter_coverPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.biInter_coverPiece

#check TopComb.Nerve.isClosed_coverPiece
/--
info: 'TopComb.Nerve.isClosed_coverPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isClosed_coverPiece

#check TopComb.Nerve.iUnion_coverPiece
/--
info: 'TopComb.Nerve.iUnion_coverPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.iUnion_coverPiece

#check TopComb.Nerve.hasHomotopyExtensionProperty_coverPiece
/--
info: 'TopComb.Nerve.hasHomotopyExtensionProperty_coverPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.hasHomotopyExtensionProperty_coverPiece

#check TopComb.Nerve.isHomotopyEquivOn_coverProj
/--
info: 'TopComb.Nerve.isHomotopyEquivOn_coverProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isHomotopyEquivOn_coverProj

#check TopComb.Nerve.exists_homotopyEquiv_coverProj
/--
info: 'TopComb.Nerve.exists_homotopyEquiv_coverProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_homotopyEquiv_coverProj

#check TopComb.Nerve.exists_homotopyEquiv_of_isOpen_cover
/--
info: 'TopComb.Nerve.exists_homotopyEquiv_of_isOpen_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_homotopyEquiv_of_isOpen_cover

#check TopComb.Nerve.exists_homotopyEquiv_of_isOpen_union
/--
info: 'TopComb.Nerve.exists_homotopyEquiv_of_isOpen_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_homotopyEquiv_of_isOpen_union

#check TopComb.Nerve.nonempty_homotopyEquiv_nerve_of_isOpen_cover
/--
info: 'TopComb.Nerve.nonempty_homotopyEquiv_nerve_of_isOpen_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.nonempty_homotopyEquiv_nerve_of_isOpen_cover

#check TopComb.Nerve.contractibleSpace_of_forall_isOpen_eq_univ
/--
info: 'TopComb.Nerve.contractibleSpace_of_forall_isOpen_eq_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.contractibleSpace_of_forall_isOpen_eq_univ

#check TopComb.Nerve.eq_of_le_of_continuous_withUpperSet
/--
info: 'TopComb.Nerve.eq_of_le_of_continuous_withUpperSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.eq_of_le_of_continuous_withUpperSet

#check TopComb.Nerve.exists_openCover_isEmpty_homotopyEquiv_nerve
/--
info: 'TopComb.Nerve.exists_openCover_isEmpty_homotopyEquiv_nerve' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_openCover_isEmpty_homotopyEquiv_nerve
