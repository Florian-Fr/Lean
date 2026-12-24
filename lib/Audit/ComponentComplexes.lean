module

import TopComb.BurnsideRing.UniversalInvariants.ComponentGroup

/-! # Axiom audit of the universal additive group of finite `π(X)`-complexes

The definitions and results of `TopComb/BurnsideRing/UniversalInvariants/Component*.lean`: types of
points and cells of `π(X)`-spaces, finite pointed `π(X)`-complexes, their homotopy equivalences, and
the isomorphism `U(G; π(X)) ≅ U(G; X)`. Each `#print axioms` is guarded to list only Lean's three
standard axioms. -/

#check @TopComb.ComponentSpace.smul_mem_sub
/--
info: 'TopComb.ComponentSpace.smul_mem_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.smul_mem_sub

#check @TopComb.ComponentSpace.exists_smul_mem_of_hom
/--
info: 'TopComb.ComponentSpace.exists_smul_mem_of_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.exists_smul_mem_of_hom

#check @TopComb.ComponentSpace.HasType
/--
info: 'TopComb.ComponentSpace.HasType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.HasType

#check @TopComb.ComponentSpace.exists_hasType
/--
info: 'TopComb.ComponentSpace.exists_hasType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.exists_hasType

#check @TopComb.ComponentSpace.HasType.unique
/--
info: 'TopComb.ComponentSpace.HasType.unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.HasType.unique

#check @TopComb.ComponentSpace.eq_ofPoint_of_mem
/--
info: 'TopComb.ComponentSpace.eq_ofPoint_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.eq_ofPoint_of_mem

#check @TopComb.ComponentSpace.HasType.mk_le
/--
info: 'TopComb.ComponentSpace.HasType.mk_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.HasType.mk_le

#check @TopComb.ComponentSpace.HasType.exists_smul_mem_of_le
/--
info: 'TopComb.ComponentSpace.HasType.exists_smul_mem_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.HasType.exists_smul_mem_of_le

#check @TopComb.ComponentSpace.HasType.smul
/--
info: 'TopComb.ComponentSpace.HasType.smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.HasType.smul

#check @TopComb.ComponentSpace.hasType_smul_iff
/--
info: 'TopComb.ComponentSpace.hasType_smul_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.hasType_smul_iff

#check @TopComb.ComponentSpace.HasType.orbitType_eq
/--
info: 'TopComb.ComponentSpace.HasType.orbitType_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.HasType.orbitType_eq

#check @TopComb.ComponentSpace.IsMap.le_of_hasType
/--
info: 'TopComb.ComponentSpace.IsMap.le_of_hasType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.IsMap.le_of_hasType

#check @TopComb.ComponentSpace.mem_sub_of_forall
/--
info: 'TopComb.ComponentSpace.mem_sub_of_forall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.mem_sub_of_forall

#check @TopComb.ComponentSpace.isClosed_sub
/--
info: 'TopComb.ComponentSpace.isClosed_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.isClosed_sub

#check @TopComb.ComponentSpace.subset_sub_of_isPreconnected
/--
info: 'TopComb.ComponentSpace.subset_sub_of_isPreconnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.subset_sub_of_isPreconnected

#check @TopComb.ComponentSpace.finite_nontrivial
/--
info: 'TopComb.ComponentSpace.finite_nontrivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.finite_nontrivial

#check @TopComb.ComponentSpace.comap
/--
info: 'TopComb.ComponentSpace.comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.comap

#check @TopComb.ComponentSpace.mem_comap_sub_iff
/--
info: 'TopComb.ComponentSpace.mem_comap_sub_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.mem_comap_sub_iff

#check @TopComb.ComponentSpace.hasType_comap_iff
/--
info: 'TopComb.ComponentSpace.hasType_comap_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.hasType_comap_iff

#check @TopComb.CubeDisk.closure_norm_lt_one
/--
info: 'TopComb.CubeDisk.closure_norm_lt_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeDisk.closure_norm_lt_one

#check @TopComb.PointedFiniteGComplex.t2Space
/--
info: 'TopComb.PointedFiniteGComplex.t2Space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedFiniteGComplex.t2Space

#check @TopComb.PointedFiniteGComplex.compactSpace
/--
info: 'TopComb.PointedFiniteGComplex.compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedFiniteGComplex.compactSpace

#check @TopComb.ComponentSpace.collapseSpace
/--
info: 'TopComb.ComponentSpace.collapseSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.collapseSpace

#check @TopComb.ComponentSpace.mk_mem_collapseSpace_iff
/--
info: 'TopComb.ComponentSpace.mk_mem_collapseSpace_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.mk_mem_collapseSpace_iff

#check @TopComb.ComponentSpace.hasType_collapseSpace_iff
/--
info: 'TopComb.ComponentSpace.hasType_collapseSpace_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.hasType_collapseSpace_iff

#check @TopComb.PointedComponentComplex
/--
info: 'TopComb.PointedComponentComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex

#check @TopComb.PointedComponentComplex.toPointed
/--
info: 'TopComb.PointedComponentComplex.toPointed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.toPointed

#check @TopComb.PointedComponentComplex.ne_pt_of_mem_openCell
/--
info: 'TopComb.PointedComponentComplex.ne_pt_of_mem_openCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.ne_pt_of_mem_openCell

#check @TopComb.ComponentSpace.exists_attachmentObject
/--
info: 'TopComb.ComponentSpace.exists_attachmentObject' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.exists_attachmentObject

#check @TopComb.PointedComponentComplex.exists_cellObject
/--
info: 'TopComb.PointedComponentComplex.exists_cellObject' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.exists_cellObject

#check @TopComb.PointedComponentComplex.cellObject
/--
info: 'TopComb.PointedComponentComplex.cellObject' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.cellObject

#check @TopComb.PointedComponentComplex.cellObject_sub
/--
info: 'TopComb.PointedComponentComplex.cellObject_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.cellObject_sub

#check @TopComb.PointedComponentComplex.charMap_mem_sub
/--
info: 'TopComb.PointedComponentComplex.charMap_mem_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.charMap_mem_sub

#check @TopComb.PointedComponentComplex.cellClass
/--
info: 'TopComb.PointedComponentComplex.cellClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.cellClass

#check @TopComb.PointedComponentComplex.orbitType_cellClass
/--
info: 'TopComb.PointedComponentComplex.orbitType_cellClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.orbitType_cellClass

#check @TopComb.PointedComponentComplex.hasType_of_mem_openCell
/--
info: 'TopComb.PointedComponentComplex.hasType_of_mem_openCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.hasType_of_mem_openCell

#check @TopComb.PointedComponentComplex.eq_cellClass
/--
info: 'TopComb.PointedComponentComplex.eq_cellClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.eq_cellClass

#check @TopComb.PointedComponentComplex.le_of_mem_closedCell
/--
info: 'TopComb.PointedComponentComplex.le_of_mem_closedCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.le_of_mem_closedCell

#check @TopComb.PointedComponentComplex.exists_mem_openCell
/--
info: 'TopComb.PointedComponentComplex.exists_mem_openCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.exists_mem_openCell

#check @TopComb.PointedComponentComplex.isSubcomplex_ofUpper
/--
info: 'TopComb.PointedComponentComplex.isSubcomplex_ofUpper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.isSubcomplex_ofUpper

#check @TopComb.PointedComponentComplex.subcomplexSpace
/--
info: 'TopComb.PointedComponentComplex.subcomplexSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.subcomplexSpace

#check @TopComb.PointedComponentComplex.subcomplex
/--
info: 'TopComb.PointedComponentComplex.subcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.subcomplex

#check @TopComb.PointedComponentComplex.toPointed_sub
/--
info: 'TopComb.PointedComponentComplex.toPointed_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.toPointed_sub

#check @TopComb.PointedComponentComplex.mem_sub_sub_iff
/--
info: 'TopComb.PointedComponentComplex.mem_sub_sub_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.mem_sub_sub_iff

#check @TopComb.PointedComponentComplex.hasType_sub_iff
/--
info: 'TopComb.PointedComponentComplex.hasType_sub_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.hasType_sub_iff

#check @TopComb.PointedComponentComplex.quotSpace
/--
info: 'TopComb.PointedComponentComplex.quotSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.quotSpace

#check @TopComb.PointedComponentComplex.quot
/--
info: 'TopComb.PointedComponentComplex.quot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.quot

#check @TopComb.PointedComponentComplex.toPointed_quot
/--
info: 'TopComb.PointedComponentComplex.toPointed_quot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.toPointed_quot

#check @TopComb.PointedComponentComplex.hasType_quot_iff
/--
info: 'TopComb.PointedComponentComplex.hasType_quot_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.hasType_quot_iff

#check @TopComb.PointedComponentComplex.cellSum
/--
info: 'TopComb.PointedComponentComplex.cellSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.cellSum

#check @TopComb.PointedComponentComplex.cellSum_eq_sum
/--
info: 'TopComb.PointedComponentComplex.cellSum_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.cellSum_eq_sum

#check @TopComb.PointedComponentComplex.exists_cellsEquiv_sub
/--
info: 'TopComb.PointedComponentComplex.exists_cellsEquiv_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.exists_cellsEquiv_sub

#check @TopComb.PointedComponentComplex.exists_cellsEquiv_quot
/--
info: 'TopComb.PointedComponentComplex.exists_cellsEquiv_quot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.exists_cellsEquiv_quot

#check @TopComb.PointedComponentComplex.cellSum_eq_sub_add_quot
/--
info: 'TopComb.PointedComponentComplex.cellSum_eq_sub_add_quot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.cellSum_eq_sub_add_quot

#check @TopComb.PointedComponentComplex.cellSum_sub_ofUpper
/--
info: 'TopComb.PointedComponentComplex.cellSum_sub_ofUpper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.cellSum_sub_ofUpper

#check @TopComb.ComponentSpace.Homotopic
/--
info: 'TopComb.ComponentSpace.Homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.Homotopic

#check @TopComb.ComponentSpace.HomotopyEquivalent
/--
info: 'TopComb.ComponentSpace.HomotopyEquivalent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.HomotopyEquivalent

#check @TopComb.ComponentSpace.IsMap.id
/--
info: 'TopComb.ComponentSpace.IsMap.id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.IsMap.id

#check @TopComb.ComponentSpace.IsMap.comp
/--
info: 'TopComb.ComponentSpace.IsMap.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.IsMap.comp

#check @TopComb.ComponentSpace.Homotopic.refl
/--
info: 'TopComb.ComponentSpace.Homotopic.refl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.Homotopic.refl

#check @TopComb.ComponentSpace.Homotopic.trans
/--
info: 'TopComb.ComponentSpace.Homotopic.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.Homotopic.trans

#check @TopComb.ComponentSpace.Homotopic.comp
/--
info: 'TopComb.ComponentSpace.Homotopic.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.Homotopic.comp

#check @TopComb.ComponentSpace.homotopyEquivalent_equivalence
/--
info: 'TopComb.ComponentSpace.homotopyEquivalent_equivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.homotopyEquivalent_equivalence

#check @TopComb.ComponentSpace.HomotopyEquivalent.of_inverse
/--
info: 'TopComb.ComponentSpace.HomotopyEquivalent.of_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.HomotopyEquivalent.of_inverse

#check @TopComb.ComponentSpace.HomotopyEquivalent.of_contraction
/--
info: 'TopComb.ComponentSpace.HomotopyEquivalent.of_contraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.HomotopyEquivalent.of_contraction

#check @TopComb.ComponentSpace.smul_mem_sub_of_mem
/--
info: 'TopComb.ComponentSpace.smul_mem_sub_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentSpace.smul_mem_sub_of_mem

#check @TopComb.PointedComponentComplex.mapsTo_ofUpper
/--
info: 'TopComb.PointedComponentComplex.mapsTo_ofUpper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.mapsTo_ofUpper

#check @TopComb.PointedComponentComplex.sub_ofUpper_homotopyEquivalent
/--
info: 'TopComb.PointedComponentComplex.sub_ofUpper_homotopyEquivalent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.sub_ofUpper_homotopyEquivalent

#check @TopComb.PointedComponentComplex.cellNumber
/--
info: 'TopComb.PointedComponentComplex.cellNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.cellNumber

#check @TopComb.PointedComponentComplex.cellSum_eq_finsum
/--
info: 'TopComb.PointedComponentComplex.cellSum_eq_finsum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.cellSum_eq_finsum

#check @TopComb.ComponentClass.isClosed_out_orbitType
/--
info: 'TopComb.ComponentClass.isClosed_out_orbitType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentClass.isClosed_out_orbitType

#check @TopComb.ComponentClass.isUpperSet_gt
/--
info: 'TopComb.ComponentClass.isUpperSet_gt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentClass.isUpperSet_gt

#check @TopComb.PointedComponentComplex.cellNumber_smul_eq
/--
info: 'TopComb.PointedComponentComplex.cellNumber_smul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.cellNumber_smul_eq

#check @TopComb.PointedComponentComplex.cellNumber_congr
/--
info: 'TopComb.PointedComponentComplex.cellNumber_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.cellNumber_congr

#check @TopComb.PointedComponentComplex.cellSum_congr_of_homotopyEquivalent
/--
info: 'TopComb.PointedComponentComplex.cellSum_congr_of_homotopyEquivalent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.cellSum_congr_of_homotopyEquivalent

#check @TopComb.PointedComponentComplex.HasSingleCell
/--
info: 'TopComb.PointedComponentComplex.HasSingleCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.HasSingleCell

#check @TopComb.PointedComponentComplex.HasSingleCell.exists_attachment
/--
info: 'TopComb.PointedComponentComplex.HasSingleCell.exists_attachment' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.HasSingleCell.exists_attachment

#check @TopComb.PointedComponentComplex.mapsTo_of_attachment
/--
info: 'TopComb.PointedComponentComplex.mapsTo_of_attachment' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.mapsTo_of_attachment

#check @TopComb.PointedComponentComplex.HasSingleCell.homotopyEquivalent
/--
info: 'TopComb.PointedComponentComplex.HasSingleCell.homotopyEquivalent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.HasSingleCell.homotopyEquivalent

#check @TopComb.PointedComponentComplex.HasSingleCell.cellSum_eq
/--
info: 'TopComb.PointedComponentComplex.HasSingleCell.cellSum_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.HasSingleCell.cellSum_eq

#check @TopComb.PointedComponentComplex.hasSingleCell_subcomplex
/--
info: 'TopComb.PointedComponentComplex.hasSingleCell_subcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.hasSingleCell_subcomplex

#check @TopComb.PointedComponentComplex.hasSingleCell_quot
/--
info: 'TopComb.PointedComponentComplex.hasSingleCell_quot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.hasSingleCell_quot

#check @TopComb.PointedComponentComplex.coneSpace
/--
info: 'TopComb.PointedComponentComplex.coneSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.coneSpace

#check @TopComb.PointedComponentComplex.cone
/--
info: 'TopComb.PointedComponentComplex.cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.cone

#check @TopComb.PointedComponentComplex.hasType_cone_iff
/--
info: 'TopComb.PointedComponentComplex.hasType_cone_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.hasType_cone_iff

#check @TopComb.PointedComponentComplex.mk_mem_cone_sub_iff
/--
info: 'TopComb.PointedComponentComplex.mk_mem_cone_sub_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.mk_mem_cone_sub_iff

#check @TopComb.PointedComponentComplex.cone_homotopyEquivalent_point
/--
info: 'TopComb.PointedComponentComplex.cone_homotopyEquivalent_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.cone_homotopyEquivalent_point

#check @TopComb.PointedComponentComplex.HasSingleCell.exists_cone
/--
info: 'TopComb.PointedComponentComplex.HasSingleCell.exists_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.HasSingleCell.exists_cone

#check @TopComb.PointedComponentComplex.exists_removeCell
/--
info: 'TopComb.PointedComponentComplex.exists_removeCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.exists_removeCell

#check @TopComb.FiniteGComplex.isLocallyConstant_fixedPointComponent
/--
info: 'TopComb.FiniteGComplex.isLocallyConstant_fixedPointComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.isLocallyConstant_fixedPointComponent

#check @TopComb.FiniteGComplex.plusSpace
/--
info: 'TopComb.FiniteGComplex.plusSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.plusSpace

#check @TopComb.FiniteGComplex.plusOver
/--
info: 'TopComb.FiniteGComplex.plusOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.plusOver

#check @TopComb.FiniteGComplex.mk_mem_plusOver_sub_iff
/--
info: 'TopComb.FiniteGComplex.mk_mem_plusOver_sub_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.mk_mem_plusOver_sub_iff

#check @TopComb.FiniteGComplex.hasType_plusOver
/--
info: 'TopComb.FiniteGComplex.hasType_plusOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.hasType_plusOver

#check @TopComb.FiniteGComplex.cellSum_plusOver
/--
info: 'TopComb.FiniteGComplex.cellSum_plusOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.cellSum_plusOver

#check @TopComb.hasSingleCell_plusOver_orbit
/--
info: 'TopComb.hasSingleCell_plusOver_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasSingleCell_plusOver_orbit

#check @TopComb.PointedComponentComplex.exists_hasSingleCell
/--
info: 'TopComb.PointedComponentComplex.exists_hasSingleCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.exists_hasSingleCell

#check @TopComb.PointedComponentComplex.exists_characteristicMap
/--
info: 'TopComb.PointedComponentComplex.exists_characteristicMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.exists_characteristicMap

#check @TopComb.ComponentAdditiveInvariant
/--
info: 'TopComb.ComponentAdditiveInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveInvariant

#check @TopComb.ComponentAdditiveInvariant.ext
/--
info: 'TopComb.ComponentAdditiveInvariant.ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveInvariant.ext

#check @TopComb.ComponentAdditiveInvariant.eq_add
/--
info: 'TopComb.ComponentAdditiveInvariant.eq_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveInvariant.eq_add

#check @TopComb.ComponentAdditiveInvariant.map
/--
info: 'TopComb.ComponentAdditiveInvariant.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveInvariant.map

#check @TopComb.ComponentAdditiveInvariant.eq_zero_of_point
/--
info: 'TopComb.ComponentAdditiveInvariant.eq_zero_of_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveInvariant.eq_zero_of_point

#check @TopComb.ComponentAdditiveInvariant.orbitValue
/--
info: 'TopComb.ComponentAdditiveInvariant.orbitValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveInvariant.orbitValue

#check @TopComb.ComponentAdditiveInvariant.eq_of_hasSingleCell
/--
info: 'TopComb.ComponentAdditiveInvariant.eq_of_hasSingleCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveInvariant.eq_of_hasSingleCell

#check @TopComb.ComponentAdditiveInvariant.eq_cellSum
/--
info: 'TopComb.ComponentAdditiveInvariant.eq_cellSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveInvariant.eq_cellSum

#check @TopComb.ComponentAdditiveInvariant.orbitValue_ofPoint
/--
info: 'TopComb.ComponentAdditiveInvariant.orbitValue_ofPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveInvariant.orbitValue_ofPoint

#check @TopComb.ComponentAdditiveInvariant.ext_orbit
/--
info: 'TopComb.ComponentAdditiveInvariant.ext_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveInvariant.ext_orbit

#check @TopComb.cellSumInvariant
/--
info: 'TopComb.cellSumInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellSumInvariant

#check @TopComb.PointedComponentComplex.homotopySetoid
/--
info: 'TopComb.PointedComponentComplex.homotopySetoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedComponentComplex.homotopySetoid

#check @TopComb.componentAdditivityRelations
/--
info: 'TopComb.componentAdditivityRelations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.componentAdditivityRelations

#check @TopComb.ComponentAdditiveGroup
/--
info: 'TopComb.ComponentAdditiveGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveGroup

#check @TopComb.ComponentAdditiveGroup.mkHom
/--
info: 'TopComb.ComponentAdditiveGroup.mkHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveGroup.mkHom

#check @TopComb.ComponentAdditiveGroup.of
/--
info: 'TopComb.ComponentAdditiveGroup.of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveGroup.of

#check @TopComb.ComponentAdditiveGroup.lift
/--
info: 'TopComb.ComponentAdditiveGroup.lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveGroup.lift

#check @TopComb.ComponentAdditiveGroup.lift_of
/--
info: 'TopComb.ComponentAdditiveGroup.lift_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveGroup.lift_of

#check @TopComb.ComponentAdditiveGroup.hom_ext
/--
info: 'TopComb.ComponentAdditiveGroup.hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveGroup.hom_ext

#check @TopComb.ComponentAdditiveGroup.existsUnique_lift
/--
info: 'TopComb.ComponentAdditiveGroup.existsUnique_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveGroup.existsUnique_lift

#check @TopComb.ComponentAdditiveGroup.orbitClass
/--
info: 'TopComb.ComponentAdditiveGroup.orbitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveGroup.orbitClass

#check @TopComb.ComponentAdditiveGroup.orbitClass_ofPoint
/--
info: 'TopComb.ComponentAdditiveGroup.orbitClass_ofPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveGroup.orbitClass_ofPoint

#check @TopComb.ComponentAdditiveGroup.of_eq_cellSum
/--
info: 'TopComb.ComponentAdditiveGroup.of_eq_cellSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveGroup.of_eq_cellSum

#check @TopComb.ComponentAdditiveGroup.toOver
/--
info: 'TopComb.ComponentAdditiveGroup.toOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveGroup.toOver

#check @TopComb.ComponentAdditiveGroup.ofOver
/--
info: 'TopComb.ComponentAdditiveGroup.ofOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveGroup.ofOver

#check @TopComb.ComponentAdditiveGroup.ofOver_orbitClass
/--
info: 'TopComb.ComponentAdditiveGroup.ofOver_orbitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveGroup.ofOver_orbitClass

#check @TopComb.ComponentAdditiveGroup.toOver_of
/--
info: 'TopComb.ComponentAdditiveGroup.toOver_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveGroup.toOver_of

#check @TopComb.ComponentAdditiveGroup.toOver_orbitClass
/--
info: 'TopComb.ComponentAdditiveGroup.toOver_orbitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveGroup.toOver_orbitClass

#check @TopComb.ComponentAdditiveGroup.equivOver
/--
info: 'TopComb.ComponentAdditiveGroup.equivOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveGroup.equivOver

#check @TopComb.ComponentAdditiveGroup.equivOver_orbitClass
/--
info: 'TopComb.ComponentAdditiveGroup.equivOver_orbitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveGroup.equivOver_orbitClass

#check @TopComb.ComponentAdditiveGroup.equivOver_of
/--
info: 'TopComb.ComponentAdditiveGroup.equivOver_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveGroup.equivOver_of

#check @TopComb.ComponentAdditiveGroup.equivOver_plusOver
/--
info: 'TopComb.ComponentAdditiveGroup.equivOver_plusOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveGroup.equivOver_plusOver

#check @TopComb.ComponentAdditiveGroup.basis
/--
info: 'TopComb.ComponentAdditiveGroup.basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveGroup.basis

#check @TopComb.ComponentAdditiveGroup.basis_apply
/--
info: 'TopComb.ComponentAdditiveGroup.basis_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentAdditiveGroup.basis_apply
