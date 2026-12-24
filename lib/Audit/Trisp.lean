import TopComb.Trisp.Augmented
import TopComb.Trisp.GeneralizedSpace
import TopComb.Trisp.Map
import TopComb.Trisp.OfComplex

/-! Trisps: public statements and their transitive axioms. -/

#check TopComb.IsTrisp
/--
info: 'TopComb.IsTrisp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTrisp

#check TopComb.isTrisp_iff_δ
/--
info: 'TopComb.isTrisp_iff_δ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTrisp_iff_δ

#check TopComb.IsTrisp.of_nonsingular
/--
info: 'TopComb.IsTrisp.of_nonsingular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTrisp.of_nonsingular

#check TopComb.nonsingular_iff_injective_vertexAt
/--
info: 'TopComb.nonsingular_iff_injective_vertexAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonsingular_iff_injective_vertexAt

#check TopComb.GluingData.IsRegular.face_injective
/--
info: 'TopComb.GluingData.IsRegular.face_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsRegular.face_injective

#check TopComb.GluingData.toSSet
/--
info: 'TopComb.GluingData.toSSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.toSSet

#check TopComb.GluingData.mem_nonDegenerate_iff
/--
info: 'TopComb.GluingData.mem_nonDegenerate_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.mem_nonDegenerate_iff

#check TopComb.GluingData.nonDegenerateEquiv
/--
info: 'TopComb.GluingData.nonDegenerateEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.nonDegenerateEquiv

#check TopComb.GluingData.nonsingular_toSSet_iff
/--
info: 'TopComb.GluingData.nonsingular_toSSet_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.nonsingular_toSSet_iff

#check TopComb.GluingData.homEquiv
/--
info: 'TopComb.GluingData.homEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.homEquiv

#check TopComb.GluingData.adjunction
/--
info: 'TopComb.GluingData.adjunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.adjunction

#check TopComb.GluingData.ofFaces
/--
info: 'TopComb.GluingData.ofFaces' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.ofFaces

#check TopComb.gluingDataIso
/--
info: 'TopComb.gluingDataIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gluingDataIso

#check TopComb.gluingDataToSSetIso
/--
info: 'TopComb.gluingDataToSSetIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gluingDataToSSetIso

#check TopComb.gluingData_isRegular_iff
/--
info: 'TopComb.gluingData_isRegular_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gluingData_isRegular_iff

#check TopComb.isTrisp_iff_exists_gluingData
/--
info: 'TopComb.isTrisp_iff_exists_gluingData' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTrisp_iff_exists_gluingData

#check TopComb.gluingDataEquivalence
/--
info: 'TopComb.gluingDataEquivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gluingDataEquivalence

#check TopComb.GluingData.space_continuous_iff
/--
info: 'TopComb.GluingData.space_continuous_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.space_continuous_iff

#check TopComb.GluingData.spaceDesc
/--
info: 'TopComb.GluingData.spaceDesc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.spaceDesc

#check TopComb.GluingData.realizationHomeomorph
/--
info: 'TopComb.GluingData.realizationHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.realizationHomeomorph

#check TopComb.GluingData.realizationHomeomorph_point
/--
info: 'TopComb.GluingData.realizationHomeomorph_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.realizationHomeomorph_point

#check TopComb.GluingData.realizationHomeomorph_naturality
/--
info: 'TopComb.GluingData.realizationHomeomorph_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.realizationHomeomorph_naturality

#check TopComb.trispRealizationHomeomorph
/--
info: 'TopComb.trispRealizationHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trispRealizationHomeomorph

#check TopComb.trispRealizationHomeomorph_point
/--
info: 'TopComb.trispRealizationHomeomorph_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trispRealizationHomeomorph_point

#check TopComb.GluingData.cellEquiv
/--
info: 'TopComb.GluingData.cellEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.cellEquiv

#check TopComb.GluingData.isRegular_iff_injective_point
/--
info: 'TopComb.GluingData.isRegular_iff_injective_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.isRegular_iff_injective_point

#check TopComb.GluingData.TrispMap.equivHom
/--
info: 'TopComb.GluingData.TrispMap.equivHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.TrispMap.equivHom

#check TopComb.GluingData.TrispMap.toHom_comp
/--
info: 'TopComb.GluingData.TrispMap.toHom_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.TrispMap.toHom_comp

#check TopComb.GluingData.TrispMap.exists_iso_of_inverse
/--
info: 'TopComb.GluingData.TrispMap.exists_iso_of_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.TrispMap.exists_iso_of_inverse

#check TopComb.orderedSimplexEquiv
/--
info: 'TopComb.orderedSimplexEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orderedSimplexEquiv

#check TopComb.orderedSimplexEquiv_face
/--
info: 'TopComb.orderedSimplexEquiv_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orderedSimplexEquiv_face

#check TopComb.orderedRealizationHomeomorph
/--
info: 'TopComb.orderedRealizationHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orderedRealizationHomeomorph

#check TopComb.orderedRealizationHomeomorph_point
/--
info: 'TopComb.orderedRealizationHomeomorph_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orderedRealizationHomeomorph_point

#check TopComb.posetNerveRealizationHomeomorph
/--
info: 'TopComb.posetNerveRealizationHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.posetNerveRealizationHomeomorph

#check TopComb.GeneralizedComplex.facesOrderIso
/--
info: 'TopComb.GeneralizedComplex.facesOrderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeneralizedComplex.facesOrderIso

#check TopComb.GeneralizedComplex.gluing
/--
info: 'TopComb.GeneralizedComplex.gluing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeneralizedComplex.gluing

#check TopComb.GeneralizedComplex.gluing_isRegular
/--
info: 'TopComb.GeneralizedComplex.gluing_isRegular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeneralizedComplex.gluing_isRegular

#check TopComb.GeneralizedComplex.le_iff_exists_face
/--
info: 'TopComb.GeneralizedComplex.le_iff_exists_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeneralizedComplex.le_iff_exists_face

#check TopComb.GluingData.IsRegular.forget
/--
info: 'TopComb.GluingData.IsRegular.forget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsRegular.forget

#check TopComb.GeneralizedComplex.forgetGluingIso
/--
info: 'TopComb.GeneralizedComplex.forgetGluingIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeneralizedComplex.forgetGluingIso

#check TopComb.GeneralizedComplex.isEmpty_iso_twoEdges
/--
info: 'TopComb.GeneralizedComplex.isEmpty_iso_twoEdges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeneralizedComplex.isEmpty_iso_twoEdges

#check TopComb.GeneralizedComplex.spaceHomeomorph
/--
info: 'TopComb.GeneralizedComplex.spaceHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeneralizedComplex.spaceHomeomorph

#check TopComb.GeneralizedComplex.injective_cellPoint
/--
info: 'TopComb.GeneralizedComplex.injective_cellPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeneralizedComplex.injective_cellPoint

#check TopComb.GluingData.augmentUnique
/--
info: 'TopComb.GluingData.augmentUnique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.augmentUnique
