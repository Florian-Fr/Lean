module

import TopComb.Buildings.GeneralLinear
import TopComb.Combinatorics.ComplexDictionary
import TopComb.FaceNumbers.EulerianPoset
import TopComb.Shelling.ThinPoset

/-! Comparison of the forms in which constructions on simplicial complexes occur in the library,
Eulerian complexes and Eulerian posets, shellable intervals of thin posets, and Bruhat
decompositions that separate the double cosets.
Each `#print axioms` is guarded to list at most Lean's three standard axioms. -/

#check @TopComb.FaceRing.restrictFaces_eq_induced
/--
info: 'TopComb.FaceRing.restrictFaces_eq_induced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.restrictFaces_eq_induced

#check @TopComb.Nerve.augFaces_fullSub
/--
info: 'TopComb.Nerve.augFaces_fullSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.augFaces_fullSub

#check @TopComb.chainComplex_eq_fullSub
/--
info: 'TopComb.chainComplex_eq_fullSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainComplex_eq_fullSub

#check @TopComb.FaceRing.linkFaces_of_subset
/--
info: 'TopComb.FaceRing.linkFaces_of_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.linkFaces_of_subset

#check @TopComb.FaceRing.linkFaces_empty
/--
info: 'TopComb.FaceRing.linkFaces_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.linkFaces_empty

#check @TopComb.Expansion.faceSet_eq_augFaces
/--
info: 'TopComb.Expansion.faceSet_eq_augFaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Expansion.faceSet_eq_augFaces

#check @TopComb.SetChain.cxFaces_eq_augFaces
/--
info: 'TopComb.SetChain.cxFaces_eq_augFaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.cxFaces_eq_augFaces

#check @TopComb.mem_leray_join_iff
/--
info: 'TopComb.mem_leray_join_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_leray_join_iff

#check @TopComb.leray_join_eq_image
/--
info: 'TopComb.leray_join_eq_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.leray_join_eq_image

#check @TopComb.SetChain.dualFaces_eq_alexanderDual
/--
info: 'TopComb.SetChain.dualFaces_eq_alexanderDual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.dualFaces_eq_alexanderDual

#check @TopComb.SetChain.dualFaces_eq_dualOn
/--
info: 'TopComb.SetChain.dualFaces_eq_dualOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.dualFaces_eq_dualOn

#check @TopComb.Nerve.exists_hasShelling_iff
/--
info: 'TopComb.Nerve.exists_hasShelling_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_hasShelling_iff

#check @TopComb.Stage.isPure_iff_isPure
/--
info: 'TopComb.Stage.isPure_iff_isPure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Stage.isPure_iff_isPure

#check @TopComb.LocalHomology.twoEdges_eq
/--
info: 'TopComb.LocalHomology.twoEdges_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.twoEdges_eq

#check @TopComb.FaceRing.disjointEdges_eq
/--
info: 'TopComb.FaceRing.disjointEdges_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.disjointEdges_eq

#check @TopComb.Smith.isAcyclic_iff_acyc
/--
info: 'TopComb.Smith.isAcyclic_iff_acyc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isAcyclic_iff_acyc

#check @TopComb.FaceNumbers.mu_eq_of_forall_sum_Icc
/--
info: 'TopComb.FaceNumbers.mu_eq_of_forall_sum_Icc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.mu_eq_of_forall_sum_Icc

#check @TopComb.FaceNumbers.mu_coe_coe
/--
info: 'TopComb.FaceNumbers.mu_coe_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.mu_coe_coe

#check @TopComb.FaceNumbers.mu_coe_top
/--
info: 'TopComb.FaceNumbers.mu_coe_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.mu_coe_top

#check @TopComb.FaceNumbers.isEulerianPoset_iff_isEulerianSphere
/--
info: 'TopComb.FaceNumbers.isEulerianPoset_iff_isEulerianSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.isEulerianPoset_iff_isEulerianSphere

#check @TopComb.isCombinatorialSphere_orderComplex_Ioo_of_isThinPoset
/--
info: 'TopComb.isCombinatorialSphere_orderComplex_Ioo_of_isThinPoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCombinatorialSphere_orderComplex_Ioo_of_isThinPoset

#check @TopComb.BruhatDecomposition.pos_eq_of_mem_doubleCoset
/--
info: 'TopComb.BruhatDecomposition.pos_eq_of_mem_doubleCoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BruhatDecomposition.pos_eq_of_mem_doubleCoset

#check @TopComb.BruhatDecomposition.pos_surjective
/--
info: 'TopComb.BruhatDecomposition.pos_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BruhatDecomposition.pos_surjective

#check @TopComb.BruhatDecomposition.SeparatesDoubleCosets.pos_eq_iff
/--
info: 'TopComb.BruhatDecomposition.SeparatesDoubleCosets.pos_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BruhatDecomposition.SeparatesDoubleCosets.pos_eq_iff

#check @TopComb.separatesDoubleCosets_bruhatDecompositionOfTitsSystem
/--
info: 'TopComb.separatesDoubleCosets_bruhatDecompositionOfTitsSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.separatesDoubleCosets_bruhatDecompositionOfTitsSystem

#check @TopComb.separatesDoubleCosets_glBruhatDecomposition
/--
info: 'TopComb.separatesDoubleCosets_glBruhatDecomposition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.separatesDoubleCosets_glBruhatDecomposition
