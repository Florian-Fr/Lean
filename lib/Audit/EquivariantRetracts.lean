module

import TopComb.EquivariantRetracts.SimplexExtension
import TopComb.EquivariantRetracts.LocallyConnected
import TopComb.EquivariantRetracts.Basic
import TopComb.EquivariantRetracts.Extension
import TopComb.EquivariantRetracts.Characterization
import TopComb.EquivariantRetracts.FiniteComplex
import TopComb.EquivariantRetracts.Products
import TopComb.EquivariantRetracts.SmoothManifolds

/-! # Axiom audit of Euclidean and equivariant neighborhood retracts

Prints the main definitions and results of `TopComb/EquivariantRetracts/` (Borsuk's theorem on
locally connected subsets of `ℝⁿ`, Jaworowski's characterization of `G`-ENRs, orbit spaces of
`G`-ENRs, finite `G`-complexes; after T. tom Dieck, *Transformation Groups*, Section II.8) and
checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
Run with
`lake env lean -DwarningAsError=true Audit/EquivariantRetracts.lean`. -/

#check @TopComb.IsLocallyConnBelow
/--
info: 'TopComb.IsLocallyConnBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyConnBelow

#check @TopComb.IsLocallyConnBelow.mono
/--
info: 'TopComb.IsLocallyConnBelow.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyConnBelow.mono

#check @TopComb.IsLocallyConnBelow.of_locallyContractibleSpace
/--
info: 'TopComb.IsLocallyConnBelow.of_locallyContractibleSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyConnBelow.of_locallyContractibleSpace

#check @TopComb.simplexFace
/--
info: 'TopComb.simplexFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexFace

#check @TopComb.isClosed_simplexFace
/--
info: 'TopComb.isClosed_simplexFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_simplexFace

#check @TopComb.simplexFace_mono
/--
info: 'TopComb.simplexFace_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexFace_mono

#check @TopComb.mem_simplexFace_erase
/--
info: 'TopComb.mem_simplexFace_erase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_simplexFace_erase

#check @TopComb.simplexFace_nonempty_of_mem
/--
info: 'TopComb.simplexFace_nonempty_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexFace_nonempty_of_mem

#check @TopComb.exists_extension_simplexFace
/--
info: 'TopComb.exists_extension_simplexFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_simplexFace

#check @TopComb.exists_simplexwise_map
/--
info: 'TopComb.exists_simplexwise_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_simplexwise_map

#check @TopComb.IsLocallyConnBelow.exists_retraction
/--
info: 'TopComb.IsLocallyConnBelow.exists_retraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyConnBelow.exists_retraction

#check @TopComb.isLocallyClosed_range_of_locallyCompactSpace
/--
info: 'TopComb.isLocallyClosed_range_of_locallyCompactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyClosed_range_of_locallyCompactSpace

#check @TopComb.IsLocallyConnBelow.isEuclideanNeighborhoodRetract
/--
info: 'TopComb.IsLocallyConnBelow.isEuclideanNeighborhoodRetract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyConnBelow.isEuclideanNeighborhoodRetract

#check @TopComb.IsEuclideanNeighborhoodRetract.locallyContractibleSpace
/--
info: 'TopComb.IsEuclideanNeighborhoodRetract.locallyContractibleSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEuclideanNeighborhoodRetract.locallyContractibleSpace

#check @TopComb.IsEuclideanNeighborhoodRetract.locallyCompactSpace
/--
info: 'TopComb.IsEuclideanNeighborhoodRetract.locallyCompactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEuclideanNeighborhoodRetract.locallyCompactSpace

#check @TopComb.isEuclideanNeighborhoodRetract_of_locallyContractibleSpace
/--
info: 'TopComb.isEuclideanNeighborhoodRetract_of_locallyContractibleSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEuclideanNeighborhoodRetract_of_locallyContractibleSpace

#check @TopComb.isEuclideanNeighborhoodRetract_iff
/--
info: 'TopComb.isEuclideanNeighborhoodRetract_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEuclideanNeighborhoodRetract_iff

#check @TopComb.IsENR
/--
info: 'TopComb.IsENR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR

#check @TopComb.IsGENR
/--
info: 'TopComb.IsGENR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR

#check @TopComb.isENR_iff
/--
info: 'TopComb.isENR_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isENR_iff

#check @TopComb.IsENR.metrizableSpace
/--
info: 'TopComb.IsENR.metrizableSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.metrizableSpace

#check @TopComb.IsENR.separableSpace
/--
info: 'TopComb.IsENR.separableSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.separableSpace

#check @TopComb.IsENR.locallyCompactSpace
/--
info: 'TopComb.IsENR.locallyCompactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.locallyCompactSpace

#check @TopComb.IsENR.exists_hasCoveringDimLE
/--
info: 'TopComb.IsENR.exists_hasCoveringDimLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.exists_hasCoveringDimLE

#check @TopComb.IsENR.locallyContractibleSpace
/--
info: 'TopComb.IsENR.locallyContractibleSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.locallyContractibleSpace

#check @TopComb.IsENR.of_homeomorph
/--
info: 'TopComb.IsENR.of_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.of_homeomorph

#check @TopComb.IsENR.of_retract
/--
info: 'TopComb.IsENR.of_retract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.of_retract

#check @TopComb.IsENR.exists_contraction
/--
info: 'TopComb.IsENR.exists_contraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.exists_contraction

#check @TopComb.IsENR.of_isOpen
/--
info: 'TopComb.IsENR.of_isOpen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.of_isOpen

#check @TopComb.IsGENR.isENR
/--
info: 'TopComb.IsGENR.isENR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.isENR

#check @TopComb.IsGENR.continuousSMul
/--
info: 'TopComb.IsGENR.continuousSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.continuousSMul

#check @TopComb.IsGENR.of_monoidHom
/--
info: 'TopComb.IsGENR.of_monoidHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.of_monoidHom

#check @TopComb.IsGENR.of_retract
/--
info: 'TopComb.IsGENR.of_retract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.of_retract

#check @TopComb.IsGENR.of_homeomorph
/--
info: 'TopComb.IsGENR.of_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.of_homeomorph

#check @TopComb.IsGENR.fixedPoints
/--
info: 'TopComb.IsGENR.fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.fixedPoints

#check @TopComb.IsGENR.finite_range_orbitTypeOf
/--
info: 'TopComb.IsGENR.finite_range_orbitTypeOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.finite_range_orbitTypeOf

#check @TopComb.IsENR.extendsOnSections
/--
info: 'TopComb.IsENR.extendsOnSections' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.extendsOnSections

#check @TopComb.exists_equivariant_extension_near
/--
info: 'TopComb.exists_equivariant_extension_near' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_extension_near

#check @TopComb.IsLocallyOrbitContractible
/--
info: 'TopComb.IsLocallyOrbitContractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyOrbitContractible

#check @TopComb.isLocallyOrbitContractible_of_fixedPoints
/--
info: 'TopComb.isLocallyOrbitContractible_of_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyOrbitContractible_of_fixedPoints

#check @TopComb.IsLocallyOrbitContractible.locallyContractibleSpace_fixedPoints
/--
info: 'TopComb.IsLocallyOrbitContractible.locallyContractibleSpace_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyOrbitContractible.locallyContractibleSpace_fixedPoints

#check @TopComb.IsLocallyOrbitContractible.locallyContractibleSpace_orbitSpace
/--
info: 'TopComb.IsLocallyOrbitContractible.locallyContractibleSpace_orbitSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyOrbitContractible.locallyContractibleSpace_orbitSpace

#check @TopComb.isGENR_of_isLocallyOrbitContractible
/--
info: 'TopComb.isGENR_of_isLocallyOrbitContractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGENR_of_isLocallyOrbitContractible

#check @TopComb.isGENR_iff
/--
info: 'TopComb.isGENR_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGENR_iff

#check @TopComb.IsGENR.isLocallyOrbitContractible
/--
info: 'TopComb.IsGENR.isLocallyOrbitContractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.isLocallyOrbitContractible

#check @TopComb.IsGENR.isENR_orbitSpace
/--
info: 'TopComb.IsGENR.isENR_orbitSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.isENR_orbitSpace

#check @TopComb.IsGENR.of_isClosed_of_forall_le
/--
info: 'TopComb.IsGENR.of_isClosed_of_forall_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.of_isClosed_of_forall_le

#check @TopComb.IsGENR.of_isOpen
/--
info: 'TopComb.IsGENR.of_isOpen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.of_isOpen

#check @TopComb.IsGENR.pointsOfTypeLE
/--
info: 'TopComb.IsGENR.pointsOfTypeLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.pointsOfTypeLE

#check @TopComb.IsGENR.pointsOfType
/--
info: 'TopComb.IsGENR.pointsOfType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.pointsOfType

#check @TopComb.isGENR_of_isPretransitive
/--
info: 'TopComb.isGENR_of_isPretransitive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGENR_of_isPretransitive

#check @TopComb.secondCountableTopology_of_surjective
/--
info: 'TopComb.secondCountableTopology_of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondCountableTopology_of_surjective

#check @TopComb.GCellAttachment.exists_radialPush
/--
info: 'TopComb.GCellAttachment.exists_radialPush' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.exists_radialPush

#check @TopComb.IsLocallyOrbitContractibleOn
/--
info: 'TopComb.IsLocallyOrbitContractibleOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyOrbitContractibleOn

#check @TopComb.isLocallyOrbitContractibleOn_univ_iff
/--
info: 'TopComb.isLocallyOrbitContractibleOn_univ_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyOrbitContractibleOn_univ_iff

#check @TopComb.IsLocallyOrbitContractibleOn.of_gCellAttachment
/--
info: 'TopComb.IsLocallyOrbitContractibleOn.of_gCellAttachment' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyOrbitContractibleOn.of_gCellAttachment

#check @TopComb.RelGCWComplex.exists_skeletonLT_eq
/--
info: 'TopComb.RelGCWComplex.exists_skeletonLT_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_skeletonLT_eq

#check @TopComb.RelGCWComplex.isLocallyOrbitContractibleOn
/--
info: 'TopComb.RelGCWComplex.isLocallyOrbitContractibleOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isLocallyOrbitContractibleOn

#check @TopComb.RelGCWComplex.compactSpace_metrizableSpace_of_finite
/--
info: 'TopComb.RelGCWComplex.compactSpace_metrizableSpace_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.compactSpace_metrizableSpace_of_finite

#check @TopComb.RelGCWComplex.isGENR_of_finite
/--
info: 'TopComb.RelGCWComplex.isGENR_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isGENR_of_finite

#check @TopComb.FiniteGComplex.isGENR
/--
info: 'TopComb.FiniteGComplex.isGENR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.isGENR

#check @TopComb.isENR_of_retraction
/--
info: 'TopComb.isENR_of_retraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isENR_of_retraction

#check @TopComb.IsENR.prod
/--
info: 'TopComb.IsENR.prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.prod

#check @TopComb.IsENR.sum
/--
info: 'TopComb.IsENR.sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.sum

#check @TopComb.stabilizer_prod_eq_inf
/--
info: 'TopComb.stabilizer_prod_eq_inf' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_prod_eq_inf

#check @TopComb.finite_range_orbitTypeOf_prod
/--
info: 'TopComb.finite_range_orbitTypeOf_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_range_orbitTypeOf_prod

#check @TopComb.IsGENR.prod
/--
info: 'TopComb.IsGENR.prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.prod

#check @TopComb.fixedSubMulActionSumHomeomorph
/--
info: 'TopComb.fixedSubMulActionSumHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedSubMulActionSumHomeomorph

#check @TopComb.IsGENR.sum
/--
info: 'TopComb.IsGENR.sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.sum

#check @TopComb.isGENR_of_trivial
/--
info: 'TopComb.isGENR_of_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGENR_of_trivial

#check @TopComb.IsLocallySmooth.isENR_fixedSubMulAction
/--
info: 'TopComb.IsLocallySmooth.isENR_fixedSubMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmooth.isENR_fixedSubMulAction

#check @TopComb.IsLocallySmooth.isGENR
/--
info: 'TopComb.IsLocallySmooth.isGENR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmooth.isGENR

#check @TopComb.hasCoveringDimLE_of_modelWithCorners
/--
info: 'TopComb.hasCoveringDimLE_of_modelWithCorners' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_of_modelWithCorners

#check @TopComb.isGENR_of_contMDiffSMul
/--
info: 'TopComb.isGENR_of_contMDiffSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGENR_of_contMDiffSMul
