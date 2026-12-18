module

import TopComb.Homotopy.EuclideanRetractExtension
import TopComb.Dimension.RetractExtension
import TopComb.Dimension.SectionExtension
import TopComb.TransformationGroups.OneTypeExtension
import TopComb.TransformationGroups.UniversalBundle

/-! # Axiom audit of the library: Euclidean neighborhood retracts

Prints the statements on Euclidean neighborhood retracts (invariance under homeomorphisms, compact
polyhedra as Euclidean neighborhood retracts, Borsuk's homotopy extension theorem for maps into
them) and the forms of Lemmas II.9.1–II.9.4 and Theorem II.9.5 of Bredon's *Introduction to
Compact Transformation Groups* for compact Euclidean neighborhood retracts, and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/EuclideanRetract.lean`. -/

#check TopComb.IsEuclideanNeighborhoodRetract
/-- info: 'TopComb.IsEuclideanNeighborhoodRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEuclideanNeighborhoodRetract

#check TopComb.IsEuclideanNeighborhoodRetract.nonempty
/-- info: 'TopComb.IsEuclideanNeighborhoodRetract.nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEuclideanNeighborhoodRetract.nonempty

#check TopComb.IsEuclideanNeighborhoodRetract.of_isEmbedding
/-- info: 'TopComb.IsEuclideanNeighborhoodRetract.of_isEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEuclideanNeighborhoodRetract.of_isEmbedding

#check TopComb.IsEuclideanNeighborhoodRetract.of_homeomorph
/-- info: 'TopComb.IsEuclideanNeighborhoodRetract.of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEuclideanNeighborhoodRetract.of_homeomorph

#check TopComb.IsEuclideanNeighborhoodRetract.homeomorph_iff
/-- info: 'TopComb.IsEuclideanNeighborhoodRetract.homeomorph_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEuclideanNeighborhoodRetract.homeomorph_iff

#check TopComb.IsEuclideanNeighborhoodRetract.exists_thickening
/-- info: 'TopComb.IsEuclideanNeighborhoodRetract.exists_thickening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEuclideanNeighborhoodRetract.exists_thickening

#check TopComb.IsEuclideanNeighborhoodRetract.realization
/-- info: 'TopComb.IsEuclideanNeighborhoodRetract.realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEuclideanNeighborhoodRetract.realization

#check TopComb.IsEuclideanNeighborhoodRetract.of_homeomorph_realization
/-- info: 'TopComb.IsEuclideanNeighborhoodRetract.of_homeomorph_realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEuclideanNeighborhoodRetract.of_homeomorph_realization

#check TopComb.HomotopyExtension.exists_homotopy_extension_of_isEuclideanNeighborhoodRetract_of_normalSpace
/-- info: 'TopComb.HomotopyExtension.exists_homotopy_extension_of_isEuclideanNeighborhoodRetract_of_normalSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyExtension.exists_homotopy_extension_of_isEuclideanNeighborhoodRetract_of_normalSpace

#check TopComb.HomotopyExtension.exists_homotopy_extension_of_isEuclideanNeighborhoodRetract
/-- info: 'TopComb.HomotopyExtension.exists_homotopy_extension_of_isEuclideanNeighborhoodRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyExtension.exists_homotopy_extension_of_isEuclideanNeighborhoodRetract

#check TopComb.HomotopyExtension.exists_extension_of_homotopic_of_isEuclideanNeighborhoodRetract
/-- info: 'TopComb.HomotopyExtension.exists_extension_of_homotopic_of_isEuclideanNeighborhoodRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyExtension.exists_extension_of_homotopic_of_isEuclideanNeighborhoodRetract

#check TopComb.exists_partitionOfUnity_homotopic_comp_partitionNerveMapOn
/-- info: 'TopComb.exists_partitionOfUnity_homotopic_comp_partitionNerveMapOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_partitionOfUnity_homotopic_comp_partitionNerveMapOn

#check TopComb.exists_extension_of_hasCoveringDimLE_of_isEuclideanNeighborhoodRetract
/-- info: 'TopComb.exists_extension_of_hasCoveringDimLE_of_isEuclideanNeighborhoodRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_of_hasCoveringDimLE_of_isEuclideanNeighborhoodRetract

#check TopComb.exists_section_extension_of_hasCoveringDimLE_of_isEuclideanNeighborhoodRetract
/-- info: 'TopComb.exists_section_extension_of_hasCoveringDimLE_of_isEuclideanNeighborhoodRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_section_extension_of_hasCoveringDimLE_of_isEuclideanNeighborhoodRetract

#check TopComb.exists_equivariant_extension_of_isOrbitOfType_of_isEuclideanNeighborhoodRetract
/-- info: 'TopComb.exists_equivariant_extension_of_isOrbitOfType_of_isEuclideanNeighborhoodRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_extension_of_isOrbitOfType_of_isEuclideanNeighborhoodRetract

#check TopComb.exists_equivariant_extension_balancedProduct_of_isEuclideanNeighborhoodRetract
/-- info: 'TopComb.exists_equivariant_extension_balancedProduct_of_isEuclideanNeighborhoodRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_extension_balancedProduct_of_isEuclideanNeighborhoodRetract

#check TopComb.exists_equivariantMap_extension_balancedProduct_of_isEuclideanNeighborhoodRetract
/-- info: 'TopComb.exists_equivariantMap_extension_balancedProduct_of_isEuclideanNeighborhoodRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantMap_extension_balancedProduct_of_isEuclideanNeighborhoodRetract

#check TopComb.hasTypeExtensionProperty_balancedProduct_of_isEuclideanNeighborhoodRetract
/-- info: 'TopComb.hasTypeExtensionProperty_balancedProduct_of_isEuclideanNeighborhoodRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasTypeExtensionProperty_balancedProduct_of_isEuclideanNeighborhoodRetract

#check TopComb.exists_closedCone_extension_balancedProduct_of_isEuclideanNeighborhoodRetract
/-- info: 'TopComb.exists_closedCone_extension_balancedProduct_of_isEuclideanNeighborhoodRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_closedCone_extension_balancedProduct_of_isEuclideanNeighborhoodRetract

#check TopComb.isNUniversal_palaisJoin_balancedProduct_of_isEuclideanNeighborhoodRetract
/-- info: 'TopComb.isNUniversal_palaisJoin_balancedProduct_of_isEuclideanNeighborhoodRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNUniversal_palaisJoin_balancedProduct_of_isEuclideanNeighborhoodRetract
