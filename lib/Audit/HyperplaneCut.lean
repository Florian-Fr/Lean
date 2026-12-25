module

import TopComb.HyperplaneCut.Euclidean
import TopComb.HyperplaneCut.Product

/-! # Axiom audit of the library: configurations that are not contained in one hyperplane

The exact sequence of the space of unordered configurations and the set of those that are not
contained in a hyperplane `{x₀ = c}`, with its Thom isomorphism (`pairEquiv`), the vanishing of the
Gysin map on transfers of products (`gysin_transfer_product`) and the injectivity of the
restriction for the plane (`restrict_plane_injective`).
Run with `lake env lean -DwarningAsError=true Audit/HyperplaneCut.lean`. -/

#check TopComb.HyperplaneCut.IsFinitePairCovering.singularCohomologyπ_transfer
/-- info: 'TopComb.HyperplaneCut.IsFinitePairCovering.singularCohomologyπ_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneCut.IsFinitePairCovering.singularCohomologyπ_transfer
#check TopComb.HyperplaneCut.IsFinitePairCovering.transfer_naturality
/-- info: 'TopComb.HyperplaneCut.IsFinitePairCovering.transfer_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneCut.IsFinitePairCovering.transfer_naturality
#check TopComb.HyperplaneCut.IsFinitePairCovering.transfer_pullbackCup
/-- info: 'TopComb.HyperplaneCut.IsFinitePairCovering.transfer_pullbackCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneCut.IsFinitePairCovering.transfer_pullbackCup
#check TopComb.HyperplaneCut.coveringTransfer_map
/-- info: 'TopComb.HyperplaneCut.coveringTransfer_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneCut.coveringTransfer_map
#check TopComb.HyperplaneCut.existsUnique_isThomClass
/-- info: 'TopComb.HyperplaneCut.existsUnique_isThomClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneCut.existsUnique_isThomClass
#check TopComb.HyperplaneCut.IsThomClass.bijective_pullbackCup
/-- info: 'TopComb.HyperplaneCut.IsThomClass.bijective_pullbackCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneCut.IsThomClass.bijective_pullbackCup
#check TopComb.HyperplaneCut.Pattern.isLocalProduct_normal
/-- info: 'TopComb.HyperplaneCut.Pattern.isLocalProduct_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneCut.Pattern.isLocalProduct_normal
#check TopComb.HyperplaneCut.Pattern.shift
/-- info: 'TopComb.HyperplaneCut.Pattern.shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneCut.Pattern.shift
#check TopComb.HyperplaneCut.Pattern.ker_restrict
/-- info: 'TopComb.HyperplaneCut.Pattern.ker_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneCut.Pattern.ker_restrict
#check TopComb.HyperplaneCut.Pattern.ker_gysin
/-- info: 'TopComb.HyperplaneCut.Pattern.ker_gysin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneCut.Pattern.ker_gysin
#check TopComb.HyperplaneCut.Pattern.ker_residue
/-- info: 'TopComb.HyperplaneCut.Pattern.ker_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneCut.Pattern.ker_residue
#check TopComb.HyperplaneCut.Pattern.gysin_naturality
/-- info: 'TopComb.HyperplaneCut.Pattern.gysin_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneCut.Pattern.gysin_naturality
#check TopComb.HyperplaneCut.Pattern.gysin_transfer
/-- info: 'TopComb.HyperplaneCut.Pattern.gysin_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneCut.Pattern.gysin_transfer
#check TopComb.HyperplaneCut.Pattern.gysin_transfer_block
/-- info: 'TopComb.HyperplaneCut.Pattern.gysin_transfer_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneCut.Pattern.gysin_transfer_block
#check TopComb.HyperplaneCut.Pattern.blockHomeomorph
/-- info: 'TopComb.HyperplaneCut.Pattern.blockHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneCut.Pattern.blockHomeomorph
#check TopComb.HyperplaneCut.Pattern.gysin_transfer_product
/-- info: 'TopComb.HyperplaneCut.Pattern.gysin_transfer_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneCut.Pattern.gysin_transfer_product
#check TopComb.HyperplaneCut.gysin_one_eq_zero
/-- info: 'TopComb.HyperplaneCut.gysin_one_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneCut.gysin_one_eq_zero
#check TopComb.HyperplaneCut.pairEquiv
/-- info: 'TopComb.HyperplaneCut.pairEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneCut.pairEquiv
#check TopComb.HyperplaneCut.gysinMap_apply
/-- info: 'TopComb.HyperplaneCut.gysinMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneCut.gysinMap_apply
#check TopComb.HyperplaneCut.ker_restrictConfigurations
/-- info: 'TopComb.HyperplaneCut.ker_restrictConfigurations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneCut.ker_restrictConfigurations
#check TopComb.HyperplaneCut.ker_gysinMap
/-- info: 'TopComb.HyperplaneCut.ker_gysinMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneCut.ker_gysinMap
#check TopComb.HyperplaneCut.ker_residueMap
/-- info: 'TopComb.HyperplaneCut.ker_residueMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneCut.ker_residueMap
#check TopComb.HyperplaneCut.restrictConfigurations_injective_codim
/-- info: 'TopComb.HyperplaneCut.restrictConfigurations_injective_codim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneCut.restrictConfigurations_injective_codim
#check TopComb.HyperplaneCut.restrict_plane_injective_of_ne
/-- info: 'TopComb.HyperplaneCut.restrict_plane_injective_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneCut.restrict_plane_injective_of_ne
#check TopComb.HyperplaneCut.restrict_plane_injective
/-- info: 'TopComb.HyperplaneCut.restrict_plane_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneCut.restrict_plane_injective
#check TopComb.HyperplaneCut.finrank_ker_restrictConfigurations_le
/-- info: 'TopComb.HyperplaneCut.finrank_ker_restrictConfigurations_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HyperplaneCut.finrank_ker_restrictConfigurations_le
