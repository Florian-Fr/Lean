module

import TopComb.Arrangement.OrlikSolomonAlgebra.Overview

/-! # Axiom audit of the library: Orlik–Solomon algebras

Prints the principal statements of `TopComb/Arrangement/OrlikSolomonAlgebra/` and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/OrlikSolomonAlgebras.lean`. The file
imports only the entry module of these results, not the root `TopComb`. -/

#check TopComb.isNBC_iff_forall_notMem_closure
/-- info: 'TopComb.isNBC_iff_forall_notMem_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNBC_iff_forall_notMem_closure

#check TopComb.isNBC_delete_iff
/-- info: 'TopComb.isNBC_delete_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNBC_delete_iff

#check TopComb.isNBC_contract_iff
/-- info: 'TopComb.isNBC_contract_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNBC_contract_iff

#check TopComb.isPure_brokenCircuitComplex
/-- info: 'TopComb.isPure_brokenCircuitComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPure_brokenCircuitComplex

#check TopComb.isCone_brokenCircuitComplex
/-- info: 'TopComb.isCone_brokenCircuitComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCone_brokenCircuitComplex

#check TopComb.isVertexDecomposable_brokenCircuitComplex
/-- info: 'TopComb.isVertexDecomposable_brokenCircuitComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isVertexDecomposable_brokenCircuitComplex

#check TopComb.isShellable_brokenCircuitComplex
/-- info: 'TopComb.isShellable_brokenCircuitComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShellable_brokenCircuitComplex

#check TopComb.reducedEulerChar_brokenCircuitComplex
/-- info: 'TopComb.reducedEulerChar_brokenCircuitComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedEulerChar_brokenCircuitComplex

#check TopComb.matroidCharPoly_eq_sum_nbcSets
/-- info: 'TopComb.matroidCharPoly_eq_sum_nbcSets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.matroidCharPoly_eq_sum_nbcSets

#check TopComb.coeff_matroidCharPoly
/-- info: 'TopComb.coeff_matroidCharPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coeff_matroidCharPoly

#check TopComb.AffineArrangement.charPoly_centralForms_eq_sum_nbcSets
/-- info: 'TopComb.AffineArrangement.charPoly_centralForms_eq_sum_nbcSets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.charPoly_centralForms_eq_sum_nbcSets

#check TopComb.AffineArrangement.coeff_charPoly_eq_card_nbcSets
/-- info: 'TopComb.AffineArrangement.coeff_charPoly_eq_card_nbcSets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.coeff_charPoly_eq_card_nbcSets

#check TopComb.AffineArrangement.card_coloring_eq_sum_nbcSets
/-- info: 'TopComb.AffineArrangement.card_coloring_eq_sum_nbcSets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.card_coloring_eq_sum_nbcSets

#check TopComb.OrlikSolomon.elementAlgebraEquiv
/-- info: 'TopComb.OrlikSolomon.elementAlgebraEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.elementAlgebraEquiv

#check TopComb.OrlikSolomon.derivation_eq_zero_iff
/-- info: 'TopComb.OrlikSolomon.derivation_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.derivation_eq_zero_iff

#check TopComb.OrlikSolomon.nbcBasis
/-- info: 'TopComb.OrlikSolomon.nbcBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.nbcBasis

#check TopComb.OrlikSolomon.finrank_orlikSolomonPiece
/-- info: 'TopComb.OrlikSolomon.finrank_orlikSolomonPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.finrank_orlikSolomonPiece

#check TopComb.OrlikSolomon.free_orlikSolomonAlgebra
/-- info: 'TopComb.OrlikSolomon.free_orlikSolomonAlgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.free_orlikSolomonAlgebra

#check TopComb.OrlikSolomon.free_orlikSolomonPiece
/-- info: 'TopComb.OrlikSolomon.free_orlikSolomonPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.free_orlikSolomonPiece

#check TopComb.OrlikSolomon.isInternal_flatPiece
/-- info: 'TopComb.OrlikSolomon.isInternal_flatPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.isInternal_flatPiece

#check TopComb.OrlikSolomon.mul_mem_flatPiece
/-- info: 'TopComb.OrlikSolomon.mul_mem_flatPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.mul_mem_flatPiece

#check TopComb.OrlikSolomon.elementPiece_eq_iSup_flatPiece
/-- info: 'TopComb.OrlikSolomon.elementPiece_eq_iSup_flatPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.elementPiece_eq_iSup_flatPiece

#check TopComb.OrlikSolomon.flatBasis
/-- info: 'TopComb.OrlikSolomon.flatBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.flatBasis

#check TopComb.OrlikSolomon.mu_eq_card_nbcSets
/-- info: 'TopComb.OrlikSolomon.mu_eq_card_nbcSets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.mu_eq_card_nbcSets

#check TopComb.OrlikSolomon.natAbs_mu_eq_finrank
/-- info: 'TopComb.OrlikSolomon.natAbs_mu_eq_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.natAbs_mu_eq_finrank

#check TopComb.OrlikSolomon.injective_deletionHom
/-- info: 'TopComb.OrlikSolomon.injective_deletionHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.injective_deletionHom

#check TopComb.OrlikSolomon.exact_deletionHom_restrictionMap
/-- info: 'TopComb.OrlikSolomon.exact_deletionHom_restrictionMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.exact_deletionHom_restrictionMap

#check TopComb.OrlikSolomon.surjective_restrictionMap
/-- info: 'TopComb.OrlikSolomon.surjective_restrictionMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.surjective_restrictionMap

#check TopComb.OrlikSolomon.mem_reducedAlgebra_iff
/-- info: 'TopComb.OrlikSolomon.mem_reducedAlgebra_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.mem_reducedAlgebra_iff

#check TopComb.OrlikSolomon.mem_reducedAlgebra_iff_exists
/-- info: 'TopComb.OrlikSolomon.mem_reducedAlgebra_iff_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.mem_reducedAlgebra_iff_exists

#check TopComb.OrlikSolomon.reducedProdEquiv
/-- info: 'TopComb.OrlikSolomon.reducedProdEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.reducedProdEquiv

#check TopComb.OrlikSolomon.reducedBasis
/-- info: 'TopComb.OrlikSolomon.reducedBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.reducedBasis

#check TopComb.OrlikSolomon.finrank_reducedAlgebra
/-- info: 'TopComb.OrlikSolomon.finrank_reducedAlgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.finrank_reducedAlgebra

#check TopComb.OrlikSolomon.matroidCharPoly_eq_mul
/-- info: 'TopComb.OrlikSolomon.matroidCharPoly_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.matroidCharPoly_eq_mul

#check TopComb.AffineArrangement.nonempty_cohomologyGroup_prod_equiv
/-- info: 'TopComb.AffineArrangement.nonempty_cohomologyGroup_prod_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.nonempty_cohomologyGroup_prod_equiv

#check TopComb.exists_torus_functional
/-- info: 'TopComb.exists_torus_functional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_torus_functional

#check TopComb.OrlikSolomon.complementHom_exteriorBoundary
/-- info: 'TopComb.OrlikSolomon.complementHom_exteriorBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.complementHom_exteriorBoundary

#check TopComb.OrlikSolomon.bijective_toComplementRing
/-- info: 'TopComb.OrlikSolomon.bijective_toComplementRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.bijective_toComplementRing

#check TopComb.OrlikSolomon.complementRingEquiv
/-- info: 'TopComb.OrlikSolomon.complementRingEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.complementRingEquiv

#check TopComb.OrlikSolomon.complementRingEquiv_generator
/-- info: 'TopComb.OrlikSolomon.complementRingEquiv_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.complementRingEquiv_generator

#check TopComb.OrlikSolomon.map_orlikSolomonPiece_complementRingEquiv
/-- info: 'TopComb.OrlikSolomon.map_orlikSolomonPiece_complementRingEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.map_orlikSolomonPiece_complementRingEquiv

#check TopComb.OrlikSolomon.free_cohomologyGroup_complement
/-- info: 'TopComb.OrlikSolomon.free_cohomologyGroup_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.free_cohomologyGroup_complement

#check TopComb.OrlikSolomon.finrank_cohomologyGroup_complement
/-- info: 'TopComb.OrlikSolomon.finrank_cohomologyGroup_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.finrank_cohomologyGroup_complement

#check TopComb.OrlikSolomon.adjoin_hyperplaneClass
/-- info: 'TopComb.OrlikSolomon.adjoin_hyperplaneClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.adjoin_hyperplaneClass

#check TopComb.OrlikSolomon.flatsEquiv
/-- info: 'TopComb.OrlikSolomon.flatsEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.flatsEquiv

#check TopComb.OrlikSolomon.hyperplaneRingEquiv
/-- info: 'TopComb.OrlikSolomon.hyperplaneRingEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.hyperplaneRingEquiv

#check TopComb.OrlikSolomon.hyperplaneRingEquiv_generator
/-- info: 'TopComb.OrlikSolomon.hyperplaneRingEquiv_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.hyperplaneRingEquiv_generator

#check TopComb.OrlikSolomon.intersectionLatticeRingEquiv
/-- info: 'TopComb.OrlikSolomon.intersectionLatticeRingEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.intersectionLatticeRingEquiv

#check TopComb.OrlikSolomon.isNBC_braid
/-- info: 'TopComb.OrlikSolomon.isNBC_braid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.isNBC_braid

#check TopComb.OrlikSolomon.arnoldElementEquiv
/-- info: 'TopComb.OrlikSolomon.arnoldElementEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.arnoldElementEquiv

#check TopComb.OrlikSolomon.arnoldRingEquiv
/-- info: 'TopComb.OrlikSolomon.arnoldRingEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.arnoldRingEquiv

#check TopComb.OrlikSolomon.arnoldRingEquiv_gen
/-- info: 'TopComb.OrlikSolomon.arnoldRingEquiv_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.arnoldRingEquiv_gen

#check TopComb.OrlikSolomon.pairClass_relation
/-- info: 'TopComb.OrlikSolomon.pairClass_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.pairClass_relation

#check TopComb.OrlikSolomon.free_cohomologyGroup_orderedConfiguration
/-- info: 'TopComb.OrlikSolomon.free_cohomologyGroup_orderedConfiguration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.free_cohomologyGroup_orderedConfiguration

#check TopComb.OrlikSolomon.finrank_cohomologyGroup_orderedConfiguration
/-- info: 'TopComb.OrlikSolomon.finrank_cohomologyGroup_orderedConfiguration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.finrank_cohomologyGroup_orderedConfiguration

#check TopComb.OrlikSolomon.finrank_cohomologyGroup_orderedConfiguration_three
/-- info: 'TopComb.OrlikSolomon.finrank_cohomologyGroup_orderedConfiguration_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.finrank_cohomologyGroup_orderedConfiguration_three

#check TopComb.OrlikSolomon.logClass_mul
/-- info: 'TopComb.OrlikSolomon.logClass_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.logClass_mul

#check TopComb.OrlikSolomon.existsUnique_smul_logClass_id
/-- info: 'TopComb.OrlikSolomon.existsUnique_smul_logClass_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.existsUnique_smul_logClass_id

#check TopComb.OrlikSolomon.complementProdHomeomorph
/-- info: 'TopComb.OrlikSolomon.complementProdHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.complementProdHomeomorph

#check TopComb.OrlikSolomon.injective_ringPull_projectivize
/-- info: 'TopComb.OrlikSolomon.injective_ringPull_projectivize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.injective_ringPull_projectivize

#check TopComb.OrlikSolomon.projectivizedRingEquiv
/-- info: 'TopComb.OrlikSolomon.projectivizedRingEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.projectivizedRingEquiv

#check TopComb.OrlikSolomon.ringPull_projectivizedRingEquiv
/-- info: 'TopComb.OrlikSolomon.ringPull_projectivizedRingEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.ringPull_projectivizedRingEquiv

#check TopComb.OrlikSolomon.booleanRingEquiv
/-- info: 'TopComb.OrlikSolomon.booleanRingEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.booleanRingEquiv

#check TopComb.OrlikSolomon.genericRingEquiv
/-- info: 'TopComb.OrlikSolomon.genericRingEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.genericRingEquiv

#check TopComb.OrlikSolomon.finrank_cohomologyGroup_generic_of_lt
/-- info: 'TopComb.OrlikSolomon.finrank_cohomologyGroup_generic_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.finrank_cohomologyGroup_generic_of_lt

#check TopComb.OrlikSolomon.finrank_cohomologyGroup_generic
/-- info: 'TopComb.OrlikSolomon.finrank_cohomologyGroup_generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomon.finrank_cohomologyGroup_generic
