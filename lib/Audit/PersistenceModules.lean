import TopComb.PersistenceModules.Overview

/-! # Axiom audit: persistence modules and barcodes

Prints main results and checks that each of them depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/PersistenceModules.lean`. -/

#check TopComb.PersistenceModules.IntervalDecomposition.finrank_range_structureMap
/-- info: 'TopComb.PersistenceModules.IntervalDecomposition.finrank_range_structureMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.IntervalDecomposition.finrank_range_structureMap

#check TopComb.PersistenceModules.nonempty_intervalDecomposition_iff
/-- info: 'TopComb.PersistenceModules.nonempty_intervalDecomposition_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.nonempty_intervalDecomposition_iff

#check TopComb.PersistenceModules.nonempty_iso_intervalModule_iff
/-- info: 'TopComb.PersistenceModules.nonempty_iso_intervalModule_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.nonempty_iso_intervalModule_iff

#check TopComb.PersistenceModules.intervalModuleEndEquiv
/-- info: 'TopComb.PersistenceModules.intervalModuleEndEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.intervalModuleEndEquiv

#check TopComb.PersistenceModules.isLocalRing_end_intervalModule
/-- info: 'TopComb.PersistenceModules.isLocalRing_end_intervalModule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.isLocalRing_end_intervalModule

#check TopComb.PersistenceModules.IntervalDecomposition.barQuotientEquiv
/-- info: 'TopComb.PersistenceModules.IntervalDecomposition.barQuotientEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.IntervalDecomposition.barQuotientEquiv

#check TopComb.PersistenceModules.IntervalDecomposition.exists_equiv
/-- info: 'TopComb.PersistenceModules.IntervalDecomposition.exists_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.IntervalDecomposition.exists_equiv

#check TopComb.PersistenceModules.IntervalDecomposition.exists_equiv_of_iso
/-- info: 'TopComb.PersistenceModules.IntervalDecomposition.exists_equiv_of_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.IntervalDecomposition.exists_equiv_of_iso

#check TopComb.PersistenceModules.exists_intervalDecomposition
/-- info: 'TopComb.PersistenceModules.exists_intervalDecomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.exists_intervalDecomposition

#check TopComb.PersistenceModules.nonempty_iso_iff_barMultiplicity_eq
/-- info: 'TopComb.PersistenceModules.nonempty_iso_iff_barMultiplicity_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.nonempty_iso_iff_barMultiplicity_eq

#check TopComb.PersistenceModules.nonempty_iso_barcodeModule
/-- info: 'TopComb.PersistenceModules.nonempty_iso_barcodeModule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.nonempty_iso_barcodeModule

#check TopComb.PersistenceModules.finite_barIndex
/-- info: 'TopComb.PersistenceModules.finite_barIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.finite_barIndex

#check TopComb.PersistenceModules.HasCriticalValues.eq_Ico_or_eq_Ici
/-- info: 'TopComb.PersistenceModules.HasCriticalValues.eq_Ico_or_eq_Ici' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.HasCriticalValues.eq_Ico_or_eq_Ici

#check TopComb.PersistenceModules.HasCriticalValues.finite_barIndex
/-- info: 'TopComb.PersistenceModules.HasCriticalValues.finite_barIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.HasCriticalValues.finite_barIndex

#check TopComb.PersistenceModules.HasCriticalValues.nonempty_iso_iff_rankMap_eq
/-- info: 'TopComb.PersistenceModules.HasCriticalValues.nonempty_iso_iff_rankMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.HasCriticalValues.nonempty_iso_iff_rankMap_eq

#check TopComb.PersistenceModules.exists_pequiv_of_injective
/-- info: 'TopComb.PersistenceModules.exists_pequiv_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.exists_pequiv_of_injective

#check TopComb.PersistenceModules.isClose_Ico_iff
/-- info: 'TopComb.PersistenceModules.isClose_Ico_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.isClose_Ico_iff

#check TopComb.PersistenceModules.bottleneckDist_triangle
/-- info: 'TopComb.PersistenceModules.bottleneckDist_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.bottleneckDist_triangle

#check TopComb.PersistenceModules.exists_isBarMatching_of_interleaving
/-- info: 'TopComb.PersistenceModules.exists_isBarMatching_of_interleaving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.exists_isBarMatching_of_interleaving

#check TopComb.PersistenceModules.nonempty_interleaving_iff
/-- info: 'TopComb.PersistenceModules.nonempty_interleaving_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.nonempty_interleaving_iff

#check TopComb.PersistenceModules.interleavingDist_eq_bottleneckDist
/-- info: 'TopComb.PersistenceModules.interleavingDist_eq_bottleneckDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.interleavingDist_eq_bottleneckDist

#check TopComb.PersistenceModules.interleavingDist_eq_bottleneckDist_barcode
/-- info: 'TopComb.PersistenceModules.interleavingDist_eq_bottleneckDist_barcode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.interleavingDist_eq_bottleneckDist_barcode

#check TopComb.PersistenceModules.bottleneckDist_le_of_interleaving
/-- info: 'TopComb.PersistenceModules.bottleneckDist_le_of_interleaving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.bottleneckDist_le_of_interleaving

#check TopComb.PersistenceModules.isPointwiseFinite_homologyModule
/-- info: 'TopComb.PersistenceModules.isPointwiseFinite_homologyModule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.isPointwiseFinite_homologyModule

#check TopComb.PersistenceModules.hasCriticalValues_weightSublevel
/-- info: 'TopComb.PersistenceModules.hasCriticalValues_weightSublevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.hasCriticalValues_weightSublevel

#check TopComb.PersistenceModules.homologyBarcode_weightSublevel
/-- info: 'TopComb.PersistenceModules.homologyBarcode_weightSublevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.homologyBarcode_weightSublevel

#check TopComb.PersistenceModules.bottleneckDist_weightSublevel_le
/-- info: 'TopComb.PersistenceModules.bottleneckDist_weightSublevel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.bottleneckDist_weightSublevel_le

#check TopComb.PersistenceModules.bottleneckDist_rips_le
/-- info: 'TopComb.PersistenceModules.bottleneckDist_rips_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.bottleneckDist_rips_le

#check TopComb.PersistenceModules.bottleneckDist_cech_le
/-- info: 'TopComb.PersistenceModules.bottleneckDist_cech_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.bottleneckDist_cech_le

#check TopComb.PersistenceModules.bottleneckDist_ambientCech_le
/-- info: 'TopComb.PersistenceModules.bottleneckDist_ambientCech_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.bottleneckDist_ambientCech_le

#check TopComb.PersistenceModules.bottleneckDist_sublevel_le
/-- info: 'TopComb.PersistenceModules.bottleneckDist_sublevel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.bottleneckDist_sublevel_le

#check TopComb.PersistenceModules.nonempty_simplexDecomposition
/-- info: 'TopComb.PersistenceModules.nonempty_simplexDecomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.nonempty_simplexDecomposition

#check TopComb.PersistenceModules.interleavingDist_Ico_Ico
/-- info: 'TopComb.PersistenceModules.interleavingDist_Ico_Ico' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.interleavingDist_Ico_Ico

#check TopComb.PersistenceModules.nonempty_edgeDecomposition
/-- info: 'TopComb.PersistenceModules.nonempty_edgeDecomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.nonempty_edgeDecomposition

#check TopComb.PersistenceModules.homologyModuleIso
/-- info: 'TopComb.PersistenceModules.homologyModuleIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.homologyModuleIso

#check TopComb.PersistenceModules.nonempty_simplexDecomposition_homologyModule
/-- info: 'TopComb.PersistenceModules.nonempty_simplexDecomposition_homologyModule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.nonempty_simplexDecomposition_homologyModule
