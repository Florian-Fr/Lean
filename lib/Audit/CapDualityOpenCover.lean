import TopComb.Cohomology.CapDualityOpenCover

/-! # Axiom audit of binary open-cover cap-duality gluing -/

#check TopComb.dualityMapOnOpen_mayerVietorisToBiprod
#check TopComb.dualityMapOnOpen_mayerVietorisFromBiprod
#check TopComb.isZero_compactSupportCohomology_of_open_cover
#check TopComb.isIso_dualityMap_of_open_cover

/-- info: 'TopComb.dualityMapOnOpen_mayerVietorisToBiprod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dualityMapOnOpen_mayerVietorisToBiprod

/-- info: 'TopComb.dualityMapOnOpen_mayerVietorisFromBiprod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dualityMapOnOpen_mayerVietorisFromBiprod

/-- info: 'TopComb.isZero_compactSupportCohomology_of_open_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_compactSupportCohomology_of_open_cover

/-- info: 'TopComb.isIso_dualityMap_of_open_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_dualityMap_of_open_cover
