import TopComb.Cohomology.SingularComplementSplit

/-! # Axiom audit of the comparison for the singular complement boundary -/

#check TopComb.isIso_homologyMap_cochainComplexMap_singularComplementPairComparison
#check TopComb.singularSmallComplementMayerVietorisδ_comp_pairComparison
#check TopComb.singularSmallComplementMayerVietorisδ_eq_compl
#check TopComb.mayerVietorisCochainδ_homologyπ_of_same_ambient_split
#check TopComb.singularCohomologyComplMayerVietorisδ_homologyπ_of_split

/-- info: 'TopComb.isIso_homologyMap_cochainComplexMap_singularComplementPairComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_homologyMap_cochainComplexMap_singularComplementPairComparison

/-- info: 'TopComb.singularSmallComplementMayerVietorisδ_comp_pairComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularSmallComplementMayerVietorisδ_comp_pairComparison

/-- info: 'TopComb.singularSmallComplementMayerVietorisδ_eq_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularSmallComplementMayerVietorisδ_eq_compl

/-- info: 'TopComb.mayerVietorisCochainδ_homologyπ_of_same_ambient_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mayerVietorisCochainδ_homologyπ_of_same_ambient_split

/-- info: 'TopComb.singularCohomologyComplMayerVietorisδ_homologyπ_of_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularCohomologyComplMayerVietorisδ_homologyπ_of_split
