import TopComb.Cohomology.DualityMayerVietorisChains

/-! # Axiom audit of Mayer–Vietoris chain representatives -/

#check TopComb.mayerVietorisδ_homologyπ_of_chains
#check TopComb.singular_mayerVietorisδ_homologyπ_of_chains
#check TopComb.mayerVietorisCochainδ_homologyπ_of_cochains

/-- info: 'TopComb.mayerVietorisδ_homologyπ_of_chains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mayerVietorisδ_homologyπ_of_chains

/-- info: 'TopComb.singular_mayerVietorisδ_homologyπ_of_chains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singular_mayerVietorisδ_homologyπ_of_chains

/-- info: 'TopComb.mayerVietorisCochainδ_homologyπ_of_cochains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mayerVietorisCochainδ_homologyπ_of_cochains
