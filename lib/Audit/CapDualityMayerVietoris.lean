import TopComb.Cohomology.CapDualityMayerVietorisGlobal

/-! # Axiom audit of compact-support cap compatibility -/

#check TopComb.dualityMap_mayerVietorisδ_of_compact_union
#check TopComb.dualityMap_mayerVietorisδ_apply

/-- info: 'TopComb.dualityMap_mayerVietorisδ_of_compact_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dualityMap_mayerVietorisδ_of_compact_union

/-- info: 'TopComb.dualityMap_mayerVietorisδ_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dualityMap_mayerVietorisδ_apply
