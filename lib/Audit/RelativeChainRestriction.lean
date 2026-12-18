import TopComb.Cohomology.RelativeChainRestriction

/-! # Axiom audit of degreewise restriction of relative simplicial chains -/

#check TopComb.chainProjectionToSubcomplex
#check TopComb.chainComplexMap_chainProjectionToSubcomplex
#check TopComb.isSplitMono_chainComplexMap_restrictι_f

/-- info: 'TopComb.chainProjectionToSubcomplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainProjectionToSubcomplex

/-- info: 'TopComb.chainComplexMap_chainProjectionToSubcomplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainComplexMap_chainProjectionToSubcomplex

/-- info: 'TopComb.isSplitMono_chainComplexMap_restrictι_f' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSplitMono_chainComplexMap_restrictι_f
