import TopComb.Index.Dihedral.TransversePerturb

/-! # Axiom audit of equivariant smooth perturbations and constrained transversality -/

#check TopComb.Dihedral.D4Act.exists_transversePerturbationFamily

/-- info: 'TopComb.Dihedral.D4Act.exists_transversePerturbationFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.D4Act.exists_transversePerturbationFamily

#check TopComb.ae_transverseParameter

/-- info: 'TopComb.ae_transverseParameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ae_transverseParameter

#check TopComb.exists_small_transverseParameter

/-- info: 'TopComb.exists_small_transverseParameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_small_transverseParameter
