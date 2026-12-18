import TopComb.Index.Dihedral.SmoothApprox
import TopComb.Manifold.RegularFiber

/-! # Axiom audit of equivariant transversality and local inverses on regular fibers -/

#check TopComb.Dihedral.D4Act.contDiff_sym

/-- info: 'TopComb.Dihedral.D4Act.contDiff_sym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.D4Act.contDiff_sym

#check TopComb.Dihedral.D4Act.exists_contDiff_equivariant_near

/-- info: 'TopComb.Dihedral.D4Act.exists_contDiff_equivariant_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.D4Act.exists_contDiff_equivariant_near

#check TopComb.isLocalHomeomorphOn_restrict_of_surjective_fderiv

/-- info: 'TopComb.isLocalHomeomorphOn_restrict_of_surjective_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocalHomeomorphOn_restrict_of_surjective_fderiv
