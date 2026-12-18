import TopComb.Manifold.RegularZeroCobordism

/-! # Axiom audit of smooth regular zero sets over a closed interval -/

#check TopComb.Manifold.exists_manifold_regularZeroBand

/-- info: 'TopComb.Manifold.exists_manifold_regularZeroBand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Manifold.exists_manifold_regularZeroBand
