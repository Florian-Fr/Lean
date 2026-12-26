import TopComb.LatticeComplements.Overview

/-! Complementing chains in lattices, and the homotopy complementation formula without the antichain
condition. -/

#check @TopComb.LatticeComplements.exists_antitone_isCompl_mem
/--
info: 'TopComb.LatticeComplements.exists_antitone_isCompl_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LatticeComplements.exists_antitone_isCompl_mem

#check @TopComb.LatticeComplements.exists_antitone_isCompl
/--
info: 'TopComb.LatticeComplements.exists_antitone_isCompl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LatticeComplements.exists_antitone_isCompl

#check @TopComb.LatticeComplements.exists_antitone_isCompl_atoms
/--
info: 'TopComb.LatticeComplements.exists_antitone_isCompl_atoms' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LatticeComplements.exists_antitone_isCompl_atoms

#check @TopComb.LatticeComplements.contractibleSpace_iff_of_Iic
/--
info: 'TopComb.LatticeComplements.contractibleSpace_iff_of_Iic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LatticeComplements.contractibleSpace_iff_of_Iic

#check @TopComb.LatticeComplements.contractibleSpace_iff_of_Ici
/--
info: 'TopComb.LatticeComplements.contractibleSpace_iff_of_Ici' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LatticeComplements.contractibleSpace_iff_of_Ici

#check @TopComb.LatticeComplements.contractibleSpace_of_directedOn_Iic
/--
info: 'TopComb.LatticeComplements.contractibleSpace_of_directedOn_Iic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LatticeComplements.contractibleSpace_of_directedOn_Iic

#check @TopComb.LatticeComplements.AtomLattice.not_contractibleSpace
/--
info: 'TopComb.LatticeComplements.AtomLattice.not_contractibleSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LatticeComplements.AtomLattice.not_contractibleSpace

#check @TopComb.LatticeComplements.exists_isAtom_forall_isCompl_not_isLUB
/--
info: 'TopComb.LatticeComplements.exists_isAtom_forall_isCompl_not_isLUB' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LatticeComplements.exists_isAtom_forall_isCompl_not_isLUB

#check @TopComb.LatticeComplements.BasedQuotient.isQuotientMap_mk
/--
info: 'TopComb.LatticeComplements.BasedQuotient.isQuotientMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LatticeComplements.BasedQuotient.isQuotientMap_mk

#check @TopComb.LatticeComplements.BasedQuotient.congr
/--
info: 'TopComb.LatticeComplements.BasedQuotient.congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LatticeComplements.BasedQuotient.congr

#check @TopComb.LatticeComplements.gluedWedgeHomeomorph
/--
info: 'TopComb.LatticeComplements.gluedWedgeHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LatticeComplements.gluedWedgeHomeomorph

#check @TopComb.LatticeComplements.nonempty_homotopyEquiv_gluedWedge
/--
info: 'TopComb.LatticeComplements.nonempty_homotopyEquiv_gluedWedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LatticeComplements.nonempty_homotopyEquiv_gluedWedge

#check @TopComb.LatticeComplements.nonempty_homotopyEquiv_piece
/--
info: 'TopComb.LatticeComplements.nonempty_homotopyEquiv_piece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LatticeComplements.nonempty_homotopyEquiv_piece

#check @TopComb.LatticeComplements.nonempty_homotopyEquiv_intervalPieces
/--
info: 'TopComb.LatticeComplements.nonempty_homotopyEquiv_intervalPieces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LatticeComplements.nonempty_homotopyEquiv_intervalPieces

#check @TopComb.LatticeComplements.nonempty_homotopyEquiv_intervalPiece
/--
info: 'TopComb.LatticeComplements.nonempty_homotopyEquiv_intervalPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LatticeComplements.nonempty_homotopyEquiv_intervalPiece

#check @TopComb.LatticeComplements.nonempty_homeomorph_suspension_union
/--
info: 'TopComb.LatticeComplements.nonempty_homeomorph_suspension_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LatticeComplements.nonempty_homeomorph_suspension_union

#check @TopComb.LatticeComplements.nonempty_homotopyEquiv_intervalPiece_join
/--
info: 'TopComb.LatticeComplements.nonempty_homotopyEquiv_intervalPiece_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LatticeComplements.nonempty_homotopyEquiv_intervalPiece_join

#check @TopComb.LatticeComplements.nonempty_homeomorph_wedge_of_isAntichain
/--
info: 'TopComb.LatticeComplements.nonempty_homeomorph_wedge_of_isAntichain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LatticeComplements.nonempty_homeomorph_wedge_of_isAntichain

#check @TopComb.LatticeComplements.nonempty_homotopyEquiv_complementPieces
/--
info: 'TopComb.LatticeComplements.nonempty_homotopyEquiv_complementPieces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LatticeComplements.nonempty_homotopyEquiv_complementPieces

#check @TopComb.LatticeComplements.nonempty_homotopyEquiv_complementPiece
/--
info: 'TopComb.LatticeComplements.nonempty_homotopyEquiv_complementPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LatticeComplements.nonempty_homotopyEquiv_complementPiece

#check @TopComb.LatticeComplements.nonempty_homeomorph_complementWedge_of_isAntichain
/--
info: 'TopComb.LatticeComplements.nonempty_homeomorph_complementWedge_of_isAntichain' depends on
axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LatticeComplements.nonempty_homeomorph_complementWedge_of_isAntichain
