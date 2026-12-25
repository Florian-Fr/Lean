module

import TopComb.WreathSquare.PowerDiagonal
import TopComb.Cohomology.ModTwo.SquaresComparison

/-! # Axiom audit of the library: the norm of a double cover and the power operation

Prints the statements on the norm `Hʲ(E; 𝔽₂) → H²ʲ(B; 𝔽₂)` of a principal double cover `E → B`, on
the Steenrod squares over the field `𝔽₂`, and on the power operation
`P : Hʲ(X) → H²ʲ((X × X × S^k)/±)`: its restriction to the fibres and to the diagonal, naturality,
the value on a sum. Checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/WreathSquarePower.lean`. -/

#check @TopComb.Height.DoubleCover.pull_norm
/-- info: 'TopComb.Height.DoubleCover.pull_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.pull_norm

#check @TopComb.Height.DoubleCover.norm_natural
/-- info: 'TopComb.Height.DoubleCover.norm_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.norm_natural

#check @TopComb.Height.DoubleCover.norm_add
/-- info: 'TopComb.Height.DoubleCover.norm_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.norm_add

#check @TopComb.Height.DoubleCover.norm_famClass
/-- info: 'TopComb.Height.DoubleCover.norm_famClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.norm_famClass

#check @TopComb.Height.DoubleCover.cls_norm_pull
/-- info: 'TopComb.Height.DoubleCover.cls_norm_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.cls_norm_pull

#check @TopComb.Height.DoubleCover.norm_one
/-- info: 'TopComb.Height.DoubleCover.norm_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.norm_one

#check @TopComb.Height.famClass_eq
/-- info: 'TopComb.Height.famClass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.famClass_eq

#check @TopComb.Height.exists_famClass_eq
/-- info: 'TopComb.Height.exists_famClass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.exists_famClass_eq

#check @TopComb.Height.exists_cobd_of_famClass_eq
/-- info: 'TopComb.Height.exists_cobd_of_famClass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.exists_cobd_of_famClass_eq

#check @TopComb.Height.sq_add
/-- info: 'TopComb.Height.sq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.sq_add

#check @TopComb.Height.pull_sq
/-- info: 'TopComb.Height.pull_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.pull_sq

#check @TopComb.Height.sq_zero_eq
/-- info: 'TopComb.Height.sq_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.sq_zero_eq

#check @TopComb.Height.sq_self
/-- info: 'TopComb.Height.sq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.sq_self

#check @TopComb.Height.sq_eq_zero_of_lt
/-- info: 'TopComb.Height.sq_eq_zero_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.sq_eq_zero_of_lt

#check @TopComb.Height.cls_sq_cup
/-- info: 'TopComb.Height.cls_sq_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.cls_sq_cup

#check @TopComb.Height.classEquiv_sq
/-- info: 'TopComb.Height.classEquiv_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.classEquiv_sq

#check @TopComb.WreathSquare.pull_mk_powerOp
/-- info: 'TopComb.WreathSquare.pull_mk_powerOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.pull_mk_powerOp

#check @TopComb.WreathSquare.pull_fibre_powerOp
/-- info: 'TopComb.WreathSquare.pull_fibre_powerOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.pull_fibre_powerOp

#check @TopComb.WreathSquare.pull_mapOdd_powerOp
/-- info: 'TopComb.WreathSquare.pull_mapOdd_powerOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.pull_mapOdd_powerOp

#check @TopComb.WreathSquare.pull_map_powerOp
/-- info: 'TopComb.WreathSquare.pull_map_powerOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.pull_map_powerOp

#check @TopComb.WreathSquare.pull_mapSphere_powerOp
/-- info: 'TopComb.WreathSquare.pull_mapSphere_powerOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.pull_mapSphere_powerOp

#check @TopComb.WreathSquare.pull_inclusion_powerOp
/-- info: 'TopComb.WreathSquare.pull_inclusion_powerOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.pull_inclusion_powerOp

#check @TopComb.WreathSquare.powerOp_add
/-- info: 'TopComb.WreathSquare.powerOp_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.powerOp_add

#check @TopComb.WreathSquare.powerOp_one
/-- info: 'TopComb.WreathSquare.powerOp_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.powerOp_one

#check @TopComb.WreathSquare.pullRing_diagonal_powerOp
/-- info: 'TopComb.WreathSquare.pullRing_diagonal_powerOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.pullRing_diagonal_powerOp
