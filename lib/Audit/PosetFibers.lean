module

import TopComb.PosetFibers.Complementation
import TopComb.PosetFibers.Connected
import TopComb.PosetFibers.FiberTheorem
import TopComb.PosetFibers.HomologyCohenMacaulay
import TopComb.PosetFibers.HomologyFiber
import TopComb.PosetFibers.Overview
import TopComb.PosetFibers.ProductProperPart
import TopComb.PosetFibers.QuillenCohenMacaulay
import TopComb.PosetFibers.WedgeSuspension

/-! Fiber theorems for poset maps, the homotopy complementation formula, proper parts of products. -/

#check TopComb.nonempty_homotopyEquiv_attachComplex_fiberJoin
/--
info: 'TopComb.nonempty_homotopyEquiv_attachComplex_fiberJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_attachComplex_fiberJoin

#check TopComb.nonempty_homotopyEquiv_attachComplex_fiberJoin_of_isConnBelow
/--
info: 'TopComb.nonempty_homotopyEquiv_attachComplex_fiberJoin_of_isConnBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_attachComplex_fiberJoin_of_isConnBelow

#check TopComb.nonempty_homotopyEquiv_wedge_fiberJoin
/--
info: 'TopComb.nonempty_homotopyEquiv_wedge_fiberJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_wedge_fiberJoin

#check TopComb.nonempty_simplicialRedHom_orderComplex_equiv
/--
info: 'TopComb.nonempty_simplicialRedHom_orderComplex_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_simplicialRedHom_orderComplex_equiv

#check TopComb.isAcyclicBelow_orderComplex_iff_fiberJoin
/--
info: 'TopComb.isAcyclicBelow_orderComplex_iff_fiberJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAcyclicBelow_orderComplex_iff_fiberJoin

#check TopComb.isHomotopyCohenMacaulay_of_fibers
/--
info: 'TopComb.isHomotopyCohenMacaulay_of_fibers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomotopyCohenMacaulay_of_fibers

#check TopComb.isCohenMacaulay_of_fibers
/--
info: 'TopComb.isCohenMacaulay_of_fibers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCohenMacaulay_of_fibers

#check TopComb.nonempty_homotopyEquiv_onePointWedge_suspension
/--
info: 'TopComb.nonempty_homotopyEquiv_onePointWedge_suspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_onePointWedge_suspension

#check TopComb.nonempty_homotopyEquiv_onePointWedge_of_isAntichain
/--
info: 'TopComb.nonempty_homotopyEquiv_onePointWedge_of_isAntichain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_onePointWedge_of_isAntichain

#check TopComb.contractibleSpace_fullSub_diff_isCompl
/--
info: 'TopComb.contractibleSpace_fullSub_diff_isCompl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_fullSub_diff_isCompl

#check TopComb.contractibleSpace_fullSub_of_forall_not_isCompl
/--
info: 'TopComb.contractibleSpace_fullSub_of_forall_not_isCompl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_fullSub_of_forall_not_isCompl

#check TopComb.nonempty_homotopyEquiv_wedge_isCompl
/--
info: 'TopComb.nonempty_homotopyEquiv_wedge_isCompl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_wedge_isCompl

#check TopComb.nonempty_homotopyEquiv_suspension_join_prod
/--
info: 'TopComb.nonempty_homotopyEquiv_suspension_join_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_suspension_join_prod

#check TopComb.contractibleSpace_fullSub_prod_fin_three
/--
info: 'TopComb.contractibleSpace_fullSub_prod_fin_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_fullSub_prod_fin_three
