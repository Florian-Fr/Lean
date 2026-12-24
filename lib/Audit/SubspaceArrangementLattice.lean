module

import TopComb.Examples.SubspaceArrangement

/-!
# Axiom audit: the intersection lattice of a subspace arrangement and the braid arrangement

The statements of the results on the intersection lattice of a subspace arrangement and the braid arrangement,
and a check that they depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
-/

#check TopComb.IsLinearSubspaceArrangement
/--
info: 'TopComb.IsLinearSubspaceArrangement' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearSubspaceArrangement

#check TopComb.arrangementComplement
/--
info: 'TopComb.arrangementComplement' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.arrangementComplement

#check TopComb.intersections
/--
info: 'TopComb.intersections' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intersections

#check TopComb.IntersectionLattice
/--
info: 'TopComb.IntersectionLattice' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntersectionLattice

#check TopComb.sInf_mem_intersections
/--
info: 'TopComb.sInf_mem_intersections' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sInf_mem_intersections

#check TopComb.instCompleteLatticeElemSubmoduleIntersections
/--
info: 'TopComb.instCompleteLatticeElemSubmoduleIntersections' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.instCompleteLatticeElemSubmoduleIntersections

#check TopComb.IntersectionLattice.mk
/--
info: 'TopComb.IntersectionLattice.mk' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntersectionLattice.mk

#check TopComb.IntersectionLattice.toSubmodule
/--
info: 'TopComb.IntersectionLattice.toSubmodule' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntersectionLattice.toSubmodule

#check TopComb.IntersectionLattice.le_iff
/--
info: 'TopComb.IntersectionLattice.le_iff' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntersectionLattice.le_iff

#check TopComb.IntersectionLattice.toSubmodule_bot
/--
info: 'TopComb.IntersectionLattice.toSubmodule_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntersectionLattice.toSubmodule_bot

#check TopComb.IntersectionLattice.toSubmodule_top
/--
info: 'TopComb.IntersectionLattice.toSubmodule_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntersectionLattice.toSubmodule_top

#check TopComb.IntersectionLattice.toSubmodule_sup
/--
info: 'TopComb.IntersectionLattice.toSubmodule_sup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntersectionLattice.toSubmodule_sup

#check TopComb.braidHyperplane
/--
info: 'TopComb.braidHyperplane' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.braidHyperplane

#check TopComb.braidArrangement
/--
info: 'TopComb.braidArrangement' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.braidArrangement

#check TopComb.braidSubspace
/--
info: 'TopComb.braidSubspace' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.braidSubspace

#check TopComb.braidSubspace_le_iff
/--
info: 'TopComb.braidSubspace_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.braidSubspace_le_iff

#check TopComb.isLinearSubspaceArrangement_braidArrangement
/--
info: 'TopComb.isLinearSubspaceArrangement_braidArrangement' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLinearSubspaceArrangement_braidArrangement

#check TopComb.iInf_braidArrangement
/--
info: 'TopComb.iInf_braidArrangement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.iInf_braidArrangement

#check TopComb.mem_intersections_braidArrangement
/--
info: 'TopComb.mem_intersections_braidArrangement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_intersections_braidArrangement

#check TopComb.braidLatticeOrderIso
/--
info: 'TopComb.braidLatticeOrderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.braidLatticeOrderIso

#check TopComb.complexify
/--
info: 'TopComb.complexify' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexify

#check TopComb.intersectionLatticeComplexifyIso
/--
info: 'TopComb.intersectionLatticeComplexifyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intersectionLatticeComplexifyIso

#check TopComb.complexify_braidArrangement
/--
info: 'TopComb.complexify_braidArrangement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexify_braidArrangement

#check TopComb.braidChamber
/--
info: 'TopComb.braidChamber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.braidChamber

#check TopComb.mem_braidChamber_iff
/--
info: 'TopComb.mem_braidChamber_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_braidChamber_iff

#check TopComb.exists_equiv_connectedComponents_braidComplement
/--
info: 'TopComb.exists_equiv_connectedComponents_braidComplement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equiv_connectedComponents_braidComplement

#check TopComb.natCard_connectedComponents_braidComplement
/--
info: 'TopComb.natCard_connectedComponents_braidComplement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natCard_connectedComponents_braidComplement
