module

import TopComb.Manifold.Surface.A2Disk

/-!
# Axiom audit: homeomorphisms of the closed disc

`Manifold/Surface/A2Disk.lean` (half A2 of the normal form of closed surfaces): polar coordinates
in turns, angle maps and the homeomorphisms of the disc they induce, piecewise linear angle maps,
and the squash maps onto the two halves of the disc.
Definitions are guarded with `#check`; every guarded axiom list is
`[propext, Classical.choice, Quot.sound]` or a subset.
-/
#check @TopComb.Surface.circ

#check @TopComb.Surface.polarD

#check @TopComb.Surface.exists_polarD

/--
info: 'TopComb.Surface.exists_polarD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_polarD

#check @TopComb.Surface.isQuotientMap_polarQ

/--
info: 'TopComb.Surface.isQuotientMap_polarQ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.isQuotientMap_polarQ

#check @TopComb.Surface.AngleMap

#check @TopComb.Surface.AngleMap.diskHomeomorph

#check @TopComb.Surface.AngleMap.diskHomeomorph_polarD

/--
info: 'TopComb.Surface.AngleMap.diskHomeomorph_polarD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.AngleMap.diskHomeomorph_polarD

#check @TopComb.Surface.PLData

#check @TopComb.Surface.AngleMap.pl

#check @TopComb.Surface.AngleMap.pl_apply_of_mem

/--
info: 'TopComb.Surface.AngleMap.pl_apply_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.AngleMap.pl_apply_of_mem

#check @TopComb.Surface.AngleMap.pl_apply_a

/--
info: 'TopComb.Surface.AngleMap.pl_apply_a' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.AngleMap.pl_apply_a

#check @TopComb.Surface.AngleMap.pl_affine

/--
info: 'TopComb.Surface.AngleMap.pl_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.AngleMap.pl_affine

#check @TopComb.Surface.squashUp

#check @TopComb.Surface.squashDown

#check @TopComb.Surface.squashUp_eq_squashDown_iff

/--
info: 'TopComb.Surface.squashUp_eq_squashDown_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.squashUp_eq_squashDown_iff

#check @TopComb.Surface.squashUp_circ

/--
info: 'TopComb.Surface.squashUp_circ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.squashUp_circ

#check @TopComb.Surface.squashDown_circ

/--
info: 'TopComb.Surface.squashDown_circ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.squashDown_circ

#check @TopComb.Surface.exists_squashUp

/--
info: 'TopComb.Surface.exists_squashUp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_squashUp

#check @TopComb.Surface.exists_squashDown

/--
info: 'TopComb.Surface.exists_squashDown' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_squashDown

#check @TopComb.Surface.exists_circ_of_im_eq_neg

/--
info: 'TopComb.Surface.exists_circ_of_im_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_circ_of_im_eq_neg
