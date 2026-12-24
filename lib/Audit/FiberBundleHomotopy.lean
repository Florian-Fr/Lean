module

import TopComb.Covering.FiberBundleHomotopy
import TopComb.Covering.FiberBundleMaps

/-! Fibre bundles over paracompact spaces: homotopic maps have isomorphic pullbacks, and bundle maps
are pullbacks. -/

#check TopComb.BundleShift.graphPart
/--
info: 'TopComb.BundleShift.graphPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleShift.graphPart

#check TopComb.BundleShift.IsShift
/--
info: 'TopComb.BundleShift.IsShift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleShift.IsShift

#check TopComb.BundleShift.IsShift.symm
/--
info: 'TopComb.BundleShift.IsShift.symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleShift.IsShift.symm

#check TopComb.BundleShift.isShift_id
/--
info: 'TopComb.BundleShift.isShift_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleShift.isShift_id

#check TopComb.BundleShift.IsShift.trans
/--
info: 'TopComb.BundleShift.IsShift.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleShift.IsShift.trans

#check TopComb.BundleShift.IsShift.congr
/--
info: 'TopComb.BundleShift.IsShift.congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleShift.IsShift.congr

#check TopComb.BundleShift.move
/--
info: 'TopComb.BundleShift.move' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleShift.move

#check TopComb.BundleShift.move_of_mem
/--
info: 'TopComb.BundleShift.move_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleShift.move_of_mem

#check TopComb.BundleShift.move_eq_self
/--
info: 'TopComb.BundleShift.move_eq_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleShift.move_eq_self

#check TopComb.BundleShift.proj_move
/--
info: 'TopComb.BundleShift.proj_move' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleShift.proj_move

#check TopComb.BundleShift.move_move
/--
info: 'TopComb.BundleShift.move_move' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleShift.move_move

#check TopComb.BundleShift.isShift_move
/--
info: 'TopComb.BundleShift.isShift_move' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleShift.isShift_move

#check TopComb.BundleShift.climb
/--
info: 'TopComb.BundleShift.climb' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleShift.climb

#check TopComb.BundleShift.climb_of_le
/--
info: 'TopComb.BundleShift.climb_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleShift.climb_of_le

#check TopComb.BundleShift.climb_of_ge
/--
info: 'TopComb.BundleShift.climb_of_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleShift.climb_of_ge

#check TopComb.BundleShift.up
/--
info: 'TopComb.BundleShift.up' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleShift.up

#check TopComb.BundleShift.down
/--
info: 'TopComb.BundleShift.down' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleShift.down

#check TopComb.BundleShift.up_eq_self
/--
info: 'TopComb.BundleShift.up_eq_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleShift.up_eq_self

#check TopComb.BundleShift.isShift_up
/--
info: 'TopComb.BundleShift.isShift_up' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleShift.isShift_up

#check TopComb.BundleShift.height
/--
info: 'TopComb.BundleShift.height' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleShift.height

#check TopComb.BundleShift.shiftUp
/--
info: 'TopComb.BundleShift.shiftUp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleShift.shiftUp

#check TopComb.BundleShift.shiftDown
/--
info: 'TopComb.BundleShift.shiftDown' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleShift.shiftDown

#check TopComb.BundleShift.height_cons_of_eq_zero
/--
info: 'TopComb.BundleShift.height_cons_of_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleShift.height_cons_of_eq_zero

#check TopComb.BundleShift.height_le_cons
/--
info: 'TopComb.BundleShift.height_le_cons' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleShift.height_le_cons

#check TopComb.BundleShift.coe_height
/--
info: 'TopComb.BundleShift.coe_height' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleShift.coe_height

#check TopComb.BundleShift.continuous_height
/--
info: 'TopComb.BundleShift.continuous_height' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleShift.continuous_height

#check TopComb.BundleShift.isShift_list
/--
info: 'TopComb.BundleShift.isShift_list' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleShift.isShift_list

#check TopComb.BundleShift.shiftUp_filter
/--
info: 'TopComb.BundleShift.shiftUp_filter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleShift.shiftUp_filter

#check TopComb.BundleShift.exists_isShift_zero_one
/--
info: 'TopComb.BundleShift.exists_isShift_zero_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BundleShift.exists_isShift_zero_one

#check TopComb.exists_homeomorph_bottom_top
/--
info: 'TopComb.exists_homeomorph_bottom_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_bottom_top

#check TopComb.inducedTrivialization
/--
info: 'TopComb.inducedTrivialization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedTrivialization

#check TopComb.inducedBundleSlice
/--
info: 'TopComb.inducedBundleSlice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedBundleSlice

#check TopComb.exists_homeomorph_inducedBundle_of_homotopic
/--
info: 'TopComb.exists_homeomorph_inducedBundle_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_inducedBundle_of_homotopic

#check TopComb.exists_homeomorph_prod_of_contractibleSpace
/--
info: 'TopComb.exists_homeomorph_prod_of_contractibleSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_prod_of_contractibleSpace

#check TopComb.continuous_of_leftInverse_family
/--
info: 'TopComb.continuous_of_leftInverse_family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_of_leftInverse_family

#check TopComb.exists_homeomorph_inducedBundle_of_fiberwise
/--
info: 'TopComb.exists_homeomorph_inducedBundle_of_fiberwise' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_inducedBundle_of_fiberwise
