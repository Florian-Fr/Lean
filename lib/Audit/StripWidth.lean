import TopComb.StripWidth.Disks
import TopComb.StripWidth.Horizontal
import TopComb.StripWidth.Infinite
import TopComb.StripWidth.Main
import TopComb.StripWidth.Motion
import TopComb.StripWidth.Plane
import TopComb.StripWidth.Vertical

/-! # Stable width and height of strips of unit squares and disks -/

#check TopComb.StripWidth.Motion.labeled
/-- info: 'TopComb.StripWidth.Motion.labeled' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.Motion.labeled

#check TopComb.StripWidth.Motion.unlabeled
/-- info: 'TopComb.StripWidth.Motion.unlabeled' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.Motion.unlabeled

#check TopComb.StripWidth.rank_mem
/-- info: 'TopComb.StripWidth.rank_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.rank_mem

#check TopComb.StripWidth.rank_step
/-- info: 'TopComb.StripWidth.rank_step' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.rank_step

#check TopComb.StripWidth.rank_perm
/-- info: 'TopComb.StripWidth.rank_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.rank_perm

#check TopComb.StripWidth.slide_apart
/-- info: 'TopComb.StripWidth.slide_apart' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.slide_apart

#check TopComb.StripWidth.widen
/-- info: 'TopComb.StripWidth.widen' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.widen

#check TopComb.StripWidth.liftY_step
/-- info: 'TopComb.StripWidth.liftY_step' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.liftY_step

#check TopComb.StripWidth.back_abs
/-- info: 'TopComb.StripWidth.back_abs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.back_abs

#check TopComb.StripWidth.shift_apart
/-- info: 'TopComb.StripWidth.shift_apart' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.shift_apart

#check TopComb.StripWidth.shift_initial
/-- info: 'TopComb.StripWidth.shift_initial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.shift_initial

#check TopComb.StripWidth.shift_round
/-- info: 'TopComb.StripWidth.shift_round' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.shift_round

#check TopComb.StripWidth.changeShape
/-- info: 'TopComb.StripWidth.changeShape' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.changeShape

#check TopComb.StripWidth.orderedWide
/-- info: 'TopComb.StripWidth.orderedWide' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.orderedWide

#check TopComb.StripWidth.wide
/-- info: 'TopComb.StripWidth.wide' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.wide

#check TopComb.StripWidth.orderedStrip
/-- info: 'TopComb.StripWidth.orderedStrip' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.orderedStrip

#check TopComb.StripWidth.strip
/-- info: 'TopComb.StripWidth.strip' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.strip

#check TopComb.StripWidth.orderedDisks
/-- info: 'TopComb.StripWidth.orderedDisks' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.orderedDisks

#check TopComb.StripWidth.disks
/-- info: 'TopComb.StripWidth.disks' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.disks

#check TopComb.StripWidth.orderedDisks_val
/-- info: 'TopComb.StripWidth.orderedDisks_val' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.orderedDisks_val

#check TopComb.StripWidth.disks_val
/-- info: 'TopComb.StripWidth.disks_val' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.disks_val

#check TopComb.StripWidth.braidWide
/-- info: 'TopComb.StripWidth.braidWide' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.braidWide

#check TopComb.StripWidth.pureWide
/-- info: 'TopComb.StripWidth.pureWide' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.pureWide

#check TopComb.StripWidth.pureDisks
/-- info: 'TopComb.StripWidth.pureDisks' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.pureDisks

#check TopComb.StripWidth.braidDisks
/-- info: 'TopComb.StripWidth.braidDisks' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.braidDisks

#check TopComb.StripWidth.twoRows
/-- info: 'TopComb.StripWidth.twoRows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.twoRows

#check TopComb.StripWidth.unorderedPlane
/-- info: 'TopComb.StripWidth.unorderedPlane' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.unorderedPlane

#check TopComb.StripWidth.boardPlane
/-- info: 'TopComb.StripWidth.boardPlane' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.boardPlane

#check TopComb.StripWidth.plane
/-- info: 'TopComb.StripWidth.plane' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.plane

#check TopComb.StripWidth.boardPlane_val
/-- info: 'TopComb.StripWidth.boardPlane_val' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.boardPlane_val

#check TopComb.StripWidth.plane_val
/-- info: 'TopComb.StripWidth.plane_val' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.plane_val

#check TopComb.StripWidth.orderedInfinite
/-- info: 'TopComb.StripWidth.orderedInfinite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.orderedInfinite

#check TopComb.StripWidth.infinite
/-- info: 'TopComb.StripWidth.infinite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.infinite

#check TopComb.StripWidth.orderedInfinite_val
/-- info: 'TopComb.StripWidth.orderedInfinite_val' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.orderedInfinite_val

#check TopComb.StripWidth.infinite_val
/-- info: 'TopComb.StripWidth.infinite_val' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.infinite_val

#check TopComb.StripWidth.pureInfinite
/-- info: 'TopComb.StripWidth.pureInfinite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.pureInfinite

#check TopComb.StripWidth.braidInfinite
/-- info: 'TopComb.StripWidth.braidInfinite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.braidInfinite

#check TopComb.StripWidth.braidPlane
/-- info: 'TopComb.StripWidth.braidPlane' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StripWidth.braidPlane
