import TopComb.OverlapHelly.Colorful
import TopComb.OverlapHelly.GoodCovers
import TopComb.OverlapHelly.WeakNets
import TopComb.OverlapHelly.FractionalHelly

/-! # Axiom audit of the library: Overlap-Helly theorems

Source: A. F. Holmsen, A. Hubard, *Overlap-Helly theorems*, arXiv:2609.10023. Each result is
checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/OverlapHelly.lean`. The file imports only the modules of the results it checks, not the root
`TopComb`. -/

-- Theorem 5.
#check TopComb.OverlapHelly.exists_fiber_meets_integer_slices

/-- info: 'TopComb.OverlapHelly.exists_fiber_meets_integer_slices' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OverlapHelly.exists_fiber_meets_integer_slices

-- Theorem 5 for all slices of one direction.
#check TopComb.OverlapHelly.exists_fiber_meets_slices

/-- info: 'TopComb.OverlapHelly.exists_fiber_meets_slices' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OverlapHelly.exists_fiber_meets_slices

-- Theorem 1.
#check TopComb.OverlapHelly.exists_fiber_meets_family

/-- info: 'TopComb.OverlapHelly.exists_fiber_meets_family' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OverlapHelly.exists_fiber_meets_family

-- Theorem 1 for maps on a convex set.
#check TopComb.OverlapHelly.exists_fiber_meets_family_of_continuousOn

/-- info: 'TopComb.OverlapHelly.exists_fiber_meets_family_of_continuousOn' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OverlapHelly.exists_fiber_meets_family_of_continuousOn

-- Corollary 2.
#check TopComb.OverlapHelly.exists_fiber_meets_forall

/-- info: 'TopComb.OverlapHelly.exists_fiber_meets_forall' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OverlapHelly.exists_fiber_meets_forall

-- The central point theorem as a consequence.
#check TopComb.OverlapHelly.exists_forall_mem_image_face

/-- info: 'TopComb.OverlapHelly.exists_forall_mem_image_face' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OverlapHelly.exists_forall_mem_image_face

-- Proposition 3.
#check TopComb.OverlapHelly.exists_convex_family_of_good_cover

/-- info: 'TopComb.OverlapHelly.exists_convex_family_of_good_cover' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OverlapHelly.exists_convex_family_of_good_cover

-- The colorful Helly theorem for good covers.
#check TopComb.OverlapHelly.exists_forall_mem_family_of_good_cover

/-- info: 'TopComb.OverlapHelly.exists_forall_mem_family_of_good_cover' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OverlapHelly.exists_forall_mem_family_of_good_cover

-- Proposition 8.
#check TopComb.OverlapHelly.exists_weak_net_of_continuousOn

/-- info: 'TopComb.OverlapHelly.exists_weak_net_of_continuousOn' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OverlapHelly.exists_weak_net_of_continuousOn

-- Lemma 14.
#check TopComb.OverlapHelly.exists_map_poly_mem_of_mem_support

/-- info: 'TopComb.OverlapHelly.exists_map_poly_mem_of_mem_support' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OverlapHelly.exists_map_poly_mem_of_mem_support

-- Proposition 10 with the density of the faces.
#check TopComb.OverlapHelly.HasOverlapProperty.exists_fiber_meets_fraction

/-- info: 'TopComb.OverlapHelly.HasOverlapProperty.exists_fiber_meets_fraction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OverlapHelly.HasOverlapProperty.exists_fiber_meets_fraction

-- The constant depends on the density.
#check TopComb.OverlapHelly.exists_intervals_hasOverlapProperty_one

/-- info: 'TopComb.OverlapHelly.exists_intervals_hasOverlapProperty_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OverlapHelly.exists_intervals_hasOverlapProperty_one
