import TopComb.PersistentCech.Bound

/-!
# Axiom audit for persistent Čech and Vietoris–Rips Betti numbers

Section 3 and Theorem 6 of arXiv:2409.05241 and the Vietoris–Rips variant.
-/

#check TopComb.SetChain.RedHom.simplicialMap_eq_of_contiguous
/-- info: 'TopComb.SetChain.RedHom.simplicialMap_eq_of_contiguous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.RedHom.simplicialMap_eq_of_contiguous

#check TopComb.PersistentCech.inclusion_eq_comp_snap
/-- info: 'TopComb.PersistentCech.inclusion_eq_comp_snap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentCech.inclusion_eq_comp_snap

#check TopComb.PersistentCech.persistentBetti_le_snap
/-- info: 'TopComb.PersistentCech.persistentBetti_le_snap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentCech.persistentBetti_le_snap

#check TopComb.PersistentCech.finrank_redHom_le_faces
/-- info: 'TopComb.PersistentCech.finrank_redHom_le_faces' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentCech.finrank_redHom_le_faces

#check TopComb.PersistentCech.cech_union
/-- info: 'TopComb.PersistentCech.cech_union' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentCech.cech_union

#check TopComb.PersistentCech.rips_union
/-- info: 'TopComb.PersistentCech.rips_union' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentCech.rips_union

#check TopComb.PersistentCech.inclusion_eq_of_snap_eq
/-- info: 'TopComb.PersistentCech.inclusion_eq_of_snap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentCech.inclusion_eq_of_snap_eq

#check TopComb.PersistentCech.sub_mem_boundaries_of_snap_eq
/-- info: 'TopComb.PersistentCech.sub_mem_boundaries_of_snap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentCech.sub_mem_boundaries_of_snap_eq

#check TopComb.PersistentCech.cech_persistentBetti_le_snap
/-- info: 'TopComb.PersistentCech.cech_persistentBetti_le_snap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentCech.cech_persistentBetti_le_snap

#check TopComb.PersistentCech.separated_net
/-- info: 'TopComb.PersistentCech.separated_net' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentCech.separated_net

#check TopComb.PersistentCech.local_card
/-- info: 'TopComb.PersistentCech.local_card' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentCech.local_card

#check TopComb.PersistentCech.count_faces
/-- info: 'TopComb.PersistentCech.count_faces' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentCech.count_faces

#check TopComb.PersistentCech.exists_net_capacity
/-- info: 'TopComb.PersistentCech.exists_net_capacity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentCech.exists_net_capacity

#check TopComb.PersistentCech.persistentBetti_le_capacity
/-- info: 'TopComb.PersistentCech.persistentBetti_le_capacity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentCech.persistentBetti_le_capacity

#check TopComb.PersistentCech.cechBetti_le
/-- info: 'TopComb.PersistentCech.cechBetti_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentCech.cechBetti_le

#check TopComb.PersistentCech.ripsBetti_le
/-- info: 'TopComb.PersistentCech.ripsBetti_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentCech.ripsBetti_le

#check TopComb.PersistentCech.linear_bound_ratio
/-- info: 'TopComb.PersistentCech.linear_bound_ratio' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentCech.linear_bound_ratio

#check TopComb.PersistentCech.linear_bound
/-- info: 'TopComb.PersistentCech.linear_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentCech.linear_bound

#check TopComb.PersistentCech.linear_bound_rips
/-- info: 'TopComb.PersistentCech.linear_bound_rips' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentCech.linear_bound_rips
