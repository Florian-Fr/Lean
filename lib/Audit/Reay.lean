import TopComb.Convex.HyperplaneFace
import TopComb.LinAlg.AffineCodimensionBound

/-!
# Axiom audit: Reay

Statements and transitive axiom checks for the convex-hull lifting lemmas
(`Convex/HyperplaneFace.lean`) and the codimension bounds in strong general position
(`LinAlg/AffineCodimensionBound.lean`) used by arXiv:1608.04279.
-/

#check TopComb.exists_mem_disjoint_of_card_lt

/--
info: 'TopComb.exists_mem_disjoint_of_card_lt' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_disjoint_of_card_lt

#check TopComb.linearMap_nonneg_of_mem_convexHull

/--
info: 'TopComb.linearMap_nonneg_of_mem_convexHull' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearMap_nonneg_of_mem_convexHull

#check TopComb.mem_convexHull_zero_of_nonneg

/--
info: 'TopComb.mem_convexHull_zero_of_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_convexHull_zero_of_nonneg

#check TopComb.dim_add_one_le_card_add_acodim

/--
info: 'TopComb.dim_add_one_le_card_add_acodim' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dim_add_one_le_card_add_acodim

#check TopComb.StrongGenPos.sum_acodim_le_of_mem

/--
info: 'TopComb.StrongGenPos.sum_acodim_le_of_mem' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongGenPos.sum_acodim_le_of_mem

#check TopComb.card_mul_le_mul_sum_of_subsets

/--
info: 'TopComb.card_mul_le_mul_sum_of_subsets' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_mul_le_mul_sum_of_subsets
