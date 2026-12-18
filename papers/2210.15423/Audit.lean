import TransversalEquipartitions.GaleDuality
import TransversalEquipartitions.Sarkaria
import TransversalEquipartitions.Finite
import TransversalEquipartitions.Polytopes
import TransversalEquipartitions.Piercing
import TransversalEquipartitions.Reductions
import TransversalEquipartitions.RadonPairs
import TransversalEquipartitions.AvisRamos
import TransversalEquipartitions.TopReduction
import TransversalEquipartitions.Convex
import TransversalEquipartitions.TwoRadonPairs
import TransversalEquipartitions.Measures
import TransversalEquipartitions.NonfreeHomotopy
import TransversalEquipartitions.LowDimensions
import TransversalEquipartitions.ZeroFree
import TransversalEquipartitions.DegreeComputations
import TransversalEquipartitions.Theorem64
import TransversalEquipartitions.Proposition65
import TransversalEquipartitions.Proposition66
import TransversalEquipartitions.TransverseHomotopyCutoff
import TransversalEquipartitions.Proposition67

/-!
# Statement and axiom audit for arXiv:2210.15423

Every indexed theorem depends on the three foundational axioms displayed in its guard.
-/

#check TransversalEquipartitions.lemma_5_2
/--
info: 'TransversalEquipartitions.lemma_5_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.lemma_5_2

#check TransversalEquipartitions.exists_lemma_5_2_map
/--
info: 'TransversalEquipartitions.exists_lemma_5_2_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.exists_lemma_5_2_map

#check TransversalEquipartitions.equation_5_1
/--
info: 'TransversalEquipartitions.equation_5_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.equation_5_1

#check TransversalEquipartitions.equation_5_2
/--
info: 'TransversalEquipartitions.equation_5_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.equation_5_2

#check TransversalEquipartitions.equation_5_3
/--
info: 'TransversalEquipartitions.equation_5_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.equation_5_3

#check TransversalEquipartitions.degree_lifted_reference_modEq_four
/--
info: 'TransversalEquipartitions.degree_lifted_reference_modEq_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.degree_lifted_reference_modEq_four

#check TransversalEquipartitions.exists_zero_of_degree_computations
/--
info: 'TransversalEquipartitions.exists_zero_of_degree_computations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.exists_zero_of_degree_computations

#check TransversalEquipartitions.IsRadonPair
#check TransversalEquipartitions.IsMinRadonPair
#check TransversalEquipartitions.KGColorable
#check TransversalEquipartitions.Pierces
#check TransversalEquipartitions.orthant
#check TransversalEquipartitions.IsPointEquipartition
#check TransversalEquipartitions.PointEquipartProp
#check TransversalEquipartitions.pointDelta
#check TransversalEquipartitions.LinearPiercing
#check TransversalEquipartitions.AffinePiercing
#check TransversalEquipartitions.AvoidsFamily
#check TransversalEquipartitions.RadonForm
#check TransversalEquipartitions.U
#check TransversalEquipartitions.IsRadonPairFor
#check TransversalEquipartitions.IsMinRadonPairFor
#check TransversalEquipartitions.TopRadonForm

#check TransversalEquipartitions.theorem_1_1

/--
info: 'TransversalEquipartitions.theorem_1_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_1

#check TransversalEquipartitions.theorem_1_2

/--
info: 'TransversalEquipartitions.theorem_1_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_2

#check TransversalEquipartitions.theorem_1_8

/--
info: 'TransversalEquipartitions.theorem_1_8' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_8

#check TransversalEquipartitions.proposition_2_1_i

/--
info: 'TransversalEquipartitions.proposition_2_1_i' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.proposition_2_1_i

#check TransversalEquipartitions.proposition_2_1_ii

/--
info: 'TransversalEquipartitions.proposition_2_1_ii' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.proposition_2_1_ii

#check TransversalEquipartitions.proposition_2_2

/--
info: 'TransversalEquipartitions.proposition_2_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.proposition_2_2

#check TransversalEquipartitions.proposition_2_2_finset

/--
info: 'TransversalEquipartitions.proposition_2_2_finset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.proposition_2_2_finset

#check TransversalEquipartitions.theorem_1_2_convex

/--
info: 'TransversalEquipartitions.theorem_1_2_convex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_2_convex

#check TransversalEquipartitions.theorem_1_3

/--
info: 'TransversalEquipartitions.theorem_1_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_3

#check TransversalEquipartitions.theorem_1_3_le

/--
info: 'TransversalEquipartitions.theorem_1_3_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_3_le

#check TransversalEquipartitions.theorem_1_4_i

/--
info: 'TransversalEquipartitions.theorem_1_4_i' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_4_i

#check TransversalEquipartitions.theorem_1_5

/--
info: 'TransversalEquipartitions.theorem_1_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_5

#check TransversalEquipartitions.theorem_1_5_convex

/--
info: 'TransversalEquipartitions.theorem_1_5_convex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_5_convex

#check TransversalEquipartitions.theorem_1_6_t_neg_one

/--
info: 'TransversalEquipartitions.theorem_1_6_t_neg_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_6_t_neg_one

#check TransversalEquipartitions.theorem_1_6_t_neg_one_convex

/--
info: 'TransversalEquipartitions.theorem_1_6_t_neg_one_convex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_6_t_neg_one_convex

#check TransversalEquipartitions.theorem_1_6_three

/--
info: 'TransversalEquipartitions.theorem_1_6_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_6_three

#check TransversalEquipartitions.theorem_1_6_three_convex

/--
info: 'TransversalEquipartitions.theorem_1_6_three_convex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_6_three_convex

#check TransversalEquipartitions.theorem_1_9_t_neg_one

/--
info: 'TransversalEquipartitions.theorem_1_9_t_neg_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_9_t_neg_one

#check TransversalEquipartitions.theorem_1_9_three

/--
info: 'TransversalEquipartitions.theorem_1_9_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_9_three

#check TransversalEquipartitions.two_radon_pairs

/--
info: 'TransversalEquipartitions.two_radon_pairs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.two_radon_pairs

#check TransversalEquipartitions.lemma_3_1

/--
info: 'TransversalEquipartitions.lemma_3_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.lemma_3_1

#check TransversalEquipartitions.radonForm_of_linearPiercing

/--
info: 'TransversalEquipartitions.radonForm_of_linearPiercing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.radonForm_of_linearPiercing

#check TransversalEquipartitions.linearPiercing_of_radonForm

/--
info: 'TransversalEquipartitions.linearPiercing_of_radonForm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.linearPiercing_of_radonForm

#check TransversalEquipartitions.remark_3_2_piercing

/--
info: 'TransversalEquipartitions.remark_3_2_piercing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.remark_3_2_piercing

#check TransversalEquipartitions.remark_3_2

/--
info: 'TransversalEquipartitions.remark_3_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.remark_3_2

#check TransversalEquipartitions.theorem_3_3

/--
info: 'TransversalEquipartitions.theorem_3_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_3_3

#check TransversalEquipartitions.theorem_3_3_radon_piercing

/--
info: 'TransversalEquipartitions.theorem_3_3_radon_piercing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_3_3_radon_piercing

#check TransversalEquipartitions.theorem_3_3_piercing_equipart

/--
info: 'TransversalEquipartitions.theorem_3_3_piercing_equipart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_3_3_piercing_equipart

#check TransversalEquipartitions.remark_3_4

/--
info: 'TransversalEquipartitions.remark_3_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.remark_3_4

#check TransversalEquipartitions.theorem_4_1

/--
info: 'TransversalEquipartitions.theorem_4_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_4_1

#check TransversalEquipartitions.proposition_4_2

/--
info: 'TransversalEquipartitions.proposition_4_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.proposition_4_2

#check TransversalEquipartitions.proposition_7_1

/--
info: 'TransversalEquipartitions.proposition_7_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.proposition_7_1

#check TransversalEquipartitions.proposition_7_1_of_le

/--
info: 'TransversalEquipartitions.proposition_7_1_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.proposition_7_1_of_le

#check TransversalEquipartitions.avis_ramos

/--
info: 'TransversalEquipartitions.avis_ramos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.avis_ramos

#check TransversalEquipartitions.avis_ramos_pointDelta

/--
info: 'TransversalEquipartitions.avis_ramos_pointDelta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.avis_ramos_pointDelta

#check TransversalEquipartitions.AffinePiercing.convex

/--
info: 'TransversalEquipartitions.AffinePiercing.convex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.AffinePiercing.convex

#check TransversalEquipartitions.exists_inner_polytopes

/--
info: 'TransversalEquipartitions.exists_inner_polytopes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.exists_inner_polytopes

#check TransversalEquipartitions.theorem_5_1

/--
info: 'TransversalEquipartitions.theorem_5_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_5_1

#check TransversalEquipartitions.exists_nonfree_homotopy

/--
info: 'TransversalEquipartitions.exists_nonfree_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.exists_nonfree_homotopy

#check TransversalEquipartitions.proposition_5_3

/--
info: 'TransversalEquipartitions.proposition_5_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.proposition_5_3

#check TransversalEquipartitions.remark_5_4

/--
info: 'TransversalEquipartitions.remark_5_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.remark_5_4

#check TransversalEquipartitions.exists_nonfree_homotopy_on

/--
info: 'TransversalEquipartitions.exists_nonfree_homotopy_on' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.exists_nonfree_homotopy_on

#check TransversalEquipartitions.proposition_5_3_a

/--
info: 'TransversalEquipartitions.proposition_5_3_a' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.proposition_5_3_a

#check TransversalEquipartitions.remark_5_4_a

/--
info: 'TransversalEquipartitions.remark_5_4_a' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.remark_5_4_a

#check TransversalEquipartitions.proposition_6_2_b

/--
info: 'TransversalEquipartitions.proposition_6_2_b' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.proposition_6_2_b

#check TransversalEquipartitions.remark_6_3

/--
info: 'TransversalEquipartitions.remark_6_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.remark_6_3

#check TransversalEquipartitions.proposition_6_2_a

/--
info: 'TransversalEquipartitions.proposition_6_2_a' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.proposition_6_2_a

#check TransversalEquipartitions.remark_6_3_a

/--
info: 'TransversalEquipartitions.remark_6_3_a' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.remark_6_3_a

#check TransversalEquipartitions.proposition_6_2

/--
info: 'TransversalEquipartitions.proposition_6_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.proposition_6_2

#check TransversalEquipartitions.theorem_6_1

/--
info: 'TransversalEquipartitions.theorem_6_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_6_1

#check TransversalEquipartitions.theorem_1_9_t_zero

/--
info: 'TransversalEquipartitions.theorem_1_9_t_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_9_t_zero

#check TransversalEquipartitions.theorem_1_9_t_one

/--
info: 'TransversalEquipartitions.theorem_1_9_t_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_9_t_one

#check TransversalEquipartitions.theorem_1_9

/--
info: 'TransversalEquipartitions.theorem_1_9' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_9

#check TransversalEquipartitions.theorem_1_6_t_zero

/--
info: 'TransversalEquipartitions.theorem_1_6_t_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_6_t_zero

#check TransversalEquipartitions.theorem_1_6_t_one

/--
info: 'TransversalEquipartitions.theorem_1_6_t_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_6_t_one

#check TransversalEquipartitions.theorem_1_6

/--
info: 'TransversalEquipartitions.theorem_1_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_6

#check TransversalEquipartitions.theorem_1_6_t_zero_convex

/--
info: 'TransversalEquipartitions.theorem_1_6_t_zero_convex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_6_t_zero_convex

#check TransversalEquipartitions.theorem_1_6_t_one_convex

/--
info: 'TransversalEquipartitions.theorem_1_6_t_one_convex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_6_t_one_convex

#check TransversalEquipartitions.theorem_1_6_convex

/--
info: 'TransversalEquipartitions.theorem_1_6_convex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_6_convex

#check TransversalEquipartitions.theorem_1_7

/--
info: 'TransversalEquipartitions.theorem_1_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_7

#check TransversalEquipartitions.theorem_1_7_convex

/--
info: 'TransversalEquipartitions.theorem_1_7_convex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_7_convex

#check TransversalEquipartitions.theorem_1_4_ii

/--
info: 'TransversalEquipartitions.theorem_1_4_ii' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_4_ii

#check TransversalEquipartitions.theorem_1_4_iii

/--
info: 'TransversalEquipartitions.theorem_1_4_iii' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_4_iii

#check TransversalEquipartitions.theorem_1_4_iv

/--
info: 'TransversalEquipartitions.theorem_1_4_iv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_4_iv

#check TransversalEquipartitions.theorem_1_4_v

/--
info: 'TransversalEquipartitions.theorem_1_4_v' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_4_v

#check TransversalEquipartitions.theorem_1_4_vi

/--
info: 'TransversalEquipartitions.theorem_1_4_vi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_1_4_vi

#check TransversalEquipartitions.pointEquipartProp_of_equipartPropK

/--
info: 'TransversalEquipartitions.pointEquipartProp_of_equipartPropK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.pointEquipartProp_of_equipartPropK

#check TopComb.exists_radonPairs_of_admissibleOdd

/--
info: 'TopComb.exists_radonPairs_of_admissibleOdd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_radonPairs_of_admissibleOdd

#check TransversalEquipartitions.theorem_6_4

/--
info: 'TransversalEquipartitions.theorem_6_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.theorem_6_4

#check TransversalEquipartitions.mem_joinNonFreePart_iff

/--
info: 'TransversalEquipartitions.mem_joinNonFreePart_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.mem_joinNonFreePart_iff

#check TransversalEquipartitions.card_joinCW_topCells

/--
info: 'TransversalEquipartitions.card_joinCW_topCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.card_joinCW_topCells

#check TransversalEquipartitions.joinSubcomplex_cell_dim_le

/--
info: 'TransversalEquipartitions.joinSubcomplex_cell_dim_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.joinSubcomplex_cell_dim_le

#check TransversalEquipartitions.joinSubcomplex_has_top_cell

/--
info: 'TransversalEquipartitions.joinSubcomplex_has_top_cell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.joinSubcomplex_has_top_cell

#check TransversalEquipartitions.joinCWSkeleton_eq_joinSkeleton

/--
info: 'TransversalEquipartitions.joinCWSkeleton_eq_joinSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.joinCWSkeleton_eq_joinSkeleton

#check TransversalEquipartitions.proposition_6_5

/--
info: 'TransversalEquipartitions.proposition_6_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.proposition_6_5

#check TransversalEquipartitions.proposition_6_5_shielded

/--
info: 'TransversalEquipartitions.proposition_6_5_shielded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.proposition_6_5_shielded

#check TopComb.Dihedral.exists_odd_ncard_joinZeros

/--
info: 'TopComb.Dihedral.exists_odd_ncard_joinZeros' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.exists_odd_ncard_joinZeros

#check TopComb.Dihedral.exists_odd_ncard_joinZeros_of_isShielded

/--
info: 'TopComb.Dihedral.exists_odd_ncard_joinZeros_of_isShielded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.exists_odd_ncard_joinZeros_of_isShielded

#check TransversalEquipartitions.proposition_6_6

/--
info: 'TransversalEquipartitions.proposition_6_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.proposition_6_6

#check TransversalEquipartitions.contDiff_cutoffJoinMap_productMaps

/--
info: 'TransversalEquipartitions.contDiff_cutoffJoinMap_productMaps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.contDiff_cutoffJoinMap_productMaps

#check TransversalEquipartitions.proposition_6_7

/--
info: 'TransversalEquipartitions.proposition_6_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.proposition_6_7

#check TransversalEquipartitions.proposition_6_7_shielded

/--
info: 'TransversalEquipartitions.proposition_6_7_shielded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.proposition_6_7_shielded

#check TransversalEquipartitions.proposition_6_7_smooth

/--
info: 'TransversalEquipartitions.proposition_6_7_smooth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.proposition_6_7_smooth

#check TransversalEquipartitions.IsTransverseJoinHomotopy.isCompact_zeroBand

/--
info: 'TransversalEquipartitions.IsTransverseJoinHomotopy.isCompact_zeroBand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.IsTransverseJoinHomotopy.isCompact_zeroBand

#check TransversalEquipartitions.IsTransverseJoinHomotopy.exists_zeroManifold

/--
info: 'TransversalEquipartitions.IsTransverseJoinHomotopy.exists_zeroManifold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.IsTransverseJoinHomotopy.exists_zeroManifold

#check TransversalEquipartitions.proposition_6_7_of_proposition_6_6

/--
info: 'TransversalEquipartitions.proposition_6_7_of_proposition_6_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.proposition_6_7_of_proposition_6_6

#check TransversalEquipartitions.ProductHomotopicOn.diag

/--
info: 'TransversalEquipartitions.ProductHomotopicOn.diag' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.ProductHomotopicOn.diag

#check TransversalEquipartitions.ProductHomotopic.diag

/--
info: 'TransversalEquipartitions.ProductHomotopic.diag' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.ProductHomotopic.diag

#check TransversalEquipartitions.JoinHomotopicOn.diag

/--
info: 'TransversalEquipartitions.JoinHomotopicOn.diag' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.JoinHomotopicOn.diag

#check TransversalEquipartitions.JoinHomotopic.diag

/--
info: 'TransversalEquipartitions.JoinHomotopic.diag' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.JoinHomotopic.diag

#check TransversalEquipartitions.diagonal_coordinates

/--
info: 'TransversalEquipartitions.diagonal_coordinates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.diagonal_coordinates

#check TransversalEquipartitions.realize_diagonal

/--
info: 'TransversalEquipartitions.realize_diagonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.realize_diagonal

#check TransversalEquipartitions.loopParity

/--
info: 'TransversalEquipartitions.loopParity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.loopParity

#check TransversalEquipartitions.circle_loop

/--
info: 'TransversalEquipartitions.circle_loop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.circle_loop

#check TransversalEquipartitions.DiagonalPath.distinct_classes

/--
info: 'TransversalEquipartitions.DiagonalPath.distinct_classes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.DiagonalPath.distinct_classes

#check TransversalEquipartitions.separated_maps_of_eq

/--
info: 'TransversalEquipartitions.separated_maps_of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.separated_maps_of_eq

#check TransversalEquipartitions.counterexample_5_3

/--
info: 'TransversalEquipartitions.counterexample_5_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.counterexample_5_3

#check TransversalEquipartitions.counterexample_5_4_6_2

/--
info: 'TransversalEquipartitions.counterexample_5_4_6_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.counterexample_5_4_6_2

#check TransversalEquipartitions.counterexample_6_3

/--
info: 'TransversalEquipartitions.counterexample_6_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.counterexample_6_3

#check TransversalEquipartitions.exists_zero_free_two

/--
info: 'TransversalEquipartitions.exists_zero_free_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.exists_zero_free_two

#check TransversalEquipartitions.counterexample_6_5

/--
info: 'TransversalEquipartitions.counterexample_6_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TransversalEquipartitions.counterexample_6_5
