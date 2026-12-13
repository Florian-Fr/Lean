import TopComb.Combinatorics.HallZeroSum

/-!
# M. Hall's theorem on zero-sum sequences: statements and axiom audit

M. Hall's theorem (1952) for finite abelian groups and its exchange step, used for Theorems 1.4
and 5.6 of arXiv:2310.17065.
-/

#check TopComb.HallZeroSum.not_sameCycle_swap_mul
#check TopComb.HallZeroSum.exists_injective_of_not_sameCycle
#check TopComb.HallZeroSum.exists_injective_of_two_change
#check TopComb.HallZeroSum.exists_equiv_sub_of_sum_eq_zero
#check TopComb.HallZeroSum.sum_eq_zero_iff_exists_equiv_sub
#check TopComb.HallZeroSum.exists_equiv_bijective_add

/--
info: 'TopComb.HallZeroSum.not_sameCycle_swap_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HallZeroSum.not_sameCycle_swap_mul

/--
info: 'TopComb.HallZeroSum.exists_injective_of_not_sameCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HallZeroSum.exists_injective_of_not_sameCycle

/--
info: 'TopComb.HallZeroSum.exists_injective_of_two_change' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HallZeroSum.exists_injective_of_two_change

/--
info: 'TopComb.HallZeroSum.exists_equiv_sub_of_sum_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HallZeroSum.exists_equiv_sub_of_sum_eq_zero

/--
info: 'TopComb.HallZeroSum.sum_eq_zero_iff_exists_equiv_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HallZeroSum.sum_eq_zero_iff_exists_equiv_sub

/--
info: 'TopComb.HallZeroSum.exists_equiv_bijective_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HallZeroSum.exists_equiv_bijective_add
