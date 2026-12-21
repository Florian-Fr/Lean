module

import TopComb.GroupTheory.NoncyclicPGroupQuotient
import TopComb.GroupTheory.PGroupTrivialFiltration

/-!
# Axiom audit for `p`-groups: quotients `ℤ/p × ℤ/p` and filtrations of representations

`GroupTheory/NoncyclicPGroupQuotient.lean` (tom Dieck, *Transformation Groups*, Lemma III.(5.3)) and
`GroupTheory/PGroupTrivialFiltration.lean` (Lemma III.(6.11)).
Every guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check TopComb.IsTrivialFiltration
/--
info: 'TopComb.IsTrivialFiltration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTrivialFiltration

#check TopComb.exists_isTrivialFiltration_of_isPGroup
/--
info: 'TopComb.exists_isTrivialFiltration_of_isPGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isTrivialFiltration_of_isPGroup

#check TopComb.exists_trivialFiltration_of_isPGroup
/--
info: 'TopComb.exists_trivialFiltration_of_isPGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_trivialFiltration_of_isPGroup

#check TopComb.index_inf_eq_sq_of_ne
/--
info: 'TopComb.index_inf_eq_sq_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.index_inf_eq_sq_of_ne

#check TopComb.exists_quotient_mulEquiv_zmod_prod_of_not_isCyclic
/--
info: 'TopComb.exists_quotient_mulEquiv_zmod_prod_of_not_isCyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_quotient_mulEquiv_zmod_prod_of_not_isCyclic
