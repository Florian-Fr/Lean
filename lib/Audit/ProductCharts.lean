module

import TopComb.Manifold.ProductCharts

/-!
# Axiom audit of mixed second derivatives in product charts

Checks the results of `TopComb/Manifold/ProductCharts.lean`, used for Proposition 3.9 of
arXiv:2107.09816 on products of smooth manifolds. Each guard records the actual transitive axiom
list.

Run with `lake env lean -DwarningAsError=true Audit/ProductCharts.lean` from `lib/`.
-/

#check TopComb.fderiv_fderiv_prodMap_apply

/--
info: 'TopComb.fderiv_fderiv_prodMap_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fderiv_fderiv_prodMap_apply

#check TopComb.contDiffAt_comp_prod_symm_of_mem_maximalAtlas

/--
info: 'TopComb.contDiffAt_comp_prod_symm_of_mem_maximalAtlas' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiffAt_comp_prod_symm_of_mem_maximalAtlas
