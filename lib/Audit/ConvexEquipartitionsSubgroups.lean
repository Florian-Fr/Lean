module

import Mathlib.Tactic.NormNum.Prime
import TopComb.ConvexEquipartitions.CyclicMaps

/-!
# Axiom audit: maps from configuration spaces that are equivariant for a subgroup

The statements on `H`-maps, `H ≤ 𝔖_n`, from the space of `n` different points of `ℝ^d` to
`W_n^{⊕(d-1)} ∖ 0` and its unit sphere, for groups of index prime to `p`, groups with a block system
and cyclic groups, and a check that they depend on no axioms beyond `propext`, `Classical.choice`
and `Quot.sound`. The examples are the cyclic groups of order four and five in the plane.
-/

open TopComb TopComb.ConvexEquipartitions

/-- Four points in the plane: there is a `ℤ/4`-map to the 2-sphere `S(W_4)`. -/
example : ∃ f : Configuration.Tuple 4 2 → Fin 4 → Fin 1 → ℝ,
    IsSubgroupMap (Subgroup.zpowers (finRotate 4)) tupAct tupAct {x | Function.Injective x}
      (SW 4 1) f :=
  (exists_isSubgroupMap_finRotate_conf_SW_iff (by norm_num) le_rfl).2 (by norm_num)

/-- Five points in the plane: there is no `ℤ/5`-map to the 3-sphere `S(W_5)`. -/
example : ¬∃ f : Configuration.Tuple 5 2 → Fin 5 → Fin 1 → ℝ,
    IsSubgroupMap (Subgroup.zpowers (finRotate 5)) tupAct tupAct {x | Function.Injective x}
      (SW 5 1) f :=
  not_exists_isSubgroupMap_finRotate_prime_conf_SW (by norm_num) le_rfl

#check @TopComb.IsSrMap.isSubgroupMap
/--
info: 'TopComb.IsSrMap.isSubgroupMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSrMap.isSubgroupMap

#check @TopComb.IsSubgroupMap.comp
/--
info: 'TopComb.IsSubgroupMap.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSubgroupMap.comp

#check @TopComb.exists_isSubgroupMap_SW_iff
/--
info: 'TopComb.exists_isSubgroupMap_SW_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isSubgroupMap_SW_iff

#check @TopComb.TopObstruction.isEqv_obs
/--
info: 'TopComb.TopObstruction.isEqv_obs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.isEqv_obs

#check @TopComb.ConvexEquipartitions.exists_eq_zero_of_suspComplex_subgroup
/--
info: 'TopComb.ConvexEquipartitions.exists_eq_zero_of_suspComplex_subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.exists_eq_zero_of_suspComplex_subgroup

#check @TopComb.ConvexEquipartitions.not_exists_isSubgroupMap_cellComplex_Wne
/--
info: 'TopComb.ConvexEquipartitions.not_exists_isSubgroupMap_cellComplex_Wne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.not_exists_isSubgroupMap_cellComplex_Wne

#check @TopComb.ConvexEquipartitions.not_exists_isSubgroupMap_injective_Wne
/--
info: 'TopComb.ConvexEquipartitions.not_exists_isSubgroupMap_injective_Wne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.not_exists_isSubgroupMap_injective_Wne

#check @TopComb.ConvexEquipartitions.not_exists_isSubgroupMap_injective_SW
/--
info: 'TopComb.ConvexEquipartitions.not_exists_isSubgroupMap_injective_SW' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.not_exists_isSubgroupMap_injective_SW

#check @TopComb.ConvexEquipartitions.not_exists_isSubgroupMap_conf_Wne
/--
info: 'TopComb.ConvexEquipartitions.not_exists_isSubgroupMap_conf_Wne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.not_exists_isSubgroupMap_conf_Wne

#check @TopComb.ConvexEquipartitions.not_exists_isSubgroupMap_conf_SW
/--
info: 'TopComb.ConvexEquipartitions.not_exists_isSubgroupMap_conf_SW' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.not_exists_isSubgroupMap_conf_SW

#check @TopComb.ConvexEquipartitions.not_exists_isSubgroupMap_sylow_conf_SW
/--
info: 'TopComb.ConvexEquipartitions.not_exists_isSubgroupMap_sylow_conf_SW' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.not_exists_isSubgroupMap_sylow_conf_SW

#check @TopComb.ConvexEquipartitions.not_dvd_index_zpowers_finRotate
/--
info: 'TopComb.ConvexEquipartitions.not_dvd_index_zpowers_finRotate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.not_dvd_index_zpowers_finRotate

#check @TopComb.ConvexEquipartitions.not_exists_isSubgroupMap_finRotate_prime_conf_SW
/--
info: 'TopComb.ConvexEquipartitions.not_exists_isSubgroupMap_finRotate_prime_conf_SW' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.not_exists_isSubgroupMap_finRotate_prime_conf_SW

#check @TopComb.ConvexEquipartitions.blockCell_eq_of_classRank_eq
/--
info: 'TopComb.ConvexEquipartitions.blockCell_eq_of_classRank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.blockCell_eq_of_classRank_eq

#check @TopComb.ConvexEquipartitions.card_le_of_mem_blockComplex
/--
info: 'TopComb.ConvexEquipartitions.card_le_of_mem_blockComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.card_le_of_mem_blockComplex

#check @TopComb.ConvexEquipartitions.eq_one_of_smul_blockCell
/--
info: 'TopComb.ConvexEquipartitions.eq_one_of_smul_blockCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.eq_one_of_smul_blockCell

#check @TopComb.ConvexEquipartitions.freeCx_blockComplex
/--
info: 'TopComb.ConvexEquipartitions.freeCx_blockComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.freeCx_blockComplex

#check @TopComb.ConvexEquipartitions.linMap_comp_ne_zero
/--
info: 'TopComb.ConvexEquipartitions.linMap_comp_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.linMap_comp_ne_zero

#check @TopComb.ConvexEquipartitions.exists_isSubgroupMap_cellComplex_Wne_of_setoid
/--
info: 'TopComb.ConvexEquipartitions.exists_isSubgroupMap_cellComplex_Wne_of_setoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.exists_isSubgroupMap_cellComplex_Wne_of_setoid

#check @TopComb.ConvexEquipartitions.exists_isSubgroupMap_injective_Wne_of_setoid
/--
info: 'TopComb.ConvexEquipartitions.exists_isSubgroupMap_injective_Wne_of_setoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.exists_isSubgroupMap_injective_Wne_of_setoid

#check @TopComb.ConvexEquipartitions.exists_isSubgroupMap_conf_SW_of_setoid
/--
info: 'TopComb.ConvexEquipartitions.exists_isSubgroupMap_conf_SW_of_setoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.exists_isSubgroupMap_conf_SW_of_setoid

#check @TopComb.ConvexEquipartitions.exists_isSubgroupMap_finRotate_injective_Wne_of_sq_dvd
/--
info: 'TopComb.ConvexEquipartitions.exists_isSubgroupMap_finRotate_injective_Wne_of_sq_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.exists_isSubgroupMap_finRotate_injective_Wne_of_sq_dvd

#check @TopComb.ConvexEquipartitions.exists_isSubgroupMap_finRotate_injective_Wne_iff
/--
info: 'TopComb.ConvexEquipartitions.exists_isSubgroupMap_finRotate_injective_Wne_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.exists_isSubgroupMap_finRotate_injective_Wne_iff

#check @TopComb.ConvexEquipartitions.exists_isSubgroupMap_finRotate_injective_SW_iff
/--
info: 'TopComb.ConvexEquipartitions.exists_isSubgroupMap_finRotate_injective_SW_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.exists_isSubgroupMap_finRotate_injective_SW_iff

#check @TopComb.ConvexEquipartitions.exists_isSubgroupMap_finRotate_conf_Wne_iff
/--
info: 'TopComb.ConvexEquipartitions.exists_isSubgroupMap_finRotate_conf_Wne_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.exists_isSubgroupMap_finRotate_conf_Wne_iff

#check @TopComb.ConvexEquipartitions.exists_isSubgroupMap_finRotate_conf_SW_iff
/--
info: 'TopComb.ConvexEquipartitions.exists_isSubgroupMap_finRotate_conf_SW_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.exists_isSubgroupMap_finRotate_conf_SW_iff
