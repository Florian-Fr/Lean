module

import TopComb.ConfigurationCells.PlaneStability

/-! # Axiom audit of the library: the mod-2 cohomology of unordered configurations

The group of degree `i` of the space of unordered configurations in `ℝ^d` is the cohomology of the
complex of cells with the incidence numbers of `Rays` modulo `2`
(`nonempty_linearEquiv_cohomology`). In the plane the Betti numbers are the numbers of multisets of
powers of `2` (`finrank_plane`), and adding a point induces a surjective map
(`pull_stabilize_surjective`). The examples at the end evaluate Betti numbers.
Run with `lake env lean -DwarningAsError=true Audit/ConfigurationCellsEquality.lean`. -/

#check @TopComb.ConfigurationCells.connecting_eq_sum
/-- info: 'TopComb.ConfigurationCells.connecting_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.connecting_eq_sum
#check @TopComb.ConfigurationCells.pull_delta
/-- info: 'TopComb.ConfigurationCells.pull_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.pull_delta
#check @TopComb.ConfigurationCells.res_delta
/-- info: 'TopComb.ConfigurationCells.res_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.res_delta
#check @TopComb.ConfigurationCells.exists_delta_eq
/-- info: 'TopComb.ConfigurationCells.exists_delta_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.exists_delta_eq
#check @TopComb.ConfigurationCells.pull_delta_eq_zero
/-- info: 'TopComb.ConfigurationCells.pull_delta_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.pull_delta_eq_zero
#check @TopComb.ConfigurationCells.iSup_range_cellDelta
/-- info: 'TopComb.ConfigurationCells.iSup_range_cellDelta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.iSup_range_cellDelta
#check @TopComb.ConfigurationCells.exists_res_cellDelta_eq
/-- info: 'TopComb.ConfigurationCells.exists_res_cellDelta_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.exists_res_cellDelta_eq
#check @TopComb.ConfigurationCells.sum_cellDelta_res
/-- info: 'TopComb.ConfigurationCells.sum_cellDelta_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.sum_cellDelta_res
#check @TopComb.ConfigurationCells.exists_linkClass
/-- info: 'TopComb.ConfigurationCells.exists_linkClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.exists_linkClass
#check @TopComb.ConfigurationCells.exists_isConstant_sub_smul
/-- info: 'TopComb.ConfigurationCells.exists_isConstant_sub_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.exists_isConstant_sub_smul
#check @TopComb.ConfigurationCells.even_card_rayPerms
/-- info: 'TopComb.ConfigurationCells.even_card_rayPerms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.even_card_rayPerms
#check @TopComb.ConfigurationCells.coboundary_apply
/-- info: 'TopComb.ConfigurationCells.coboundary_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.coboundary_apply
#check @TopComb.ConfigurationCells.coboundary_zero
/-- info: 'TopComb.ConfigurationCells.coboundary_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.coboundary_zero
#check @TopComb.ConfigurationCells.coboundary_comp
/-- info: 'TopComb.ConfigurationCells.coboundary_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.coboundary_comp
#check @TopComb.ConfigurationCells.cellClassMap_surjective
/-- info: 'TopComb.ConfigurationCells.cellClassMap_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.cellClassMap_surjective
#check @TopComb.ConfigurationCells.linkValues_cellClassMap
/-- info: 'TopComb.ConfigurationCells.linkValues_cellClassMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.linkValues_cellClassMap
#check @TopComb.ConfigurationCells.cellClassMap_linkValues
/-- info: 'TopComb.ConfigurationCells.cellClassMap_linkValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.cellClassMap_linkValues
#check @TopComb.ConfigurationCells.range_linkValues
/-- info: 'TopComb.ConfigurationCells.range_linkValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.range_linkValues
#check @TopComb.ConfigurationCells.finrank_upTo_add_two
/-- info: 'TopComb.ConfigurationCells.finrank_upTo_add_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.finrank_upTo_add_two
#check @TopComb.ConfigurationCells.sum_finrank_upTo
/-- info: 'TopComb.ConfigurationCells.sum_finrank_upTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.sum_finrank_upTo
#check @TopComb.ConfigurationCells.finrank_unordered_add_rank
/-- info: 'TopComb.ConfigurationCells.finrank_unordered_add_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.finrank_unordered_add_rank
#check @TopComb.ConfigurationCells.finrank_unordered_add_range
/-- info: 'TopComb.ConfigurationCells.finrank_unordered_add_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.finrank_unordered_add_range
#check @TopComb.ConfigurationCells.nonempty_linearEquiv_cohomology
/-- info: 'TopComb.ConfigurationCells.nonempty_linearEquiv_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.nonempty_linearEquiv_cohomology
#check @TopComb.ConfigurationCells.nonempty_linearEquiv_cohomology_zero
/-- info: 'TopComb.ConfigurationCells.nonempty_linearEquiv_cohomology_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.nonempty_linearEquiv_cohomology_zero
#check @TopComb.ConfigurationCells.coboundary_binarySum
/-- info: 'TopComb.ConfigurationCells.coboundary_binarySum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.coboundary_binarySum
#check @TopComb.ConfigurationCells.binarySum_injective
/-- info: 'TopComb.ConfigurationCells.binarySum_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.binarySum_injective
#check @TopComb.ConfigurationCells.finrank_range_binarySum
/-- info: 'TopComb.ConfigurationCells.finrank_range_binarySum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.finrank_range_binarySum
#check @TopComb.ConfigurationCells.disjoint_range_binarySum
/-- info: 'TopComb.ConfigurationCells.disjoint_range_binarySum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.disjoint_range_binarySum
#check @TopComb.ConfigurationCells.finrank_plane
/-- info: 'TopComb.ConfigurationCells.finrank_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.finrank_plane
#check @TopComb.ConfigurationCells.nontrivial_plane_iff
/-- info: 'TopComb.ConfigurationCells.nontrivial_plane_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.nontrivial_plane_iff
#check @TopComb.ConfigurationCells.stabilize_mem_cellSet
/-- info: 'TopComb.ConfigurationCells.stabilize_mem_cellSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.stabilize_mem_cellSet
#check @TopComb.ConfigurationCells.stabilize_mem_chartSet
/-- info: 'TopComb.ConfigurationCells.stabilize_mem_chartSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.stabilize_mem_chartSet
#check @TopComb.ConfigurationCells.pull_stabilizeUpTo_cellClassMap
/-- info: 'TopComb.ConfigurationCells.pull_stabilizeUpTo_cellClassMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.pull_stabilizeUpTo_cellClassMap
#check @TopComb.ConfigurationCells.pull_upTo_injective
/-- info: 'TopComb.ConfigurationCells.pull_upTo_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.pull_upTo_injective
#check @TopComb.ConfigurationCells.range_pull_upTo
/-- info: 'TopComb.ConfigurationCells.range_pull_upTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.range_pull_upTo
#check @TopComb.ConfigurationCells.ker_coboundary_eq_sup
/-- info: 'TopComb.ConfigurationCells.ker_coboundary_eq_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.ker_coboundary_eq_sup
#check @TopComb.ConfigurationCells.pull_stabilize_surjective
/-- info: 'TopComb.ConfigurationCells.pull_stabilize_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.pull_stabilize_surjective
#check @TopComb.ConfigurationCells.pull_stabilize_bijective
/-- info: 'TopComb.ConfigurationCells.pull_stabilize_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCells.pull_stabilize_bijective

open Module TopComb.ConfigurationCells
open TopComb.Height (F H)
open TopComb.Geometry (UnorderedEuclidean)

/-- For four points the group of degree `3` is not zero, since `4` is a power of `2`. -/
example : Nontrivial (H (UnorderedEuclidean 2 4) 3) :=
  (nontrivial_plane_iff (n := 4) (by decide)).mpr ⟨2, rfl⟩

/-- For three points the group of degree `2` is zero. -/
example : ¬ Nontrivial (H (UnorderedEuclidean 2 3) 2) := fun h ↦ by
  obtain ⟨e, he⟩ := (nontrivial_plane_iff (n := 3) (by decide)).mp h
  rcases e with _ | _ | e
  · omega
  · omega
  · rw [pow_succ, pow_succ] at he
    omega
