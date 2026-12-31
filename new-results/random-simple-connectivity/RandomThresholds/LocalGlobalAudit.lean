import RandomThresholds.LocalGlobalCaps
import RandomThresholds.LocalGlobalDualBond

/-! Axiom audit of the actual local-to-global partial endpoints. -/

open RandomThresholds.LocalGlobal

#print axioms TriangleIncidence.degree_sum
#print axioms TriangleIncidence.perimeter_add_twice_interior
#print axioms TriangleIncidence.perimeter_union
#print axioms FaceSplitTree.totalArea
#print axioms FaceSplitTree.totalPerimeter
#print axioms FaceSplitTree.Balanced.leaf_area
#print axioms FaceSplitTree.sqrt_split_gain
#print axioms FaceSplitTree.Balanced.cutCost_le_potential
#print axioms FaceSplitTree.Balanced.totalPerimeter_le
#print axioms exists_balanced_component_union
#print axioms TriangleIncidence.cut_le_removed
#print axioms TriangleIncidence.exists_split_of_dualSeparator
#print axioms TriangleIncidence.exists_balanced_tree
#print axioms region_bound
#print axioms local_to_global_of_regionDivision
#print axioms area_window_exclusion
#print axioms simplexIncidence
#print axioms DiskDomain.perimeter_eq_boundary
#print axioms DiskDomain.perimeter_le_three_area
#print axioms DrawnCircle.minimum_le
#print axioms DrawnCircle.exists_minimum
#print axioms DrawnCircle.perimeter_le_three_minimum
#print axioms TriangleIncidence.boundary_complement
#print axioms TriangleIncidence.same_mem_of_dualConnected
#print axioms TriangleIncidence.boundary_minimal_of_dual_bond
#print axioms capTriangle_card
#print axioms capTriangle_injective
#print axioms capTriangle_count
#print axioms capTriangle_mem
#print axioms base_simplicial
#print axioms edge_comp_spoke
#print axioms advance_cycle
#print axioms bottomWalk_spoke
#print axioms bottomCycle_null
