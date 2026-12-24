import TopComb.Homology.ExcisiveCouple
import TopComb.Homology.ExcisiveCoupleReduced
import TopComb.Homology.ExcisiveCoupleCohomology
import TopComb.CW.SubcomplexCover
import TopComb.CW.ConnectivityGluing
import TopComb.CW.SubcomplexVanKampen
import TopComb.CW.FiniteSubcomplex
import TopComb.CW.CollapseWedge
import TopComb.CW.MaximalTree
import TopComb.CW.SphereWedge
import TopComb.Homology.ConeOnSubspace
import TopComb.Homology.SuspensionCone
import TopComb.Homotopy.Cofibration
import TopComb.Homotopy.ConeCollapse
import TopComb.Homotopy.MappingCylinderRetract
import TopComb.Homotopy.AttachEquiv
import TopComb.CW.AttachHomotopy

/-!
# Excisive couples, subcomplexes, attached cones and cofibrations: statements and axiom audit

Mayer–Vietoris sequences, van Kampen's theorem and connectivity for two subcomplexes, wedges of
spheres, the cone on a closed subspace, the suspension, cofibrations, and attaching cells along
homotopic maps.
-/

#check TopComb.IsExcisiveCouple.of_nhds
/--
info: 'TopComb.IsExcisiveCouple.of_nhds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.of_nhds

#check TopComb.IsExcisiveCouple.isIso_homologyMap
/--
info: 'TopComb.IsExcisiveCouple.isIso_homologyMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.isIso_homologyMap

#check TopComb.IsExcisiveCouple.smallIso_hom
/--
info: 'TopComb.IsExcisiveCouple.smallIso_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.smallIso_hom

#check TopComb.IsExcisiveCouple.homologyMap_ι_comp_δ
/--
info: 'TopComb.IsExcisiveCouple.homologyMap_ι_comp_δ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.homologyMap_ι_comp_δ

#check TopComb.IsExcisiveCouple.δ_toBiprod
/--
info: 'TopComb.IsExcisiveCouple.δ_toBiprod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.δ_toBiprod

#check TopComb.IsExcisiveCouple.fromBiprod_δ
/--
info: 'TopComb.IsExcisiveCouple.fromBiprod_δ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.fromBiprod_δ

#check TopComb.IsExcisiveCouple.toBiprod_fromBiprod
/--
info: 'TopComb.IsExcisiveCouple.toBiprod_fromBiprod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.toBiprod_fromBiprod

#check TopComb.IsExcisiveCouple.exact₁
/--
info: 'TopComb.IsExcisiveCouple.exact₁' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.exact₁

#check TopComb.IsExcisiveCouple.exact₂
/--
info: 'TopComb.IsExcisiveCouple.exact₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.exact₂

#check TopComb.IsExcisiveCouple.exact₃
/--
info: 'TopComb.IsExcisiveCouple.exact₃' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.exact₃

#check TopComb.IsExcisiveCouple.epi_fromBiprod_zero
/--
info: 'TopComb.IsExcisiveCouple.epi_fromBiprod_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.epi_fromBiprod_zero

#check TopComb.IsExcisiveCouple.δ_naturality
/--
info: 'TopComb.IsExcisiveCouple.δ_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.δ_naturality

#check TopComb.IsExcisiveCouple.toBiprod_naturality
/--
info: 'TopComb.IsExcisiveCouple.toBiprod_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.toBiprod_naturality

#check TopComb.IsExcisiveCouple.fromBiprod_naturality
/--
info: 'TopComb.IsExcisiveCouple.fromBiprod_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.fromBiprod_naturality

#check TopComb.IsExcisiveCouple.reducedToBiprod_fromBiprod
/--
info: 'TopComb.IsExcisiveCouple.reducedToBiprod_fromBiprod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.reducedToBiprod_fromBiprod

#check TopComb.IsExcisiveCouple.exists_reducedδ
/--
info: 'TopComb.IsExcisiveCouple.exists_reducedδ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.exists_reducedδ

#check TopComb.IsExcisiveCouple.reducedδ_ι
/--
info: 'TopComb.IsExcisiveCouple.reducedδ_ι' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.reducedδ_ι

#check TopComb.IsExcisiveCouple.reducedδ_toBiprod
/--
info: 'TopComb.IsExcisiveCouple.reducedδ_toBiprod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.reducedδ_toBiprod

#check TopComb.IsExcisiveCouple.reducedFromBiprod_δ
/--
info: 'TopComb.IsExcisiveCouple.reducedFromBiprod_δ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.reducedFromBiprod_δ

#check TopComb.IsExcisiveCouple.reduced_exact₁
/--
info: 'TopComb.IsExcisiveCouple.reduced_exact₁' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.reduced_exact₁

#check TopComb.IsExcisiveCouple.reduced_exact₂
/--
info: 'TopComb.IsExcisiveCouple.reduced_exact₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.reduced_exact₂

#check TopComb.IsExcisiveCouple.reduced_exact₃
/--
info: 'TopComb.IsExcisiveCouple.reduced_exact₃' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.reduced_exact₃

#check TopComb.IsExcisiveCouple.epi_reducedFromBiprod_zero
/--
info: 'TopComb.IsExcisiveCouple.epi_reducedFromBiprod_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.epi_reducedFromBiprod_zero

#check TopComb.IsExcisiveCouple.isIso_reducedδ
/--
info: 'TopComb.IsExcisiveCouple.isIso_reducedδ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.isIso_reducedδ

#check TopComb.IsExcisiveCouple.reducedδ_naturality
/--
info: 'TopComb.IsExcisiveCouple.reducedδ_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.reducedδ_naturality

#check TopComb.IsExcisiveCouple.isIso_cohomologyMap
/--
info: 'TopComb.IsExcisiveCouple.isIso_cohomologyMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.isIso_cohomologyMap

#check TopComb.IsExcisiveCouple.smallCohomologyIso_hom
/--
info: 'TopComb.IsExcisiveCouple.smallCohomologyIso_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.smallCohomologyIso_hom

#check TopComb.IsExcisiveCouple.cohomologyδ_toBiprod
/--
info: 'TopComb.IsExcisiveCouple.cohomologyδ_toBiprod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.cohomologyδ_toBiprod

#check TopComb.IsExcisiveCouple.cohomologyFromBiprod_δ
/--
info: 'TopComb.IsExcisiveCouple.cohomologyFromBiprod_δ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.cohomologyFromBiprod_δ

#check TopComb.IsExcisiveCouple.cohomology_exact₁
/--
info: 'TopComb.IsExcisiveCouple.cohomology_exact₁' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.cohomology_exact₁

#check TopComb.IsExcisiveCouple.cohomology_exact₂
/--
info: 'TopComb.IsExcisiveCouple.cohomology_exact₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.cohomology_exact₂

#check TopComb.IsExcisiveCouple.cohomology_exact₃
/--
info: 'TopComb.IsExcisiveCouple.cohomology_exact₃' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.cohomology_exact₃

#check TopComb.IsExcisiveCouple.mono_cohomologyToBiprod_zero
/--
info: 'TopComb.IsExcisiveCouple.mono_cohomologyToBiprod_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.mono_cohomologyToBiprod_zero

#check TopComb.IsExcisiveCouple.cohomologyδ_naturality
/--
info: 'TopComb.IsExcisiveCouple.cohomologyδ_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveCouple.cohomologyδ_naturality

#check TopComb.coe_radialNeighborhoodEquiv
/--
info: 'TopComb.coe_radialNeighborhoodEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_radialNeighborhoodEquiv

#check TopComb.quasiIso_chainComplexMap_inclusion
/--
info: 'TopComb.quasiIso_chainComplexMap_inclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quasiIso_chainComplexMap_inclusion

#check TopComb.isExcisiveCouple_sup
/--
info: 'TopComb.isExcisiveCouple_sup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isExcisiveCouple_sup

#check TopComb.isExcisiveCouple_of_union_eq_univ
/--
info: 'TopComb.isExcisiveCouple_of_union_eq_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isExcisiveCouple_of_union_eq_univ

#check TopComb.connGE_sup
/--
info: 'TopComb.connGE_sup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connGE_sup

#check TopComb.connGE_left_of_sup
/--
info: 'TopComb.connGE_left_of_sup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connGE_left_of_sup

#check TopComb.connGE_right_of_sup
/--
info: 'TopComb.connGE_right_of_sup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connGE_right_of_sup

#check TopComb.connGE_of_union_eq_univ
/--
info: 'TopComb.connGE_of_union_eq_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connGE_of_union_eq_univ

#check TopComb.connGE_left_of_union_eq_univ
/--
info: 'TopComb.connGE_left_of_union_eq_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connGE_left_of_union_eq_univ

#check TopComb.finiteInter_anti
/--
info: 'TopComb.finiteInter_anti' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteInter_anti

#check TopComb.mem_finiteInter
/--
info: 'TopComb.mem_finiteInter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_finiteInter

#check TopComb.fundamentalGroupIncl_comp
/--
info: 'TopComb.fundamentalGroupIncl_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fundamentalGroupIncl_comp

#check TopComb.fundamentalGroupVal_comp_incl
/--
info: 'TopComb.fundamentalGroupVal_comp_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fundamentalGroupVal_comp_incl

#check TopComb.nonempty_isColimit_of_existsUnique
/--
info: 'TopComb.nonempty_isColimit_of_existsUnique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_isColimit_of_existsUnique

#check TopComb.nonempty_isColimit_fundamentalGroupCocone
/--
info: 'TopComb.nonempty_isColimit_fundamentalGroupCocone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_isColimit_fundamentalGroupCocone

#check TopComb.existsUnique_fundamentalGroup_desc
/--
info: 'TopComb.existsUnique_fundamentalGroup_desc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_fundamentalGroup_desc

#check TopComb.nonempty_isColimit_fundamentalGroupCocone_subcomplex
/--
info: 'TopComb.nonempty_isColimit_fundamentalGroupCocone_subcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_isColimit_fundamentalGroupCocone_subcomplex

#check TopComb.isPushout_fundamentalGroup_subcomplex
/--
info: 'TopComb.isPushout_fundamentalGroup_subcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPushout_fundamentalGroup_subcomplex

#check TopComb.bijective_vanKampenLift_subcomplex
/--
info: 'TopComb.bijective_vanKampenLift_subcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_vanKampenLift_subcomplex

#check TopComb.coe_attachCell
/--
info: 'TopComb.coe_attachCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_attachCell

#check TopComb.mem_attachCell_I
/--
info: 'TopComb.mem_attachCell_I' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_attachCell_I

#check TopComb.self_mem_attachCell_I
/--
info: 'TopComb.self_mem_attachCell_I' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.self_mem_attachCell_I

#check TopComb.le_attachCell
/--
info: 'TopComb.le_attachCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_attachCell

#check TopComb.coe_unionSubcomplex
/--
info: 'TopComb.coe_unionSubcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_unionSubcomplex

#check TopComb.mem_unionSubcomplex_I
/--
info: 'TopComb.mem_unionSubcomplex_I' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_unionSubcomplex_I

#check TopComb.le_unionSubcomplex
/--
info: 'TopComb.le_unionSubcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_unionSubcomplex

#check TopComb.mem_subcomplexCells
/--
info: 'TopComb.mem_subcomplexCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_subcomplexCells

#check TopComb.finite_subcomplexCells_iff
/--
info: 'TopComb.finite_subcomplexCells_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_subcomplexCells_iff

#check TopComb.exists_finite_subcomplex_of_cell
/--
info: 'TopComb.exists_finite_subcomplex_of_cell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_finite_subcomplex_of_cell

#check TopComb.exists_finite_subcomplex_of_isCompact
/--
info: 'TopComb.exists_finite_subcomplex_of_isCompact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_finite_subcomplex_of_isCompact

#check TopComb.exists_collapse_sphereWedge
/--
info: 'TopComb.exists_collapse_sphereWedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_collapse_sphereWedge

#check TopComb.nonempty_homotopyEquiv_sphereWedge_of_contractible
/--
info: 'TopComb.nonempty_homotopyEquiv_sphereWedge_of_contractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_sphereWedge_of_contractible

#check TopComb.nonempty_homotopyEquiv_sphereWedge_of_forall_dim
/--
info: 'TopComb.nonempty_homotopyEquiv_sphereWedge_of_forall_dim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_sphereWedge_of_forall_dim

#check TopComb.connGE_of_contractibleSpace
/--
info: 'TopComb.connGE_of_contractibleSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connGE_of_contractibleSpace

#check TopComb.contractibleSpace_iff_forall_connGE
/--
info: 'TopComb.contractibleSpace_iff_forall_connGE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_iff_forall_connGE

#check TopComb.cwType_subcomplex
/--
info: 'TopComb.cwType_subcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwType_subcomplex

#check TopComb.exists_mem_chain_of_isCompact
/--
info: 'TopComb.exists_mem_chain_of_isCompact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_chain_of_isCompact

#check TopComb.contractibleSpace_unionSubcomplex
/--
info: 'TopComb.contractibleSpace_unionSubcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_unionSubcomplex

#check TopComb.exists_contractible_subcomplex_edge
/--
info: 'TopComb.exists_contractible_subcomplex_edge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_contractible_subcomplex_edge

#check TopComb.exists_contractible_subcomplex_forall_mem
/--
info: 'TopComb.exists_contractible_subcomplex_forall_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_contractible_subcomplex_forall_mem

#check TopComb.nonempty_homotopyEquiv_sphereWedge_zero
/--
info: 'TopComb.nonempty_homotopyEquiv_sphereWedge_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_sphereWedge_zero

#check TopComb.nonempty_homotopyEquiv_sphereWedge_one
/--
info: 'TopComb.nonempty_homotopyEquiv_sphereWedge_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_sphereWedge_one

#check TopComb.exists_homotopyEquiv_sphereWedge
/--
info: 'TopComb.exists_homotopyEquiv_sphereWedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_sphereWedge

#check TopComb.exists_homotopyEquiv_sphereWedge_univ
/--
info: 'TopComb.exists_homotopyEquiv_sphereWedge_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_sphereWedge_univ

#check TopComb.reducedToRelative_naturality
/--
info: 'TopComb.reducedToRelative_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedToRelative_naturality

#check TopComb.isIso_reducedToRelative
/--
info: 'TopComb.isIso_reducedToRelative' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_reducedToRelative

#check TopComb.mkBase_mem_closedCone_iff
/--
info: 'TopComb.mkBase_mem_closedCone_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mkBase_mem_closedCone_iff

#check TopComb.mkCyl_mem_closedCone
/--
info: 'TopComb.mkCyl_mem_closedCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mkCyl_mem_closedCone

#check TopComb.apex_mem_closedCone
/--
info: 'TopComb.apex_mem_closedCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.apex_mem_closedCone

#check TopComb.closedConeIncl_injective
/--
info: 'TopComb.closedConeIncl_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.closedConeIncl_injective

#check TopComb.isClosedEmbedding_closedConeIncl
/--
info: 'TopComb.isClosedEmbedding_closedConeIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedEmbedding_closedConeIncl

#check TopComb.contractibleSpace_closedCone
/--
info: 'TopComb.contractibleSpace_closedCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_closedCone

#check TopComb.upperConeSet_subset_closedCone
/--
info: 'TopComb.upperConeSet_subset_closedCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.upperConeSet_subset_closedCone

#check TopComb.isIso_singularHomologyMap_toClosedConePair
/--
info: 'TopComb.isIso_singularHomologyMap_toClosedConePair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_singularHomologyMap_toClosedConePair

#check TopComb.reducedHomologyConeIso_hom_comp
/--
info: 'TopComb.reducedHomologyConeIso_hom_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedHomologyConeIso_hom_comp

#check TopComb.reducedHomologyConeIso_mkBase
/--
info: 'TopComb.reducedHomologyConeIso_mkBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedHomologyConeIso_mkBase

#check TopComb.nonempty_reducedHomologySuspensionIso
/--
info: 'TopComb.nonempty_reducedHomologySuspensionIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_reducedHomologySuspensionIso

#check TopComb.IsCofibration.isEmbedding
/--
info: 'TopComb.IsCofibration.isEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCofibration.isEmbedding

#check TopComb.isCofibration_iff
/--
info: 'TopComb.isCofibration_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCofibration_iff

#check TopComb.isCofibration_subtypeVal_iff
/--
info: 'TopComb.isCofibration_subtypeVal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCofibration_subtypeVal_iff

#check TopComb.IsCofibration.isClosedEmbedding
/--
info: 'TopComb.IsCofibration.isClosedEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCofibration.isClosedEmbedding

#check TopComb.hasHomotopyExtensionProperty_closedCone
/--
info: 'TopComb.hasHomotopyExtensionProperty_closedCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasHomotopyExtensionProperty_closedCone

#check TopComb.coneCollapse_mkBase
/--
info: 'TopComb.coneCollapse_mkBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneCollapse_mkBase

#check TopComb.coneCollapse_of_mem
/--
info: 'TopComb.coneCollapse_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneCollapse_of_mem

#check TopComb.coneCollapse_eq_iff
/--
info: 'TopComb.coneCollapse_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneCollapse_eq_iff

#check TopComb.exists_homotopyEquiv_coneCollapse
/--
info: 'TopComb.exists_homotopyEquiv_coneCollapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_coneCollapse

#check TopComb.exists_homotopyEquiv_iff_mappingCylinder
/--
info: 'TopComb.exists_homotopyEquiv_iff_mappingCylinder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_iff_mappingCylinder

#check TopComb.exists_homotopyEquiv_of_homotopy_inl
/--
info: 'TopComb.exists_homotopyEquiv_of_homotopy_inl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_of_homotopy_inl

#check TopComb.exists_homotopyEquiv_attach
/--
info: 'TopComb.exists_homotopyEquiv_attach' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_attach

#check TopComb.exists_homotopyEquiv_attach_of_homotopic
/--
info: 'TopComb.exists_homotopyEquiv_attach_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_attach_of_homotopic

#check TopComb.isEmbedding_sumBoundaryInclusion
/--
info: 'TopComb.isEmbedding_sumBoundaryInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmbedding_sumBoundaryInclusion

#check TopComb.hasHomotopyExtensionProperty_range_sumBoundaryInclusion
/--
info: 'TopComb.hasHomotopyExtensionProperty_range_sumBoundaryInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasHomotopyExtensionProperty_range_sumBoundaryInclusion

#check TopComb.exists_homotopyEquiv_attachDisks
/--
info: 'TopComb.exists_homotopyEquiv_attachDisks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_attachDisks

#check TopComb.exists_homotopyEquiv_of_cell_homotopy
/--
info: 'TopComb.exists_homotopyEquiv_of_cell_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_of_cell_homotopy

#check TopComb.exists_homotopyEquiv_of_cell_homotopy_absolute
/--
info: 'TopComb.exists_homotopyEquiv_of_cell_homotopy_absolute' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_of_cell_homotopy_absolute

#check TopComb.exists_homotopyEquiv_of_attachingMap_homotopy
/--
info: 'TopComb.exists_homotopyEquiv_of_attachingMap_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_of_attachingMap_homotopy
