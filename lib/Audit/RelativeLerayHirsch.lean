module

import TopComb.RelativeLerayHirsch.ConePair
import TopComb.RelativeLerayHirsch.LocalProduct
import TopComb.RelativeLerayHirsch.Borel
import TopComb.Cohomology.PathConnectedDegreeZero
import TopComb.LocalizationFamilies.GeneratorModules

/-!
# Audit: the relative Leray–Hirsch theorem

The relative Leray–Hirsch theorem for local products and the Borel construction, cohomology in degree
zero of path connected spaces, and localization families for generator modules.
Every guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

/-! ### `ConePair` -/

/--
info: 'TopComb.ConePair.prodPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.prodPair

/--
info: 'TopComb.ConePair.prodPairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.prodPairMap

/--
info: 'TopComb.ConePair.prodPairMap_fst_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.prodPairMap_fst_apply

/--
info: 'TopComb.ConePair.fiberIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.fiberIncl

/--
info: 'TopComb.ConePair.fiberIncl_fst_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.fiberIncl_fst_apply

/--
info: 'TopComb.ConePair.fiberIncl_comp_prodPairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.fiberIncl_comp_prodPairMap

/--
info: 'TopComb.ConePair.isIso_prodPairMap_of_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.isIso_prodPairMap_of_homotopyEquiv

/--
info: 'TopComb.ConePair.isIso_ofSubsetMap_of_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.isIso_ofSubsetMap_of_prod

/--
info: 'TopComb.ConePair.PointExt' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.PointExt

/--
info: 'TopComb.ConePair.PointExt.pt' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.PointExt.pt

/--
info: 'TopComb.ConePair.PointExt.of' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.PointExt.of

/--
info: 'TopComb.ConePair.PointExt.of_injective' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.PointExt.of_injective

/--
info: 'TopComb.ConePair.PointExt.of_ne_pt' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.PointExt.of_ne_pt

/--
info: 'TopComb.ConePair.PointExt.eq_pt_or' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.PointExt.eq_pt_or

/--
info: 'TopComb.ConePair.continuous_pointExt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.continuous_pointExt

/--
info: 'TopComb.ConePair.isOpen_setOf_eq_some' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.isOpen_setOf_eq_some

/--
info: 'TopComb.ConePair.IsConePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.IsConePoint

/--
info: 'TopComb.ConePair.Cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.Cone

/--
info: 'TopComb.ConePair.Cone.height' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.Cone.height

/--
info: 'TopComb.ConePair.Cone.label' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.Cone.label

/--
info: 'TopComb.ConePair.Cone.continuous_height' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.Cone.continuous_height

/--
info: 'TopComb.ConePair.Cone.continuous_label' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.Cone.continuous_label

/--
info: 'TopComb.ConePair.Cone.mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.Cone.mk

/--
info: 'TopComb.ConePair.Cone.continuous_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.Cone.continuous_mk

/--
info: 'TopComb.ConePair.Cone.ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.Cone.ext

/--
info: 'TopComb.ConePair.Cone.exists_label' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.Cone.exists_label

/--
info: 'TopComb.ConePair.Cone.height_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.Cone.height_nonneg

/--
info: 'TopComb.ConePair.Cone.label_eq_none' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.Cone.label_eq_none

/--
info: 'TopComb.ConePair.tip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.tip

/--
info: 'TopComb.ConePair.away' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.away

/--
info: 'TopComb.ConePair.isOpen_tip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.isOpen_tip

/--
info: 'TopComb.ConePair.isOpen_away' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.isOpen_away

/--
info: 'TopComb.ConePair.awayTip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.awayTip

/--
info: 'TopComb.ConePair.awayProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.awayProj

/--
info: 'TopComb.ConePair.label_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.label_eq

/--
info: 'TopComb.ConePair.awayProj_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.awayProj_eq

/--
info: 'TopComb.ConePair.height_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.height_le_one

/--
info: 'TopComb.ConePair.awayProj_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.awayProj_mem

/--
info: 'TopComb.ConePair.mapsTo_awayProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.mapsTo_awayProj

/--
info: 'TopComb.ConePair.continuous_some' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.continuous_some

/--
info: 'TopComb.ConePair.awayMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.awayMk

/--
info: 'TopComb.ConePair.continuous_awayMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.continuous_awayMk

/--
info: 'TopComb.ConePair.awayProj_awayMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.awayProj_awayMk

/--
info: 'TopComb.ConePair.away_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.away_ext

/--
info: 'TopComb.ConePair.homotopic_of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.homotopic_of_eq

/--
info: 'TopComb.ConePair.slide' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.slide

/--
info: 'TopComb.ConePair.continuous_slide' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.continuous_slide

/--
info: 'TopComb.ConePair.slide_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.slide_zero

/--
info: 'TopComb.ConePair.slide_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.slide_one

/--
info: 'TopComb.ConePair.slide_mem_awayTip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.slide_mem_awayTip

/--
info: 'TopComb.ConePair.awayEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.awayEquiv

/--
info: 'TopComb.ConePair.awayTipProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.awayTipProj

/--
info: 'TopComb.ConePair.awayTipEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.awayTipEquiv

/--
info: 'TopComb.ConePair.awayTipEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.awayTipEquiv_apply

/--
info: 'TopComb.ConePair.awayIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.awayIncl

/--
info: 'TopComb.ConePair.mapsTo_awayIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.mapsTo_awayIncl

/--
info: 'TopComb.ConePair.isIso_toBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.isIso_toBase

/--
info: 'TopComb.ConePair.isIso_toCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConePair.isIso_toCone

/-! ### `LocalProduct` -/

/--
info: 'TopComb.exists_singularCohomologyπ_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_singularCohomologyπ_eq

/--
info: 'TopComb.singularCohomologyMap_map_singularCohomologyπ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularCohomologyMap_map_singularCohomologyπ

/--
info: 'TopComb.injective_singularCohomologyπ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_singularCohomologyπ

/--
info: 'TopComb.WithUnit' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WithUnit

/--
info: 'TopComb.unitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitClass

/--
info: 'TopComb.singularCohomologyMap_unitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularCohomologyMap_unitClass

/--
info: 'TopComb.withUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.withUnit

/--
info: 'TopComb.basis_withUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.basis_withUnit

/--
info: 'TopComb.prodPairProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodPairProj

/--
info: 'TopComb.lhSourceMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lhSourceMap_id

/--
info: 'TopComb.bijective_pairLerayHirsch_iff_of_isIso_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pairLerayHirsch_iff_of_isIso_map

/--
info: 'TopComb.basis_of_bijective_of_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.basis_of_bijective_of_bijective

/--
info: 'TopComb.bijective_pairLerayHirsch_prodPair_of_contractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pairLerayHirsch_prodPair_of_contractible

/--
info: 'TopComb.bijective_pairLerayHirsch_prodPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pairLerayHirsch_prodPair

/--
info: 'TopComb.isIso_singularCohomologyMap_of_isIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_singularCohomologyMap_of_isIso

/--
info: 'TopComb.PairChart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairChart

/--
info: 'TopComb.PairChart.fiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairChart.fiber

/--
info: 'TopComb.PairChart.sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairChart.sub

/--
info: 'TopComb.PairChart.pairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairChart.pairMap

/--
info: 'TopComb.PairChart.isIso_pairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairChart.isIso_pairMap

/--
info: 'TopComb.PairChart.fiberIncl_comp_pairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairChart.fiberIncl_comp_pairMap

/--
info: 'TopComb.PairChart.bijective_lerayHirschRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairChart.bijective_lerayHirschRestrict

/--
info: 'TopComb.bijective_pairLerayHirsch_of_localProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pairLerayHirsch_of_localProduct

/-! ### `Borel` -/

/--
info: 'TopComb.bijective_pairLerayHirsch_of_ofSubsetRange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pairLerayHirsch_of_ofSubsetRange

/--
info: 'TopComb.borelSndProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelSndProj

/--
info: 'TopComb.borelFiberAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelFiberAt

/--
info: 'TopComb.borelSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelSection

/--
info: 'TopComb.borelPairChartFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelPairChartFun

/--
info: 'TopComb.isOpenEmbedding_borelPairChartFun_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenEmbedding_borelPairChartFun_lift

/--
info: 'TopComb.bijective_borelPairChartFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_borelPairChartFun

/--
info: 'TopComb.borelPairChartHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelPairChartHomeomorph

/--
info: 'TopComb.borelMk_mem_range_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelMk_mem_range_iff

/--
info: 'TopComb.borelPairChart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelPairChart

/--
info: 'TopComb.borelPairFiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelPairFiber

/--
info: 'TopComb.bijective_pairLerayHirsch_borel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pairLerayHirsch_borel

/--
info: 'TopComb.singularCohomologyMap_borelPairFiber_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularCohomologyMap_borelPairFiber_eq

/--
info: 'TopComb.bijective_pairLerayHirsch_borel_of_pathConnectedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pairLerayHirsch_borel_of_pathConnectedSpace

/--
info: 'TopComb.borelPairFiberInclAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelPairFiberInclAt

/--
info: 'TopComb.singularCohomologyMap_borelPairFiberInclAt_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularCohomologyMap_borelPairFiberInclAt_eq

/--
info: 'TopComb.borelMk_mem_range_subMulActionIncl_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelMk_mem_range_subMulActionIncl_iff

/--
info: 'TopComb.bijective_pairLerayHirsch_borelBaseProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pairLerayHirsch_borelBaseProj

/--
info: 'TopComb.oneClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.oneClass

/--
info: 'TopComb.singularCohomologyMap_oneClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularCohomologyMap_oneClass

/--
info: 'TopComb.bijective_pullbackCup_of_oneClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pullbackCup_of_oneClass

/--
info: 'TopComb.basis_oneClass_complZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.basis_oneClass_complZero

/--
info: 'TopComb.ofSubsetIso_hom_fst_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofSubsetIso_hom_fst_apply

/--
info: 'TopComb.exists_iso_borelPairFiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_iso_borelPairFiber

/--
info: 'TopComb.borelThomRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelThomRestrict

/--
info: 'TopComb.span_borelPairFiber_thomClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.span_borelPairFiber_thomClass

/--
info: 'TopComb.bijective_borelThom_of_lerayHirsch' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_borelThom_of_lerayHirsch

/-! ### `PathConnectedDegreeZero` -/

/--
info: 'TopComb.cohomologyZeroEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomologyZeroEquiv

/-! ### `GeneratorModules` -/

/--
info: 'TopComb.coefficientMap_smul_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coefficientMap_smul_id

/--
info: 'TopComb.BorelClass.vanishesOn_of_trace_eq_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelClass.vanishesOn_of_trace_eq_top

/--
info: 'TopComb.annihilatorFamily_eq_borelFamily_of_trace_eq_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.annihilatorFamily_eq_borelFamily_of_trace_eq_top

/--
info: 'TopComb.annihilatorFamily_eq_borelFamily_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.annihilatorFamily_eq_borelFamily_of_free
