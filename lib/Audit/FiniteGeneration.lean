module

import TopComb.Homotopy.FiniteGeneration.EilenbergMacLane
import TopComb.Homotopy.FiniteGeneration.Serre

/-! # Axiom audit of the library: finitely generated homotopy groups

Prints the statements of `TopComb/Homotopy/FiniteGeneration` on the homology of homotopy fibres and
of Eilenberg–MacLane spaces and on Serre's theorems for simply connected spaces (homotopy groups are
finitely generated, or finite `p`-groups, if the homology groups in positive degrees are), and
checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/FiniteGeneration.lean`. -/

#check TopComb.finite_middle_of_exact
/-- info: 'TopComb.finite_middle_of_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_middle_of_exact

#check TopComb.finite_range_of_finite_quotient
/-- info: 'TopComb.finite_range_of_finite_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_range_of_finite_quotient

#check TopComb.ChainResolution.shortExact
/-- info: 'TopComb.ChainResolution.shortExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainResolution.shortExact

#check TopComb.ChainResolution.finite_homology
/-- info: 'TopComb.ChainResolution.finite_homology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainResolution.finite_homology

#check TopComb.ChainResolution.finite_homology_zero
/-- info: 'TopComb.ChainResolution.finite_homology_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainResolution.finite_homology_zero

#check TopComb.ChainResolution.d_comp_d
/-- info: 'TopComb.ChainResolution.d_comp_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainResolution.d_comp_d

#check TopComb.ChainResolution.d_comp_ε
/-- info: 'TopComb.ChainResolution.d_comp_ε' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainResolution.d_comp_ε

#check TopComb.ChainResolution.epi_ε
/-- info: 'TopComb.ChainResolution.epi_ε' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainResolution.epi_ε

#check TopComb.ChainResolution.exact_succ
/-- info: 'TopComb.ChainResolution.exact_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainResolution.exact_succ

#check TopComb.ChainResolution.exact_zero
/-- info: 'TopComb.ChainResolution.exact_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainResolution.exact_zero

#check TopComb.ChainResolution.exact_zero_of_extraDegeneracy
/-- info: 'TopComb.ChainResolution.exact_zero_of_extraDegeneracy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainResolution.exact_zero_of_extraDegeneracy

#check TopComb.ChainResolution.exact_succ_of_extraDegeneracy
/-- info: 'TopComb.ChainResolution.exact_succ_of_extraDegeneracy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainResolution.exact_succ_of_extraDegeneracy

#check TopComb.ChainResolution.alternatingFaceMap_f
/-- info: 'TopComb.ChainResolution.alternatingFaceMap_f' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainResolution.alternatingFaceMap_f

#check TopComb.ChainResolution.alternatingFaceMap_comp_hom
/-- info: 'TopComb.ChainResolution.alternatingFaceMap_comp_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainResolution.alternatingFaceMap_comp_hom

#check TopComb.cechResolution_K
/-- info: 'TopComb.cechResolution_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cechResolution_K

#check TopComb.cechResolution_d_zero
/-- info: 'TopComb.cechResolution_d_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cechResolution_d_zero

#check TopComb.finite_sigmaObj_module
/-- info: 'TopComb.finite_sigmaObj_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_sigmaObj_module

#check TopComb.finite_of_isZero_module
/-- info: 'TopComb.finite_of_isZero_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_of_isZero_module

#check TopComb.finite_homology_zero_of_pathConnectedSpace
/-- info: 'TopComb.finite_homology_zero_of_pathConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_homology_zero_of_pathConnectedSpace

#check TopComb.finite_quotient_range_of_exact
/-- info: 'TopComb.finite_quotient_range_of_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_quotient_range_of_exact

#check TopComb.finite_torOne_of_surjective
/-- info: 'TopComb.finite_torOne_of_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_torOne_of_surjective

#check TopComb.finite_torOne_module
/-- info: 'TopComb.finite_torOne_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_torOne_module

#check TopComb.finite_torOne_of_isZero
/-- info: 'TopComb.finite_torOne_of_isZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_torOne_of_isZero

#check TopComb.finite_homology_tensorObj
/-- info: 'TopComb.finite_homology_tensorObj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_homology_tensorObj

#check TopComb.isIso_pointFiber_snd
/-- info: 'TopComb.isIso_pointFiber_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_pointFiber_snd

#check TopComb.finite_homology_pointPair
/-- info: 'TopComb.finite_homology_pointPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_homology_pointPair

#check TopComb.finite_homology_prodPair
/-- info: 'TopComb.finite_homology_prodPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_homology_prodPair

#check TopComb.finite_quotient_range_prod
/-- info: 'TopComb.finite_quotient_range_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_quotient_range_prod

#check TopComb.finite_homology_prod
/-- info: 'TopComb.finite_homology_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_homology_prod

#check TopComb.pathFiberHomotopyEquiv_snd
/-- info: 'TopComb.pathFiberHomotopyEquiv_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pathFiberHomotopyEquiv_snd

#check TopComb.isIso_homologyMap_pathFiberHomotopyEquiv
/-- info: 'TopComb.isIso_homologyMap_pathFiberHomotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_homologyMap_pathFiberHomotopyEquiv

#check TopComb.finite_homology_pathFiber
/-- info: 'TopComb.finite_homology_pathFiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_homology_pathFiber

#check TopComb.finite_ker_pathFiber
/-- info: 'TopComb.finite_ker_pathFiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_ker_pathFiber

#check TopComb.pathFiberNerveπ_base
/-- info: 'TopComb.pathFiberNerveπ_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pathFiberNerveπ_base

#check TopComb.pathFiberNerveTail_π
/-- info: 'TopComb.pathFiberNerveTail_π' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pathFiberNerveTail_π

#check TopComb.pathFiberNerveTail_base
/-- info: 'TopComb.pathFiberNerveTail_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pathFiberNerveTail_base

#check TopComb.pathFiberNerveBwd_π_zero
/-- info: 'TopComb.pathFiberNerveBwd_π_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pathFiberNerveBwd_π_zero

#check TopComb.pathFiberNerveBwd_π_succ
/-- info: 'TopComb.pathFiberNerveBwd_π_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pathFiberNerveBwd_π_succ

#check TopComb.pathFiberNerveBwd_tail
/-- info: 'TopComb.pathFiberNerveBwd_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pathFiberNerveBwd_tail

#check TopComb.pathFiberNerveFwd_proj
/-- info: 'TopComb.pathFiberNerveFwd_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pathFiberNerveFwd_proj

#check TopComb.isIso_pathFiberNerveπ_zero
/-- info: 'TopComb.isIso_pathFiberNerveπ_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_pathFiberNerveπ_zero

#check TopComb.exists_lift_pathFiberProj
/-- info: 'TopComb.exists_lift_pathFiberProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lift_pathFiberProj

#check TopComb.pathConnectedSpace_pathFiberNerve
/-- info: 'TopComb.pathConnectedSpace_pathFiberNerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pathConnectedSpace_pathFiberNerve

#check TopComb.finite_homology_pathFiberNerve
/-- info: 'TopComb.finite_homology_pathFiberNerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_homology_pathFiberNerve

#check TopComb.finite_homology_of_pathFiber
/-- info: 'TopComb.finite_homology_of_pathFiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_homology_of_pathFiber

#check TopComb.finite_ker_of_mono_comp
/-- info: 'TopComb.finite_ker_of_mono_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_ker_of_mono_comp

#check TopComb.finite_range_sub_of_section
/-- info: 'TopComb.finite_range_sub_of_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_range_sub_of_section

#check TopComb.finite_range_pathFiberResolution_d_zero
/-- info: 'TopComb.finite_range_pathFiberResolution_d_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_range_pathFiberResolution_d_zero

#check TopComb.finite_homology_pathFiber_of_base
/-- info: 'TopComb.finite_homology_pathFiber_of_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_homology_pathFiber_of_base

#check TopComb.finite_homology_classifyingSpace
/-- info: 'TopComb.finite_homology_classifyingSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_homology_classifyingSpace

#check TopComb.IsEilenbergMacLaneSpace.finite_homology_one_of_fg
/-- info: 'TopComb.IsEilenbergMacLaneSpace.finite_homology_one_of_fg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEilenbergMacLaneSpace.finite_homology_one_of_fg

#check TopComb.IsEilenbergMacLaneSpace.finite_homology_of_fg
/-- info: 'TopComb.IsEilenbergMacLaneSpace.finite_homology_of_fg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEilenbergMacLaneSpace.finite_homology_of_fg

#check TopComb.WhiteheadInduction.homotopyGroup_add
/-- info: 'TopComb.WhiteheadInduction.homotopyGroup_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WhiteheadInduction.homotopyGroup_add

#check TopComb.WhiteheadInduction.homotopyGroup
/-- info: 'TopComb.WhiteheadInduction.homotopyGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WhiteheadInduction.homotopyGroup

#check TopComb.WhiteheadInduction.congr
/-- info: 'TopComb.WhiteheadInduction.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WhiteheadInduction.congr

#check TopComb.WhiteheadInduction.cover
/-- info: 'TopComb.WhiteheadInduction.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WhiteheadInduction.cover

#check TopComb.WhiteheadInduction.first
/-- info: 'TopComb.WhiteheadInduction.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WhiteheadInduction.first

#check TopComb.WhiteheadInduction.of_weakEquiv
/-- info: 'TopComb.WhiteheadInduction.of_weakEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WhiteheadInduction.of_weakEquiv

#check TopComb.moduleFinite_int_iff_fg
/-- info: 'TopComb.moduleFinite_int_iff_fg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.moduleFinite_int_iff_fg

#check TopComb.fg_homotopyGroup_of_connected
/-- info: 'TopComb.fg_homotopyGroup_of_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fg_homotopyGroup_of_connected

#check TopComb.finiteHomology_cover
/-- info: 'TopComb.finiteHomology_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteHomology_cover

#check TopComb.finiteHomology_whiteheadInduction
/-- info: 'TopComb.finiteHomology_whiteheadInduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteHomology_whiteheadInduction

#check TopComb.fg_homotopyGroup_of_forall_finite_homology
/-- info: 'TopComb.fg_homotopyGroup_of_forall_finite_homology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fg_homotopyGroup_of_forall_finite_homology

#check TopComb.subsingleton_homology_iff_tensorProduct
/-- info: 'TopComb.subsingleton_homology_iff_tensorProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_homology_iff_tensorProduct

#check TopComb.exists_isLocalization_away_int
/-- info: 'TopComb.exists_isLocalization_away_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isLocalization_away_int

#check TopComb.subsingleton_homology_away_iff
/-- info: 'TopComb.subsingleton_homology_away_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_homology_away_iff

#check TopComb.primaryHomology_cover
/-- info: 'TopComb.primaryHomology_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.primaryHomology_cover

#check TopComb.primaryHomology_whiteheadInduction
/-- info: 'TopComb.primaryHomology_whiteheadInduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.primaryHomology_whiteheadInduction

#check TopComb.finite_homotopyGroup_of_forall_isPrimary_homology
/-- info: 'TopComb.finite_homotopyGroup_of_forall_isPrimary_homology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_homotopyGroup_of_forall_isPrimary_homology
