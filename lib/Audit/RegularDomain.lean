module

import TopComb.Index.RegularDomain.Param
import TopComb.Index.RegularDomain.Structure
import TopComb.Index.RegularDomain.Double
import TopComb.Index.RegularDomain.Cut

/-! # Regular domains in manifolds with boundary -/

-- TopComb.Index.RegularDomain.Param

#check TopComb.exists_scalarNormalForm
/-- info: 'TopComb.exists_scalarNormalForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_scalarNormalForm

#check TopComb.DomainParam
/-- info: 'TopComb.DomainParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DomainParam

#check TopComb.DomainParam.exists_of_extension
/-- info: 'TopComb.DomainParam.exists_of_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DomainParam.exists_of_extension

#check TopComb.DomainParam.exists_of_pos
/-- info: 'TopComb.DomainParam.exists_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DomainParam.exists_of_pos

-- TopComb.Index.RegularDomain.Structure

#check TopComb.IsRegularDomain
/-- info: 'TopComb.IsRegularDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRegularDomain

#check TopComb.DomainParam.modelCoord
/-- info: 'TopComb.DomainParam.modelCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DomainParam.modelCoord

#check TopComb.DomainParam.modelCoord_mem
/-- info: 'TopComb.DomainParam.modelCoord_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DomainParam.modelCoord_mem

#check TopComb.DomainParam.continuous_modelCoord
/-- info: 'TopComb.DomainParam.continuous_modelCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DomainParam.continuous_modelCoord

#check TopComb.DomainParam.domainInv
/-- info: 'TopComb.DomainParam.domainInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DomainParam.domainInv

#check TopComb.DomainParam.coe_domainInv
/-- info: 'TopComb.DomainParam.coe_domainInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DomainParam.coe_domainInv

#check TopComb.DomainParam.modelCoord_halfSpacePoint
/-- info: 'TopComb.DomainParam.modelCoord_halfSpacePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DomainParam.modelCoord_halfSpacePoint

#check TopComb.DomainParam.domainChart
/-- info: 'TopComb.DomainParam.domainChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DomainParam.domainChart

#check TopComb.DomainParam.model_domainChart
/-- info: 'TopComb.DomainParam.model_domainChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DomainParam.model_domainChart

#check TopComb.DomainParam.smooth_symm
/-- info: 'TopComb.DomainParam.smooth_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DomainParam.smooth_symm

#check TopComb.DomainParam.smooth_extension
/-- info: 'TopComb.DomainParam.smooth_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DomainParam.smooth_extension

#check TopComb.DomainParam.domainChart_zero_iff
/-- info: 'TopComb.DomainParam.domainChart_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DomainParam.domainChart_zero_iff

#check TopComb.IsDomainStructure
/-- info: 'TopComb.IsDomainStructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDomainStructure

#check TopComb.IsRegularDomain.exists_chartedSpace
/-- info: 'TopComb.IsRegularDomain.exists_chartedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRegularDomain.exists_chartedSpace

#check TopComb.IsDomainStructure.injective_mfderiv
/-- info: 'TopComb.IsDomainStructure.injective_mfderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDomainStructure.injective_mfderiv

#check TopComb.IsDomainStructure.contMDiff_iff
/-- info: 'TopComb.IsDomainStructure.contMDiff_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDomainStructure.contMDiff_iff

-- TopComb.Index.RegularDomain.Double

#check TopComb.RegularDouble
/-- info: 'TopComb.RegularDouble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularDouble

#check TopComb.DomainParam.sq
/-- info: 'TopComb.DomainParam.sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DomainParam.sq

#check TopComb.DomainParam.contDiff_sq
/-- info: 'TopComb.DomainParam.contDiff_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DomainParam.contDiff_sq

#check TopComb.DomainParam.sq_mem
/-- info: 'TopComb.DomainParam.sq_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DomainParam.sq_mem

#check TopComb.DomainParam.foldInv
/-- info: 'TopComb.DomainParam.foldInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DomainParam.foldInv

#check TopComb.DomainParam.coe_foldInv
/-- info: 'TopComb.DomainParam.coe_foldInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DomainParam.coe_foldInv

#check TopComb.DomainParam.nonneg_of_double
/-- info: 'TopComb.DomainParam.nonneg_of_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DomainParam.nonneg_of_double

#check TopComb.DomainParam.sq_coordinate
/-- info: 'TopComb.DomainParam.sq_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DomainParam.sq_coordinate

#check TopComb.DomainParam.foldChart
/-- info: 'TopComb.DomainParam.foldChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DomainParam.foldChart

#check TopComb.DomainParam.isEmbeddedChart_foldChart
/-- info: 'TopComb.DomainParam.isEmbeddedChart_foldChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DomainParam.isEmbeddedChart_foldChart

#check TopComb.DomainParam.sheetInv
/-- info: 'TopComb.DomainParam.sheetInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DomainParam.sheetInv

#check TopComb.DomainParam.coe_sheetInv
/-- info: 'TopComb.DomainParam.coe_sheetInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DomainParam.coe_sheetInv

#check TopComb.DomainParam.smooth_sheet
/-- info: 'TopComb.DomainParam.smooth_sheet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DomainParam.smooth_sheet

#check TopComb.DomainParam.sheetChart
/-- info: 'TopComb.DomainParam.sheetChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DomainParam.sheetChart

#check TopComb.DomainParam.isEmbeddedChart_sheetChart
/-- info: 'TopComb.DomainParam.isEmbeddedChart_sheetChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DomainParam.isEmbeddedChart_sheetChart

#check TopComb.doubleHeight
/-- info: 'TopComb.doubleHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.doubleHeight

#check TopComb.IsRegularDomain.exists_double
/-- info: 'TopComb.IsRegularDomain.exists_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRegularDomain.exists_double

#check TopComb.halfDoubleHomeomorph
/-- info: 'TopComb.halfDoubleHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfDoubleHomeomorph

#check TopComb.IsRegularDomain.exists_equivariant_triangulation
/-- info: 'TopComb.IsRegularDomain.exists_equivariant_triangulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRegularDomain.exists_equivariant_triangulation

-- TopComb.Index.RegularDomain.Cut

#check TopComb.exists_invariant_boundaryDefiningFunction_finite
/-- info: 'TopComb.exists_invariant_boundaryDefiningFunction_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_invariant_boundaryDefiningFunction_finite

#check TopComb.exists_invariant_cutoff_finite
/-- info: 'TopComb.exists_invariant_cutoff_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_invariant_cutoff_finite

#check TopComb.exists_param_interior
/-- info: 'TopComb.exists_param_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_param_interior

#check TopComb.exists_invariant_regularDomain
/-- info: 'TopComb.exists_invariant_regularDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_invariant_regularDomain
