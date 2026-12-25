import TopComb.Index.ProjectiveCollapse.Action
import TopComb.Index.ProjectiveCollapse.Map

/-! # An involution of the complex projective plane and a map of degree one to the sphere: audit -/

-- TopComb.Index.ProjectiveCollapse.Action

#check TopComb.ProjectiveCollapse.Source
/-- info: 'TopComb.ProjectiveCollapse.Source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.Source

#check TopComb.ProjectiveCollapse.pt
/-- info: 'TopComb.ProjectiveCollapse.pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.pt

#check TopComb.ProjectiveCollapse.exists_pt
/-- info: 'TopComb.ProjectiveCollapse.exists_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.exists_pt

#check TopComb.ProjectiveCollapse.pt_eq_pt_iff
/-- info: 'TopComb.ProjectiveCollapse.pt_eq_pt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.pt_eq_pt_iff

#check TopComb.ProjectiveCollapse.flip
/-- info: 'TopComb.ProjectiveCollapse.flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.flip

#check TopComb.ProjectiveCollapse.flip_one
/-- info: 'TopComb.ProjectiveCollapse.flip_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.flip_one

#check TopComb.ProjectiveCollapse.flip_mul
/-- info: 'TopComb.ProjectiveCollapse.flip_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.flip_mul

#check TopComb.ProjectiveCollapse.flip_injective
/-- info: 'TopComb.ProjectiveCollapse.flip_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.flip_injective

#check TopComb.ProjectiveCollapse.smul_pt
/-- info: 'TopComb.ProjectiveCollapse.smul_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.smul_pt

#check TopComb.ProjectiveCollapse.isLocallyLinear_source
/-- info: 'TopComb.ProjectiveCollapse.isLocallyLinear_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.isLocallyLinear_source

#check TopComb.ProjectiveCollapse.neg_one_smul_eq_iff
/-- info: 'TopComb.ProjectiveCollapse.neg_one_smul_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.neg_one_smul_eq_iff

#check TopComb.ProjectiveCollapse.mem_fixed_iff
/-- info: 'TopComb.ProjectiveCollapse.mem_fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.mem_fixed_iff

#check TopComb.ProjectiveCollapse.stabilizer_eq
/-- info: 'TopComb.ProjectiveCollapse.stabilizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.stabilizer_eq

#check TopComb.ProjectiveCollapse.freePoint
/-- info: 'TopComb.ProjectiveCollapse.freePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.freePoint

#check TopComb.ProjectiveCollapse.stabilizer_freePoint
/-- info: 'TopComb.ProjectiveCollapse.stabilizer_freePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.stabilizer_freePoint

#check TopComb.ProjectiveCollapse.line
/-- info: 'TopComb.ProjectiveCollapse.line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.line

#check TopComb.ProjectiveCollapse.line_injective
/-- info: 'TopComb.ProjectiveCollapse.line_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.line_injective

#check TopComb.ProjectiveCollapse.continuous_line
/-- info: 'TopComb.ProjectiveCollapse.continuous_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.continuous_line

#check TopComb.ProjectiveCollapse.two_le_coveringDim_fixed
/-- info: 'TopComb.ProjectiveCollapse.two_le_coveringDim_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.two_le_coveringDim_fixed

#check TopComb.ProjectiveCollapse.Rep
/-- info: 'TopComb.ProjectiveCollapse.Rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.Rep

#check TopComb.ProjectiveCollapse.rep_ext
/-- info: 'TopComb.ProjectiveCollapse.rep_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.rep_ext

#check TopComb.ProjectiveCollapse.repEquiv
/-- info: 'TopComb.ProjectiveCollapse.repEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.repEquiv

#check TopComb.ProjectiveCollapse.rep
/-- info: 'TopComb.ProjectiveCollapse.rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.rep

#check TopComb.ProjectiveCollapse.rep_apply
/-- info: 'TopComb.ProjectiveCollapse.rep_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.rep_apply

#check TopComb.ProjectiveCollapse.Target
/-- info: 'TopComb.ProjectiveCollapse.Target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.Target

#check TopComb.ProjectiveCollapse.targetAction
/-- info: 'TopComb.ProjectiveCollapse.targetAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.targetAction

#check TopComb.ProjectiveCollapse.coe_smul
/-- info: 'TopComb.ProjectiveCollapse.coe_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.coe_smul

#check TopComb.ProjectiveCollapse.finrank_fixedVec_bot
/-- info: 'TopComb.ProjectiveCollapse.finrank_fixedVec_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.finrank_fixedVec_bot

#check TopComb.ProjectiveCollapse.finrank_fixedVec_top
/-- info: 'TopComb.ProjectiveCollapse.finrank_fixedVec_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.finrank_fixedVec_top

#check TopComb.ProjectiveCollapse.coveringDim_fixed_target
/-- info: 'TopComb.ProjectiveCollapse.coveringDim_fixed_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.coveringDim_fixed_target

#check TopComb.ProjectiveCollapse.coveringDim_target
/-- info: 'TopComb.ProjectiveCollapse.coveringDim_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.coveringDim_target

#check TopComb.ProjectiveCollapse.finrank_model
/-- info: 'TopComb.ProjectiveCollapse.finrank_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.finrank_model

#check TopComb.ProjectiveCollapse.coveringDim_source
/-- info: 'TopComb.ProjectiveCollapse.coveringDim_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.coveringDim_source

-- TopComb.Index.ProjectiveCollapse.Map

#check TopComb.ProjectiveCollapse.tail
/-- info: 'TopComb.ProjectiveCollapse.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.tail

#check TopComb.ProjectiveCollapse.size
/-- info: 'TopComb.ProjectiveCollapse.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.size

#check TopComb.ProjectiveCollapse.value
/-- info: 'TopComb.ProjectiveCollapse.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.value

#check TopComb.ProjectiveCollapse.tail_smul
/-- info: 'TopComb.ProjectiveCollapse.tail_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.tail_smul

#check TopComb.ProjectiveCollapse.eq_zero_of_tail
/-- info: 'TopComb.ProjectiveCollapse.eq_zero_of_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.eq_zero_of_tail

#check TopComb.ProjectiveCollapse.size_pos
/-- info: 'TopComb.ProjectiveCollapse.size_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.size_pos

#check TopComb.ProjectiveCollapse.size_smul
/-- info: 'TopComb.ProjectiveCollapse.size_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.size_smul

#check TopComb.ProjectiveCollapse.norm_value
/-- info: 'TopComb.ProjectiveCollapse.norm_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.norm_value

#check TopComb.ProjectiveCollapse.value_smul
/-- info: 'TopComb.ProjectiveCollapse.value_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.value_smul

#check TopComb.ProjectiveCollapse.tail_flip
/-- info: 'TopComb.ProjectiveCollapse.tail_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.tail_flip

#check TopComb.ProjectiveCollapse.value_flip
/-- info: 'TopComb.ProjectiveCollapse.value_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.value_flip

#check TopComb.ProjectiveCollapse.collapse
/-- info: 'TopComb.ProjectiveCollapse.collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.collapse

#check TopComb.ProjectiveCollapse.coe_collapse_pt
/-- info: 'TopComb.ProjectiveCollapse.coe_collapse_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.coe_collapse_pt

#check TopComb.ProjectiveCollapse.isEquiv_collapse
/-- info: 'TopComb.ProjectiveCollapse.isEquiv_collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.isEquiv_collapse

#check TopComb.ProjectiveCollapse.collapse_smul
/-- info: 'TopComb.ProjectiveCollapse.collapse_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.collapse_smul

#check TopComb.ProjectiveCollapse.centre
/-- info: 'TopComb.ProjectiveCollapse.centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.centre

#check TopComb.ProjectiveCollapse.affinePart
/-- info: 'TopComb.ProjectiveCollapse.affinePart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.affinePart

#check TopComb.ProjectiveCollapse.isOpen_affinePart
/-- info: 'TopComb.ProjectiveCollapse.isOpen_affinePart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.isOpen_affinePart

#check TopComb.ProjectiveCollapse.one_add_fst
/-- info: 'TopComb.ProjectiveCollapse.one_add_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.one_add_fst

#check TopComb.ProjectiveCollapse.smul_tail_eq
/-- info: 'TopComb.ProjectiveCollapse.smul_tail_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.smul_tail_eq

#check TopComb.ProjectiveCollapse.apply_zero_ne
/-- info: 'TopComb.ProjectiveCollapse.apply_zero_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.apply_zero_ne

#check TopComb.ProjectiveCollapse.injOn_collapse
/-- info: 'TopComb.ProjectiveCollapse.injOn_collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.injOn_collapse

#check TopComb.ProjectiveCollapse.centre_mem
/-- info: 'TopComb.ProjectiveCollapse.centre_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.centre_mem

#check TopComb.ProjectiveCollapse.degree_collapse
/-- info: 'TopComb.ProjectiveCollapse.degree_collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.degree_collapse

#check TopComb.ProjectiveCollapse.deg_collapse
/-- info: 'TopComb.ProjectiveCollapse.deg_collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.deg_collapse

#check TopComb.ProjectiveCollapse.normalizerConcordant
/-- info: 'TopComb.ProjectiveCollapse.normalizerConcordant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.normalizerConcordant

#check TopComb.ProjectiveCollapse.nonempty_fixedRow
/-- info: 'TopComb.ProjectiveCollapse.nonempty_fixedRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.nonempty_fixedRow

#check TopComb.ProjectiveCollapse.pole
/-- info: 'TopComb.ProjectiveCollapse.pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.pole

#check TopComb.ProjectiveCollapse.smul_pole
/-- info: 'TopComb.ProjectiveCollapse.smul_pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.smul_pole

#check TopComb.ProjectiveCollapse.isPGroup_units
/-- info: 'TopComb.ProjectiveCollapse.isPGroup_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.isPGroup_units

#check TopComb.ProjectiveCollapse.two_dvd_orbitCoeff
/-- info: 'TopComb.ProjectiveCollapse.two_dvd_orbitCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.two_dvd_orbitCoeff

#check TopComb.ProjectiveCollapse.exists_normalModel
/-- info: 'TopComb.ProjectiveCollapse.exists_normalModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveCollapse.exists_normalModel
