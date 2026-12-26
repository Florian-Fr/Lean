module

import TopComb.NormalFieldCuts.ParametricTransversality
import TopComb.NormalFieldCuts.NormalFields
import TopComb.NormalFieldCuts.AdaptedFunctions
import TopComb.NormalFieldCuts.BoundaryCollars
import TopComb.NormalFieldCuts.AdaptedExtensions
import TopComb.NormalFieldCuts.OrthogonalRetraction
import TopComb.NormalFieldCuts.ManifoldTube
import TopComb.NormalFieldCuts.InteriorCut
import TopComb.NormalFieldCuts.EmbeddedFields
import TopComb.NormalFieldCuts.GenericFields
import TopComb.NormalFieldCuts.FieldExtensions
import TopComb.NormalFieldCuts.InteriorOrientation
import TopComb.NormalFieldCuts.FiniteDimension
import TopComb.NormalFieldCuts.InvolutionIndex
import TopComb.NormalFieldCuts.FixedSetBundles
import TopComb.NormalFieldCuts.FixedSetSections
import TopComb.NormalFieldCuts.NormalRanks
import TopComb.NormalFieldCuts.TubePieces
import TopComb.NormalFieldCuts.SublevelSets
import TopComb.NormalFieldCuts.PieceSums
import TopComb.NormalFieldCuts.TubeIndex
import TopComb.NormalFieldCuts.IndexDecomposition
import TopComb.NormalFieldCuts.CollarFields
import TopComb.NormalFieldCuts.BoundaryTerm

/-! # Axiom audit of the library: normal fields and odd functions on manifolds with boundary

Prints the statements of `TopComb/NormalFieldCuts/` on normal fields along the fixed set of an
involution of a compact manifold with boundary, odd functions adapted to them, their tubes and
collars, and the index of the involution (Bredon, *Introduction to Compact Transformation Groups*,
Section VI.8, pp. 343-346), and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/NormalFieldCuts.lean`. -/

#check TopComb.NormalFieldCuts.exists_smooth_rightInverse
/-- info: 'TopComb.NormalFieldCuts.exists_smooth_rightInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_smooth_rightInverse

#check TopComb.NormalFieldCuts.exists_null_set_param
/-- info: 'TopComb.NormalFieldCuts.exists_null_set_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_null_set_param

#check TopComb.NormalFieldCuts.exists_null_set_param_manifold
/-- info: 'TopComb.NormalFieldCuts.exists_null_set_param_manifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_null_set_param_manifold

#check TopComb.NormalFieldCuts.IsNormalField
/-- info: 'TopComb.NormalFieldCuts.IsNormalField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsNormalField

#check TopComb.NormalFieldCuts.fieldDeriv
/-- info: 'TopComb.NormalFieldCuts.fieldDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.fieldDeriv

#check TopComb.NormalFieldCuts.zeroSet
/-- info: 'TopComb.NormalFieldCuts.zeroSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.zeroSet

#check TopComb.NormalFieldCuts.IsTransverseField
/-- info: 'TopComb.NormalFieldCuts.IsTransverseField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsTransverseField

#check TopComb.NormalFieldCuts.mvfderiv_directional
/-- info: 'TopComb.NormalFieldCuts.mvfderiv_directional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.mvfderiv_directional

#check TopComb.NormalFieldCuts.fieldDeriv_related
/-- info: 'TopComb.NormalFieldCuts.fieldDeriv_related' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.fieldDeriv_related

#check TopComb.NormalFieldCuts.mvfderiv_trivializationAt
/-- info: 'TopComb.NormalFieldCuts.mvfderiv_trivializationAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.mvfderiv_trivializationAt

#check TopComb.NormalFieldCuts.mvfderiv_eq_zero_of_fixed
/-- info: 'TopComb.NormalFieldCuts.mvfderiv_eq_zero_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.mvfderiv_eq_zero_of_fixed

#check TopComb.NormalFieldCuts.mfderiv_fieldDeriv
/-- info: 'TopComb.NormalFieldCuts.mfderiv_fieldDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.mfderiv_fieldDeriv

#check TopComb.NormalFieldCuts.IsAdapted
/-- info: 'TopComb.NormalFieldCuts.IsAdapted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsAdapted

#check TopComb.NormalFieldCuts.HasRegularZeros
/-- info: 'TopComb.NormalFieldCuts.HasRegularZeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.HasRegularZeros

#check TopComb.NormalFieldCuts.IsOddPair
/-- info: 'TopComb.NormalFieldCuts.IsOddPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOddPair

#check TopComb.NormalFieldCuts.IsOddPair.snd_of_fixed
/-- info: 'TopComb.NormalFieldCuts.IsOddPair.snd_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOddPair.snd_of_fixed

#check TopComb.NormalFieldCuts.IsOddPair.mvfderiv_inner
/-- info: 'TopComb.NormalFieldCuts.IsOddPair.mvfderiv_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOddPair.mvfderiv_inner

#check TopComb.NormalFieldCuts.IsOddPair.isAdapted
/-- info: 'TopComb.NormalFieldCuts.IsOddPair.isAdapted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOddPair.isAdapted

#check TopComb.NormalFieldCuts.IsOddPair.mvfderiv_eq_zero
/-- info: 'TopComb.NormalFieldCuts.IsOddPair.mvfderiv_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOddPair.mvfderiv_eq_zero

#check TopComb.NormalFieldCuts.IsOddPair.perturb
/-- info: 'TopComb.NormalFieldCuts.IsOddPair.perturb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOddPair.perturb

#check TopComb.NormalFieldCuts.exists_isOddPair
/-- info: 'TopComb.NormalFieldCuts.exists_isOddPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_isOddPair

#check TopComb.NormalFieldCuts.exists_regular_perturbation
/-- info: 'TopComb.NormalFieldCuts.exists_regular_perturbation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_regular_perturbation

#check TopComb.NormalFieldCuts.exists_isAdapted_of_closed
/-- info: 'TopComb.NormalFieldCuts.exists_isAdapted_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_isAdapted_of_closed

#check TopComb.NormalFieldCuts.exists_isAdapted
/-- info: 'TopComb.NormalFieldCuts.exists_isAdapted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_isAdapted

#check TopComb.NormalFieldCuts.IsSmoothCollar
/-- info: 'TopComb.NormalFieldCuts.IsSmoothCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsSmoothCollar

#check TopComb.NormalFieldCuts.exists_isSmoothCollar
/-- info: 'TopComb.NormalFieldCuts.exists_isSmoothCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_isSmoothCollar

#check TopComb.NormalFieldCuts.IsSmoothCollar.contMDiffAt_proj
/-- info: 'TopComb.NormalFieldCuts.IsSmoothCollar.contMDiffAt_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsSmoothCollar.contMDiffAt_proj

#check TopComb.NormalFieldCuts.IsSmoothCollar.dist_apply
/-- info: 'TopComb.NormalFieldCuts.IsSmoothCollar.dist_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsSmoothCollar.dist_apply

#check TopComb.NormalFieldCuts.IsSmoothCollar.proj_apply
/-- info: 'TopComb.NormalFieldCuts.IsSmoothCollar.proj_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsSmoothCollar.proj_apply

#check TopComb.NormalFieldCuts.IsSmoothCollar.apply_proj
/-- info: 'TopComb.NormalFieldCuts.IsSmoothCollar.apply_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsSmoothCollar.apply_proj

#check TopComb.NormalFieldCuts.IsSmoothCollar.contMDiff_slice
/-- info: 'TopComb.NormalFieldCuts.IsSmoothCollar.contMDiff_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsSmoothCollar.contMDiff_slice

#check TopComb.NormalFieldCuts.IsSmoothCollar.mvfderiv_comp_proj_ne_zero
/-- info: 'TopComb.NormalFieldCuts.IsSmoothCollar.mvfderiv_comp_proj_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsSmoothCollar.mvfderiv_comp_proj_ne_zero

#check TopComb.NormalFieldCuts.IsSmoothCollar.exists_pos
/-- info: 'TopComb.NormalFieldCuts.IsSmoothCollar.exists_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsSmoothCollar.exists_pos

#check TopComb.NormalFieldCuts.exists_isAdapted_extension
/-- info: 'TopComb.NormalFieldCuts.exists_isAdapted_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_isAdapted_extension

#check TopComb.NormalFieldCuts.IsOrthogonalRetraction
/-- info: 'TopComb.NormalFieldCuts.IsOrthogonalRetraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOrthogonalRetraction

#check TopComb.NormalFieldCuts.exists_isOrthogonalRetraction
/-- info: 'TopComb.NormalFieldCuts.exists_isOrthogonalRetraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_isOrthogonalRetraction

#check TopComb.NormalFieldCuts.IsOrthogonalRetraction.contMDiffAt
/-- info: 'TopComb.NormalFieldCuts.IsOrthogonalRetraction.contMDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOrthogonalRetraction.contMDiffAt

#check TopComb.NormalFieldCuts.IsOrthogonalRetraction.contDiffAt_comp
/-- info: 'TopComb.NormalFieldCuts.IsOrthogonalRetraction.contDiffAt_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOrthogonalRetraction.contDiffAt_comp

#check TopComb.NormalFieldCuts.IsOrthogonalRetraction.fderiv_comp_apply
/-- info: 'TopComb.NormalFieldCuts.IsOrthogonalRetraction.fderiv_comp_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOrthogonalRetraction.fderiv_comp_apply

#check TopComb.NormalFieldCuts.IsOrthogonalRetraction.fderiv_comp_normal
/-- info: 'TopComb.NormalFieldCuts.IsOrthogonalRetraction.fderiv_comp_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOrthogonalRetraction.fderiv_comp_normal

#check TopComb.NormalFieldCuts.IsOrthogonalRetraction.exists_fderiv_eq
/-- info: 'TopComb.NormalFieldCuts.IsOrthogonalRetraction.exists_fderiv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOrthogonalRetraction.exists_fderiv_eq

#check TopComb.NormalFieldCuts.IsOrthogonalRetraction.inner_fderiv
/-- info: 'TopComb.NormalFieldCuts.IsOrthogonalRetraction.inner_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOrthogonalRetraction.inner_fderiv

#check TopComb.NormalFieldCuts.IsCriticalPair
/-- info: 'TopComb.NormalFieldCuts.IsCriticalPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsCriticalPair

#check TopComb.NormalFieldCuts.IsCriticalPair.snd_eq_zero
/-- info: 'TopComb.NormalFieldCuts.IsCriticalPair.snd_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsCriticalPair.snd_eq_zero

#check TopComb.NormalFieldCuts.IsCriticalPair.mvfderiv_snd
/-- info: 'TopComb.NormalFieldCuts.IsCriticalPair.mvfderiv_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsCriticalPair.mvfderiv_snd

#check TopComb.NormalFieldCuts.exists_tubeModel
/-- info: 'TopComb.NormalFieldCuts.exists_tubeModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_tubeModel

#check TopComb.NormalFieldCuts.IsNormalTube
/-- info: 'TopComb.NormalFieldCuts.IsNormalTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsNormalTube

#check TopComb.NormalFieldCuts.exists_isNormalTube
/-- info: 'TopComb.NormalFieldCuts.exists_isNormalTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_isNormalTube

#check TopComb.NormalFieldCuts.IsNormalTube.isTubeOf
/-- info: 'TopComb.NormalFieldCuts.IsNormalTube.isTubeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsNormalTube.isTubeOf

#check TopComb.NormalFieldCuts.IsOddPair.mem_zeroSet_iff
/-- info: 'TopComb.NormalFieldCuts.IsOddPair.mem_zeroSet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOddPair.mem_zeroSet_iff

#check TopComb.NormalFieldCuts.IsOddPair.isClosed_zeroSet
/-- info: 'TopComb.NormalFieldCuts.IsOddPair.isClosed_zeroSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOddPair.isClosed_zeroSet

#check TopComb.NormalFieldCuts.IsOddPair.nondegenerate
/-- info: 'TopComb.NormalFieldCuts.IsOddPair.nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOddPair.nondegenerate

#check TopComb.NormalFieldCuts.IsInterior
/-- info: 'TopComb.NormalFieldCuts.IsInterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsInterior

#check TopComb.NormalFieldCuts.exists_isInterior
/-- info: 'TopComb.NormalFieldCuts.exists_isInterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_isInterior

#check TopComb.NormalFieldCuts.IsInterior.contMDiff
/-- info: 'TopComb.NormalFieldCuts.IsInterior.contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsInterior.contMDiff

#check TopComb.NormalFieldCuts.IsInterior.mdifferentiableAt
/-- info: 'TopComb.NormalFieldCuts.IsInterior.mdifferentiableAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsInterior.mdifferentiableAt

#check TopComb.NormalFieldCuts.IsInterior.bijective_mfderiv
/-- info: 'TopComb.NormalFieldCuts.IsInterior.bijective_mfderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsInterior.bijective_mfderiv

#check TopComb.NormalFieldCuts.IsInterior.mfderiv_invol
/-- info: 'TopComb.NormalFieldCuts.IsInterior.mfderiv_invol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsInterior.mfderiv_invol

#check TopComb.NormalFieldCuts.IsInterior.mvfderiv_comp
/-- info: 'TopComb.NormalFieldCuts.IsInterior.mvfderiv_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsInterior.mvfderiv_comp

#check TopComb.NormalFieldCuts.IsInterior.mvfderiv_eq_zero_iff
/-- info: 'TopComb.NormalFieldCuts.IsInterior.mvfderiv_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsInterior.mvfderiv_eq_zero_iff

#check TopComb.NormalFieldCuts.IsInterior.invol_eq_iff
/-- info: 'TopComb.NormalFieldCuts.IsInterior.invol_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsInterior.invol_eq_iff

#check TopComb.NormalFieldCuts.IsInterior.isCriticalPair
/-- info: 'TopComb.NormalFieldCuts.IsInterior.isCriticalPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsInterior.isCriticalPair

#check TopComb.NormalFieldCuts.IsInterior.range_eq_dist
/-- info: 'TopComb.NormalFieldCuts.IsInterior.range_eq_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsInterior.range_eq_dist

#check TopComb.NormalFieldCuts.IsInterior.isCollarOf
/-- info: 'TopComb.NormalFieldCuts.IsInterior.isCollarOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsInterior.isCollarOf

#check TopComb.NormalFieldCuts.DoubleSpace
/-- info: 'TopComb.NormalFieldCuts.DoubleSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.DoubleSpace

#check TopComb.NormalFieldCuts.exchange
/-- info: 'TopComb.NormalFieldCuts.exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exchange

#check TopComb.NormalFieldCuts.inner_exchange
/-- info: 'TopComb.NormalFieldCuts.inner_exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.inner_exchange

#check TopComb.NormalFieldCuts.norm_exchange
/-- info: 'TopComb.NormalFieldCuts.norm_exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.norm_exchange

#check TopComb.NormalFieldCuts.IsInterior.exists_embedding
/-- info: 'TopComb.NormalFieldCuts.IsInterior.exists_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsInterior.exists_embedding

#check TopComb.NormalFieldCuts.AdaptedTube
/-- info: 'TopComb.NormalFieldCuts.AdaptedTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.AdaptedTube

#check TopComb.NormalFieldCuts.nonempty_adaptedTube
/-- info: 'TopComb.NormalFieldCuts.nonempty_adaptedTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.nonempty_adaptedTube

#check TopComb.NormalFieldCuts.AdaptedTube.exists_detects
/-- info: 'TopComb.NormalFieldCuts.AdaptedTube.exists_detects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.AdaptedTube.exists_detects

#check TopComb.NormalFieldCuts.gram
/-- info: 'TopComb.NormalFieldCuts.gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.gram

#check TopComb.NormalFieldCuts.inner_gram
/-- info: 'TopComb.NormalFieldCuts.inner_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.inner_gram

#check TopComb.NormalFieldCuts.solve
/-- info: 'TopComb.NormalFieldCuts.solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.solve

#check TopComb.NormalFieldCuts.solve_add
/-- info: 'TopComb.NormalFieldCuts.solve_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.solve_add

#check TopComb.NormalFieldCuts.solve_smul
/-- info: 'TopComb.NormalFieldCuts.solve_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.solve_smul

#check TopComb.NormalFieldCuts.eq_of_inner_eq
/-- info: 'TopComb.NormalFieldCuts.eq_of_inner_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.eq_of_inner_eq

#check TopComb.NormalFieldCuts.exists_equiv_gram
/-- info: 'TopComb.NormalFieldCuts.exists_equiv_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_equiv_gram

#check TopComb.NormalFieldCuts.inner_solve
/-- info: 'TopComb.NormalFieldCuts.inner_solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.inner_solve

#check TopComb.NormalFieldCuts.solve_eq
/-- info: 'TopComb.NormalFieldCuts.solve_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.solve_eq

#check TopComb.NormalFieldCuts.apply_solve_eq_neg
/-- info: 'TopComb.NormalFieldCuts.apply_solve_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.apply_solve_eq_neg

#check TopComb.NormalFieldCuts.contDiffAt_solve
/-- info: 'TopComb.NormalFieldCuts.contDiffAt_solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.contDiffAt_solve

#check TopComb.NormalFieldCuts.exists_coordinates
/-- info: 'TopComb.NormalFieldCuts.exists_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_coordinates

#check TopComb.NormalFieldCuts.tangentPart
/-- info: 'TopComb.NormalFieldCuts.tangentPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.tangentPart

#check TopComb.NormalFieldCuts.inner_tangentPart
/-- info: 'TopComb.NormalFieldCuts.inner_tangentPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.inner_tangentPart

#check TopComb.NormalFieldCuts.tangentPart_eq
/-- info: 'TopComb.NormalFieldCuts.tangentPart_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.tangentPart_eq

#check TopComb.NormalFieldCuts.contMDiff_tangentPart
/-- info: 'TopComb.NormalFieldCuts.contMDiff_tangentPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.contMDiff_tangentPart

#check TopComb.NormalFieldCuts.mvfderiv_invol
/-- info: 'TopComb.NormalFieldCuts.mvfderiv_invol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.mvfderiv_invol

#check TopComb.NormalFieldCuts.isNormalField_tangentPart
/-- info: 'TopComb.NormalFieldCuts.isNormalField_tangentPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.isNormalField_tangentPart

#check TopComb.NormalFieldCuts.exists_null_set_field_nhds
/-- info: 'TopComb.NormalFieldCuts.exists_null_set_field_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_null_set_field_nhds

#check TopComb.NormalFieldCuts.exists_null_set_field
/-- info: 'TopComb.NormalFieldCuts.exists_null_set_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_null_set_field

#check TopComb.NormalFieldCuts.exists_equivariant_immersion
/-- info: 'TopComb.NormalFieldCuts.exists_equivariant_immersion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_equivariant_immersion

#check TopComb.NormalFieldCuts.IsInterior.mfderiv_tangentPart
/-- info: 'TopComb.NormalFieldCuts.IsInterior.mfderiv_tangentPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsInterior.mfderiv_tangentPart

#check TopComb.NormalFieldCuts.IsInterior.isTransverseField
/-- info: 'TopComb.NormalFieldCuts.IsInterior.isTransverseField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsInterior.isTransverseField

#check TopComb.NormalFieldCuts.IsInterior.exists_isNormalField
/-- info: 'TopComb.NormalFieldCuts.IsInterior.exists_isNormalField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsInterior.exists_isNormalField

#check TopComb.NormalFieldCuts.IsInterior.mfderiv_fieldDeriv
/-- info: 'TopComb.NormalFieldCuts.IsInterior.mfderiv_fieldDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsInterior.mfderiv_fieldDeriv

#check TopComb.NormalFieldCuts.IsSmoothCollar.injective_mfderiv
/-- info: 'TopComb.NormalFieldCuts.IsSmoothCollar.injective_mfderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsSmoothCollar.injective_mfderiv

#check TopComb.NormalFieldCuts.exists_transverse_extension
/-- info: 'TopComb.NormalFieldCuts.exists_transverse_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_transverse_extension

#check TopComb.NormalFieldCuts.zeroSet_subset_interior
/-- info: 'TopComb.NormalFieldCuts.zeroSet_subset_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.zeroSet_subset_interior

#check TopComb.NormalFieldCuts.exists_orientation_of_compact
/-- info: 'TopComb.NormalFieldCuts.exists_orientation_of_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_orientation_of_compact

#check TopComb.NormalFieldCuts.pairPush_pairPush
/-- info: 'TopComb.NormalFieldCuts.pairPush_pairPush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.pairPush_pairPush

#check TopComb.NormalFieldCuts.pairPush_congr
/-- info: 'TopComb.NormalFieldCuts.pairPush_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.pairPush_congr

#check TopComb.NormalFieldCuts.pairPush_eq_of_homotopy
/-- info: 'TopComb.NormalFieldCuts.pairPush_eq_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.pairPush_eq_of_homotopy

#check TopComb.NormalFieldCuts.mapsTo_compl_singleton
/-- info: 'TopComb.NormalFieldCuts.mapsTo_compl_singleton' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.mapsTo_compl_singleton

#check TopComb.NormalFieldCuts.mapsTo_id_compl_singleton
/-- info: 'TopComb.NormalFieldCuts.mapsTo_id_compl_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.mapsTo_id_compl_singleton

#check TopComb.NormalFieldCuts.localHomologyRestriction_pairPush
/-- info: 'TopComb.NormalFieldCuts.localHomologyRestriction_pairPush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.localHomologyRestriction_pairPush

#check TopComb.NormalFieldCuts.bijective_pairPush
/-- info: 'TopComb.NormalFieldCuts.bijective_pairPush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.bijective_pairPush

#check TopComb.NormalFieldCuts.pairPush_localOrientation
/-- info: 'TopComb.NormalFieldCuts.pairPush_localOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.pairPush_localOrientation

#check TopComb.NormalFieldCuts.mapsTo_id_compl
/-- info: 'TopComb.NormalFieldCuts.mapsTo_id_compl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.mapsTo_id_compl

#check TopComb.NormalFieldCuts.IsRestrictedOrientation
/-- info: 'TopComb.NormalFieldCuts.IsRestrictedOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsRestrictedOrientation

#check TopComb.NormalFieldCuts.IsRestrictedOrientation.comap_eq
/-- info: 'TopComb.NormalFieldCuts.IsRestrictedOrientation.comap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsRestrictedOrientation.comap_eq

#check TopComb.NormalFieldCuts.notMem_of_collar
/-- info: 'TopComb.NormalFieldCuts.notMem_of_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.notMem_of_collar

#check TopComb.NormalFieldCuts.pairPush_squeeze
/-- info: 'TopComb.NormalFieldCuts.pairPush_squeeze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.pairPush_squeeze

#check TopComb.NormalFieldCuts.mapsTo_squeeze_compl
/-- info: 'TopComb.NormalFieldCuts.mapsTo_squeeze_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.mapsTo_squeeze_compl

#check TopComb.NormalFieldCuts.IsRestrictedOrientation.pairPush_squeeze_eq
/-- info: 'TopComb.NormalFieldCuts.IsRestrictedOrientation.pairPush_squeeze_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsRestrictedOrientation.pairPush_squeeze_eq

#check TopComb.NormalFieldCuts.exists_isRestrictedOrientation
/-- info: 'TopComb.NormalFieldCuts.exists_isRestrictedOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_isRestrictedOrientation

#check TopComb.NormalFieldCuts.IsRestrictedOrientation.endFunctional_eq
/-- info: 'TopComb.NormalFieldCuts.IsRestrictedOrientation.endFunctional_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsRestrictedOrientation.endFunctional_eq

#check TopComb.NormalFieldCuts.twistForm
/-- info: 'TopComb.NormalFieldCuts.twistForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.twistForm

#check TopComb.NormalFieldCuts.twistForm_apply
/-- info: 'TopComb.NormalFieldCuts.twistForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.twistForm_apply

#check TopComb.NormalFieldCuts.quadIndex_twistForm
/-- info: 'TopComb.NormalFieldCuts.quadIndex_twistForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.quadIndex_twistForm

#check TopComb.NormalFieldCuts.squeeze_comp
/-- info: 'TopComb.NormalFieldCuts.squeeze_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.squeeze_comp

#check TopComb.NormalFieldCuts.IsRestrictedOrientation.quadIndex_totalForm
/-- info: 'TopComb.NormalFieldCuts.IsRestrictedOrientation.quadIndex_totalForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsRestrictedOrientation.quadIndex_totalForm

#check TopComb.NormalFieldCuts.finiteDimensional_pairH_interior
/-- info: 'TopComb.NormalFieldCuts.finiteDimensional_pairH_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.finiteDimensional_pairH_interior

#check TopComb.NormalFieldCuts.finiteDimensional_absH_of_compression
/-- info: 'TopComb.NormalFieldCuts.finiteDimensional_absH_of_compression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.finiteDimensional_absH_of_compression

#check TopComb.NormalFieldCuts.finiteDimensional_pairH
/-- info: 'TopComb.NormalFieldCuts.finiteDimensional_pairH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.finiteDimensional_pairH

#check TopComb.NormalFieldCuts.finiteDimensional_absH_manifold
/-- info: 'TopComb.NormalFieldCuts.finiteDimensional_absH_manifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.finiteDimensional_absH_manifold

#check TopComb.NormalFieldCuts.finiteDimensional_pairH_boundary
/-- info: 'TopComb.NormalFieldCuts.finiteDimensional_pairH_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.finiteDimensional_pairH_boundary

#check TopComb.NormalFieldCuts.involutionIndex
/-- info: 'TopComb.NormalFieldCuts.involutionIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.involutionIndex

#check TopComb.NormalFieldCuts.IsInterior.notMem_boundary
/-- info: 'TopComb.NormalFieldCuts.IsInterior.notMem_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsInterior.notMem_boundary

#check TopComb.NormalFieldCuts.IsSmoothCollar.boundary_eq
/-- info: 'TopComb.NormalFieldCuts.IsSmoothCollar.boundary_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsSmoothCollar.boundary_eq

#check TopComb.NormalFieldCuts.IsInterior.exists_orientation
/-- info: 'TopComb.NormalFieldCuts.IsInterior.exists_orientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsInterior.exists_orientation

#check TopComb.NormalFieldCuts.AdaptedTube.quadIndex_partForm
/-- info: 'TopComb.NormalFieldCuts.AdaptedTube.quadIndex_partForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.AdaptedTube.quadIndex_partForm

#check TopComb.NormalFieldCuts.normalSpace
/-- info: 'TopComb.NormalFieldCuts.normalSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.normalSpace

#check TopComb.NormalFieldCuts.stratum
/-- info: 'TopComb.NormalFieldCuts.stratum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.stratum

#check TopComb.NormalFieldCuts.finrank_fixedVectors_le
/-- info: 'TopComb.NormalFieldCuts.finrank_fixedVectors_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.finrank_fixedVectors_le

#check TopComb.NormalFieldCuts.mfderiv_mfderiv_invol
/-- info: 'TopComb.NormalFieldCuts.mfderiv_mfderiv_invol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.mfderiv_mfderiv_invol

#check TopComb.NormalFieldCuts.eventually_finrank_normalSpace
/-- info: 'TopComb.NormalFieldCuts.eventually_finrank_normalSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.eventually_finrank_normalSpace

#check TopComb.NormalFieldCuts.isClopen_stratum
/-- info: 'TopComb.NormalFieldCuts.isClopen_stratum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.isClopen_stratum

#check TopComb.NormalFieldCuts.contDiff_prodMap
/-- info: 'TopComb.NormalFieldCuts.contDiff_prodMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.contDiff_prodMap

#check TopComb.NormalFieldCuts.mvfderiv_mfderiv_invol
/-- info: 'TopComb.NormalFieldCuts.mvfderiv_mfderiv_invol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.mvfderiv_mfderiv_invol

#check TopComb.NormalFieldCuts.normalBundle
/-- info: 'TopComb.NormalFieldCuts.normalBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.normalBundle

#check TopComb.NormalFieldCuts.normalBundle_apply
/-- info: 'TopComb.NormalFieldCuts.normalBundle_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.normalBundle_apply

#check TopComb.NormalFieldCuts.contDiffAt_normalBundle
/-- info: 'TopComb.NormalFieldCuts.contDiffAt_normalBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.contDiffAt_normalBundle

#check TopComb.NormalFieldCuts.norm_le_one_of_symm
/-- info: 'TopComb.NormalFieldCuts.norm_le_one_of_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.norm_le_one_of_symm

#check TopComb.NormalFieldCuts.range_eq_fixedVectors
/-- info: 'TopComb.NormalFieldCuts.range_eq_fixedVectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.range_eq_fixedVectors

#check TopComb.NormalFieldCuts.IsOrthogonalRetraction.fderiv_retr_mvfderiv
/-- info: 'TopComb.NormalFieldCuts.IsOrthogonalRetraction.fderiv_retr_mvfderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOrthogonalRetraction.fderiv_retr_mvfderiv

#check TopComb.NormalFieldCuts.IsOrthogonalRetraction.fderiv_retr_eq_iff
/-- info: 'TopComb.NormalFieldCuts.IsOrthogonalRetraction.fderiv_retr_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOrthogonalRetraction.fderiv_retr_eq_iff

#check TopComb.NormalFieldCuts.IsOrthogonalRetraction.fderiv_retr_idem
/-- info: 'TopComb.NormalFieldCuts.IsOrthogonalRetraction.fderiv_retr_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOrthogonalRetraction.fderiv_retr_idem

#check TopComb.NormalFieldCuts.IsOrthogonalRetraction.contDiffAt_retr
/-- info: 'TopComb.NormalFieldCuts.IsOrthogonalRetraction.contDiffAt_retr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOrthogonalRetraction.contDiffAt_retr

#check TopComb.NormalFieldCuts.IsOrthogonalRetraction.fderiv_retr_invol
/-- info: 'TopComb.NormalFieldCuts.IsOrthogonalRetraction.fderiv_retr_invol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOrthogonalRetraction.fderiv_retr_invol

#check TopComb.NormalFieldCuts.IsOrthogonalRetraction.normalProj_eq_iff
/-- info: 'TopComb.NormalFieldCuts.IsOrthogonalRetraction.normalProj_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOrthogonalRetraction.normalProj_eq_iff

#check TopComb.NormalFieldCuts.IsOrthogonalRetraction.normalProj_idem
/-- info: 'TopComb.NormalFieldCuts.IsOrthogonalRetraction.normalProj_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOrthogonalRetraction.normalProj_idem

#check TopComb.NormalFieldCuts.IsOrthogonalRetraction.normalProj_eq_iff_exists
/-- info: 'TopComb.NormalFieldCuts.IsOrthogonalRetraction.normalProj_eq_iff_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOrthogonalRetraction.normalProj_eq_iff_exists

#check TopComb.NormalFieldCuts.IsOrthogonalRetraction.finrank_fixedVectors_normalProj
/-- info: 'TopComb.NormalFieldCuts.IsOrthogonalRetraction.finrank_fixedVectors_normalProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOrthogonalRetraction.finrank_fixedVectors_normalProj

#check TopComb.NormalFieldCuts.IsOrthogonalRetraction.finrank_fixedVectors_retr
/-- info: 'TopComb.NormalFieldCuts.IsOrthogonalRetraction.finrank_fixedVectors_retr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOrthogonalRetraction.finrank_fixedVectors_retr

#check TopComb.NormalFieldCuts.IsOrthogonalRetraction.normalBundle_idem
/-- info: 'TopComb.NormalFieldCuts.IsOrthogonalRetraction.normalBundle_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOrthogonalRetraction.normalBundle_idem

#check TopComb.NormalFieldCuts.IsOrthogonalRetraction.norm_normalBundle_le
/-- info: 'TopComb.NormalFieldCuts.IsOrthogonalRetraction.norm_normalBundle_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOrthogonalRetraction.norm_normalBundle_le

#check TopComb.NormalFieldCuts.IsOrthogonalRetraction.finrank_range_normalBundle
/-- info: 'TopComb.NormalFieldCuts.IsOrthogonalRetraction.finrank_range_normalBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOrthogonalRetraction.finrank_range_normalBundle

#check TopComb.NormalFieldCuts.stratumProj
/-- info: 'TopComb.NormalFieldCuts.stratumProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.stratumProj

#check TopComb.NormalFieldCuts.eventually_norm_fderiv_sub_le
/-- info: 'TopComb.NormalFieldCuts.eventually_norm_fderiv_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.eventually_norm_fderiv_sub_le

#check TopComb.NormalFieldCuts.eventually_norm_sub_fderiv_le
/-- info: 'TopComb.NormalFieldCuts.eventually_norm_sub_fderiv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.eventually_norm_sub_fderiv_le

#check TopComb.NormalFieldCuts.average
/-- info: 'TopComb.NormalFieldCuts.average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.average

#check TopComb.NormalFieldCuts.average_apply
/-- info: 'TopComb.NormalFieldCuts.average_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.average_apply

#check TopComb.NormalFieldCuts.average_of_eq
/-- info: 'TopComb.NormalFieldCuts.average_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.average_of_eq

#check TopComb.NormalFieldCuts.average_of_eq_neg
/-- info: 'TopComb.NormalFieldCuts.average_of_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.average_of_eq_neg

#check TopComb.NormalFieldCuts.invol_average
/-- info: 'TopComb.NormalFieldCuts.invol_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.invol_average

#check TopComb.NormalFieldCuts.normalSection
/-- info: 'TopComb.NormalFieldCuts.normalSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.normalSection

#check TopComb.NormalFieldCuts.IsOrthogonalRetraction.invol_retr_average
/-- info: 'TopComb.NormalFieldCuts.IsOrthogonalRetraction.invol_retr_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsOrthogonalRetraction.invol_retr_average

#check TopComb.NormalFieldCuts.exists_isTransverseZeroSet
/-- info: 'TopComb.NormalFieldCuts.exists_isTransverseZeroSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_isTransverseZeroSet

#check TopComb.NormalFieldCuts.IsTransverseField.two_mul_finrank_le
/-- info: 'TopComb.NormalFieldCuts.IsTransverseField.two_mul_finrank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsTransverseField.two_mul_finrank_le

#check TopComb.NormalFieldCuts.even_finrank_normalSpace
/-- info: 'TopComb.NormalFieldCuts.even_finrank_normalSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.even_finrank_normalSpace

#check TopComb.NormalFieldCuts.restrictProj
/-- info: 'TopComb.NormalFieldCuts.restrictProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.restrictProj

#check TopComb.NormalFieldCuts.partPoint
/-- info: 'TopComb.NormalFieldCuts.partPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.partPoint

#check TopComb.NormalFieldCuts.fstSq_add_sndSq_partPoint
/-- info: 'TopComb.NormalFieldCuts.fstSq_add_sndSq_partPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.fstSq_add_sndSq_partPoint

#check TopComb.NormalFieldCuts.isOpenEmbedding_partPoint
/-- info: 'TopComb.NormalFieldCuts.isOpenEmbedding_partPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.isOpenEmbedding_partPoint

#check TopComb.NormalFieldCuts.partPoint_lt
/-- info: 'TopComb.NormalFieldCuts.partPoint_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.partPoint_lt

#check TopComb.NormalFieldCuts.partEmbedding
/-- info: 'TopComb.NormalFieldCuts.partEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.partEmbedding

#check TopComb.NormalFieldCuts.isOpenEmbedding_partEmbedding
/-- info: 'TopComb.NormalFieldCuts.isOpenEmbedding_partEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.isOpenEmbedding_partEmbedding

#check TopComb.NormalFieldCuts.mem_range_partEmbedding
/-- info: 'TopComb.NormalFieldCuts.mem_range_partEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.mem_range_partEmbedding

#check TopComb.NormalFieldCuts.iUnion_range_partEmbedding
/-- info: 'TopComb.NormalFieldCuts.iUnion_range_partEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.iUnion_range_partEmbedding

#check TopComb.NormalFieldCuts.disjoint_range_partEmbedding
/-- info: 'TopComb.NormalFieldCuts.disjoint_range_partEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.disjoint_range_partEmbedding

#check TopComb.NormalFieldCuts.partEmbedding_tubeSwap
/-- info: 'TopComb.NormalFieldCuts.partEmbedding_tubeSwap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.partEmbedding_tubeSwap

#check TopComb.NormalFieldCuts.isLowerSet_preimage_low
/-- info: 'TopComb.NormalFieldCuts.isLowerSet_preimage_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.isLowerSet_preimage_low

#check TopComb.NormalFieldCuts.lowerSet_eq_empty
/-- info: 'TopComb.NormalFieldCuts.lowerSet_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.lowerSet_eq_empty

#check TopComb.NormalFieldCuts.finiteDimensional_absH_subset
/-- info: 'TopComb.NormalFieldCuts.finiteDimensional_absH_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.finiteDimensional_absH_subset

#check TopComb.NormalFieldCuts.finiteDimensional_pairH_tube
/-- info: 'TopComb.NormalFieldCuts.finiteDimensional_pairH_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.finiteDimensional_pairH_tube

#check TopComb.NormalFieldCuts.isTubeOf_empty
/-- info: 'TopComb.NormalFieldCuts.isTubeOf_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.isTubeOf_empty

#check TopComb.NormalFieldCuts.isCollarOf_empty
/-- info: 'TopComb.NormalFieldCuts.isCollarOf_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.isCollarOf_empty

#check TopComb.NormalFieldCuts.exists_homotopic_sublevel
/-- info: 'TopComb.NormalFieldCuts.exists_homotopic_sublevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_homotopic_sublevel

#check TopComb.NormalFieldCuts.exists_finiteDimensional_sublevel
/-- info: 'TopComb.NormalFieldCuts.exists_finiteDimensional_sublevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_finiteDimensional_sublevel

#check TopComb.NormalFieldCuts.inv_mem_collar
/-- info: 'TopComb.NormalFieldCuts.inv_mem_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.inv_mem_collar

#check TopComb.NormalFieldCuts.endOfCollar
/-- info: 'TopComb.NormalFieldCuts.endOfCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.endOfCollar

#check TopComb.NormalFieldCuts.inv_dist_endOfCollar
/-- info: 'TopComb.NormalFieldCuts.inv_dist_endOfCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.inv_dist_endOfCollar

#check TopComb.NormalFieldCuts.proj_endOfCollar
/-- info: 'TopComb.NormalFieldCuts.proj_endOfCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.proj_endOfCollar

#check TopComb.NormalFieldCuts.lt_size_of_lt_inv
/-- info: 'TopComb.NormalFieldCuts.lt_size_of_lt_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.lt_size_of_lt_inv

#check TopComb.NormalFieldCuts.isOpenEmbedding_endOfCollar
/-- info: 'TopComb.NormalFieldCuts.isOpenEmbedding_endOfCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.isOpenEmbedding_endOfCollar

#check TopComb.NormalFieldCuts.finiteDimensional_pairH_iUnion
/-- info: 'TopComb.NormalFieldCuts.finiteDimensional_pairH_iUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.finiteDimensional_pairH_iUnion

#check TopComb.NormalFieldCuts.exists_quadIndex_eq_sum
/-- info: 'TopComb.NormalFieldCuts.exists_quadIndex_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_quadIndex_eq_sum

#check TopComb.NormalFieldCuts.IsLocalSquare
/-- info: 'TopComb.NormalFieldCuts.IsLocalSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsLocalSquare

#check TopComb.NormalFieldCuts.isLocalSquare_of_sections
/-- info: 'TopComb.NormalFieldCuts.isLocalSquare_of_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.isLocalSquare_of_sections

#check TopComb.NormalFieldCuts.exists_section_of_isFreeDoubleCover
/-- info: 'TopComb.NormalFieldCuts.exists_section_of_isFreeDoubleCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_section_of_isFreeDoubleCover

#check TopComb.NormalFieldCuts.exists_isNonzeroOnFibres_of_discrete
/-- info: 'TopComb.NormalFieldCuts.exists_isNonzeroOnFibres_of_discrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_isNonzeroOnFibres_of_discrete

#check TopComb.NormalFieldCuts.absOne
/-- info: 'TopComb.NormalFieldCuts.absOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.absOne

#check TopComb.NormalFieldCuts.absPull_absOne
/-- info: 'TopComb.NormalFieldCuts.absPull_absOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.absPull_absOne

#check TopComb.NormalFieldCuts.absOne_ne_zero
/-- info: 'TopComb.NormalFieldCuts.absOne_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.absOne_ne_zero

#check TopComb.NormalFieldCuts.bijective_cupPull_of_toAbs_eq_one
/-- info: 'TopComb.NormalFieldCuts.bijective_cupPull_of_toAbs_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.bijective_cupPull_of_toAbs_eq_one

#check TopComb.NormalFieldCuts.exists_unit_of_rank_zero
/-- info: 'TopComb.NormalFieldCuts.exists_unit_of_rank_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_unit_of_rank_zero

#check TopComb.NormalFieldCuts.quadIndex_form_tube_of_bijective
/-- info: 'TopComb.NormalFieldCuts.quadIndex_form_tube_of_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.quadIndex_form_tube_of_bijective

#check TopComb.NormalFieldCuts.discreteTopology_of_isSubsetParam
/-- info: 'TopComb.NormalFieldCuts.discreteTopology_of_isSubsetParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.discreteTopology_of_isSubsetParam

#check TopComb.NormalFieldCuts.exists_quadIndex_form_tube_eq_cupIndex
/-- info: 'TopComb.NormalFieldCuts.exists_quadIndex_form_tube_eq_cupIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_quadIndex_form_tube_eq_cupIndex

#check TopComb.OddFunctionTubes.TubeModel.restrict
/-- info: 'TopComb.OddFunctionTubes.TubeModel.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.restrict

#check TopComb.NormalFieldCuts.IsInterior.finrank_normalSpace
/-- info: 'TopComb.NormalFieldCuts.IsInterior.finrank_normalSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsInterior.finrank_normalSpace

#check TopComb.NormalFieldCuts.AdaptedTube.rankPart
/-- info: 'TopComb.NormalFieldCuts.AdaptedTube.rankPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.AdaptedTube.rankPart

#check TopComb.NormalFieldCuts.AdaptedTube.rankPart_subset
/-- info: 'TopComb.NormalFieldCuts.AdaptedTube.rankPart_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.AdaptedTube.rankPart_subset

#check TopComb.NormalFieldCuts.AdaptedTube.disjoint_rankPart
/-- info: 'TopComb.NormalFieldCuts.AdaptedTube.disjoint_rankPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.AdaptedTube.disjoint_rankPart

#check TopComb.NormalFieldCuts.IsInterior.invol_eq_of_mem
/-- info: 'TopComb.NormalFieldCuts.IsInterior.invol_eq_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsInterior.invol_eq_of_mem

#check TopComb.NormalFieldCuts.AdaptedTube.exists_isOpen_rankPart
/-- info: 'TopComb.NormalFieldCuts.AdaptedTube.exists_isOpen_rankPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.AdaptedTube.exists_isOpen_rankPart

#check TopComb.NormalFieldCuts.AdaptedTube.isCompact_rankPart
/-- info: 'TopComb.NormalFieldCuts.AdaptedTube.isCompact_rankPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.AdaptedTube.isCompact_rankPart

#check TopComb.NormalFieldCuts.AdaptedTube.injective_mvfderiv
/-- info: 'TopComb.NormalFieldCuts.AdaptedTube.injective_mvfderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.AdaptedTube.injective_mvfderiv

#check TopComb.NormalFieldCuts.AdaptedTube.exchange_exchange
/-- info: 'TopComb.NormalFieldCuts.AdaptedTube.exchange_exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.AdaptedTube.exchange_exchange

#check TopComb.NormalFieldCuts.AdaptedTube.normalProj_rankPart
/-- info: 'TopComb.NormalFieldCuts.AdaptedTube.normalProj_rankPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.AdaptedTube.normalProj_rankPart

#check TopComb.NormalFieldCuts.AdaptedTube.exists_isSubsetParam_rankPart
/-- info: 'TopComb.NormalFieldCuts.AdaptedTube.exists_isSubsetParam_rankPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.AdaptedTube.exists_isSubsetParam_rankPart

#check TopComb.NormalFieldCuts.AdaptedTube.iUnion_rankPart
/-- info: 'TopComb.NormalFieldCuts.AdaptedTube.iUnion_rankPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.AdaptedTube.iUnion_rankPart

#check TopComb.NormalFieldCuts.exists_quadIndex_eq_sum_cupIndex
/-- info: 'TopComb.NormalFieldCuts.exists_quadIndex_eq_sum_cupIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_quadIndex_eq_sum_cupIndex

#check TopComb.NormalFieldCuts.AdaptedTube.rankTube
/-- info: 'TopComb.NormalFieldCuts.AdaptedTube.rankTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.AdaptedTube.rankTube

#check TopComb.NormalFieldCuts.AdaptedTube.exists_involutionIndex_eq_sum
/-- info: 'TopComb.NormalFieldCuts.AdaptedTube.exists_involutionIndex_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.AdaptedTube.exists_involutionIndex_eq_sum

#check TopComb.NormalFieldCuts.IsTransverseAt
/-- info: 'TopComb.NormalFieldCuts.IsTransverseAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsTransverseAt

#check TopComb.NormalFieldCuts.IsTransverseAt.congr
/-- info: 'TopComb.NormalFieldCuts.IsTransverseAt.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsTransverseAt.congr

#check TopComb.NormalFieldCuts.IsInterior.isTransverseAt
/-- info: 'TopComb.NormalFieldCuts.IsInterior.isTransverseAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsInterior.isTransverseAt

#check TopComb.NormalFieldCuts.IsInterior.exists_transverse_perturbation
/-- info: 'TopComb.NormalFieldCuts.IsInterior.exists_transverse_perturbation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsInterior.exists_transverse_perturbation

#check TopComb.NormalFieldCuts.IsSmoothCollar.exists_antiinvariant_extension
/-- info: 'TopComb.NormalFieldCuts.IsSmoothCollar.exists_antiinvariant_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsSmoothCollar.exists_antiinvariant_extension

#check TopComb.NormalFieldCuts.IsSmoothCollar.exists_lt_dist
/-- info: 'TopComb.NormalFieldCuts.IsSmoothCollar.exists_lt_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.IsSmoothCollar.exists_lt_dist

#check TopComb.NormalFieldCuts.exists_joined_extensions
/-- info: 'TopComb.NormalFieldCuts.exists_joined_extensions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.exists_joined_extensions

#check TopComb.NormalFieldCuts.AdaptedTube.exists_involutionIndex_eq_sum_add
/-- info: 'TopComb.NormalFieldCuts.AdaptedTube.exists_involutionIndex_eq_sum_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalFieldCuts.AdaptedTube.exists_involutionIndex_eq_sum_add
