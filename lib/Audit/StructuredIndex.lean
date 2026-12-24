module

import TopComb.KTheory.StructuredIndex.AntilinearIdempotents
import TopComb.KTheory.StructuredIndex.QuantizationSymmetry
import TopComb.KTheory.StructuredIndex.IdempotentBundles
import TopComb.KTheory.StructuredIndex.LineFields
import TopComb.KTheory.StructuredIndex.PoleSpheres
import TopComb.KTheory.StructuredIndex.HopfSpace
import TopComb.KTheory.StructuredIndex.HopfMap
import TopComb.KTheory.StructuredIndex.HopfCharacters
import TopComb.KTheory.StructuredIndex.HopfIndex
import TopComb.KTheory.StructuredIndex.HopfBundle
import TopComb.KTheory.StructuredIndex.HopfCharacterFormula
import TopComb.KTheory.StructuredIndex.IndexPresentation
import TopComb.KTheory.StructuredIndex.SymmetricFamilies
import TopComb.KTheory.StructuredIndex.PeriodicityStep
import TopComb.KTheory.StructuredIndex.LinearGroupExtension
import TopComb.KTheory.StructuredIndex.RealCoordinates
import TopComb.KTheory.StructuredIndex.ClutchingFunctions
import TopComb.KTheory.StructuredIndex.PoleDivisibility
import TopComb.KTheory.StructuredIndex.InvolutionFamilies
import TopComb.CechBorel.InvolutionSquaresPlane
import TopComb.TransformationGroups.InvolutionRepresentations
import TopComb.TransformationGroups.InvolutionTangentSpaces
import TopComb.TransformationGroups.InvolutionRepresentationKernel
import TopComb.TransformationGroups.InvolutionFixedDegrees
import TopComb.TransformationGroups.InvolutionSphereProducts

/-! # Axiom audit of the library: the index theorem with structure and smooth involutions

The divisibility by `2 ^ Φ(n)` of the traces of symmetric families of idempotents on spheres, the
kernel of `RO(ℤ₂) → KO_{ℤ₂}(Sⁿ)`, the representations at two fixed points of a smooth involution
(G. E. Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.11.6) and the smooth
involutions on products of two spheres (Theorems VII.8.3 and VII.8.4).
Each `#print axioms` is guarded to list only Lean's three standard axioms.
Run with `lake env lean -DwarningAsError=true Audit/StructuredIndex.lean`. -/

#check TopComb.pencilInv_antilinear
/-- info: 'TopComb.pencilInv_antilinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pencilInv_antilinear

#check TopComb.rieszProj_antilinear
/-- info: 'TopComb.rieszProj_antilinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rieszProj_antilinear

#check TopComb.nearIdem_antilinear
/-- info: 'TopComb.nearIdem_antilinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nearIdem_antilinear

#check TopComb.antilinearConj_apply
/-- info: 'TopComb.antilinearConj_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.antilinearConj_apply

#check TopComb.continuous_antilinearConj
/-- info: 'TopComb.continuous_antilinearConj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_antilinearConj

#check TopComb.compressedIdem_antilinear
/-- info: 'TopComb.compressedIdem_antilinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compressedIdem_antilinear

#check TopComb.Quantization.ConjSymmetry.measurePreserving
/-- info: 'TopComb.Quantization.ConjSymmetry.measurePreserving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.ConjSymmetry.measurePreserving

#check TopComb.Quantization.ConjSymmetry.kernel_conj
/-- info: 'TopComb.Quantization.ConjSymmetry.kernel_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.ConjSymmetry.kernel_conj

#check TopComb.Quantization.ConjSymmetry.mon_square
/-- info: 'TopComb.Quantization.ConjSymmetry.mon_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.ConjSymmetry.mon_square

#check TopComb.Quantization.ConjSymmetry.functionConj_apply
/-- info: 'TopComb.Quantization.ConjSymmetry.functionConj_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.ConjSymmetry.functionConj_apply

#check TopComb.Quantization.ConjSymmetry.functionConj_projection
/-- info: 'TopComb.Quantization.ConjSymmetry.functionConj_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.ConjSymmetry.functionConj_projection

#check TopComb.Quantization.ConjSymmetry.coeffPoly_evalPoly
/-- info: 'TopComb.Quantization.ConjSymmetry.coeffPoly_evalPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.ConjSymmetry.coeffPoly_evalPoly

#check TopComb.Quantization.ConjSymmetry.evalPoly_polyConj
/-- info: 'TopComb.Quantization.ConjSymmetry.evalPoly_polyConj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.ConjSymmetry.evalPoly_polyConj

#check TopComb.Quantization.ConjSymmetry.polyConj_polyConj
/-- info: 'TopComb.Quantization.ConjSymmetry.polyConj_polyConj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.ConjSymmetry.polyConj_polyConj

#check TopComb.EquivariantThom.polyConj_polyAction
/-- info: 'TopComb.EquivariantThom.polyConj_polyAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.polyConj_polyAction

#check TopComb.EquivariantThom.polyConj_polyIdem
/-- info: 'TopComb.EquivariantThom.polyConj_polyIdem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.polyConj_polyIdem

#check TopComb.BurnsideRing.idemFun_idemBundle
/-- info: 'TopComb.BurnsideRing.idemFun_idemBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.idemFun_idemBundle

#check TopComb.BurnsideRing.nonempty_iso_of_ambientFun
/-- info: 'TopComb.BurnsideRing.nonempty_iso_of_ambientFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.nonempty_iso_of_ambientFun

#check TopComb.BurnsideRing.of_idemBundle_add
/-- info: 'TopComb.BurnsideRing.of_idemBundle_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.of_idemBundle_add

#check TopComb.BurnsideRing.idemFun_opBundle
/-- info: 'TopComb.BurnsideRing.idemFun_opBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.idemFun_opBundle

#check TopComb.BurnsideRing.homTrace_comp_comm
/-- info: 'TopComb.BurnsideRing.homTrace_comp_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.homTrace_comp_comm

#check TopComb.BurnsideRing.homTrace_of_retract
/-- info: 'TopComb.BurnsideRing.homTrace_of_retract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.homTrace_of_retract

#check TopComb.BurnsideRing.fixedCharacter_of
/-- info: 'TopComb.BurnsideRing.fixedCharacter_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.fixedCharacter_of

#check TopComb.BurnsideRing.fixedCharacter_opBundle
/-- info: 'TopComb.BurnsideRing.fixedCharacter_opBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.fixedCharacter_opBundle

#check TopComb.BurnsideRing.fixedCharacter_productBundleK
/-- info: 'TopComb.BurnsideRing.fixedCharacter_productBundleK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.fixedCharacter_productBundleK

#check TopComb.BurnsideRing.fixedCharacter_smul
/-- info: 'TopComb.BurnsideRing.fixedCharacter_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.fixedCharacter_smul

#check TopComb.BurnsideRing.fixedCharacter_pull
/-- info: 'TopComb.BurnsideRing.fixedCharacter_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.fixedCharacter_pull

#check TopComb.EquivariantThom.comp_square
/-- info: 'TopComb.EquivariantThom.comp_square' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.comp_square

#check TopComb.EquivariantThom.LineField.continuous_up
/-- info: 'TopComb.EquivariantThom.LineField.continuous_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.LineField.continuous_up

#check TopComb.EquivariantThom.LineField.continuous_dn
/-- info: 'TopComb.EquivariantThom.LineField.continuous_dn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.LineField.continuous_dn

#check TopComb.EquivariantThom.LineField.up_dn
/-- info: 'TopComb.EquivariantThom.LineField.up_dn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.LineField.up_dn

#check TopComb.EquivariantThom.LineField.smul_up
/-- info: 'TopComb.EquivariantThom.LineField.smul_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.LineField.smul_up

#check TopComb.EquivariantThom.LineField.smul_dn
/-- info: 'TopComb.EquivariantThom.LineField.smul_dn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.LineField.smul_dn

#check TopComb.EquivariantThom.LineField.continuous_idem
/-- info: 'TopComb.EquivariantThom.LineField.continuous_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.LineField.continuous_idem

#check TopComb.EquivariantThom.LineField.smul_idem
/-- info: 'TopComb.EquivariantThom.LineField.smul_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.LineField.smul_idem

#check TopComb.EquivariantThom.LineField.idem_proj
/-- info: 'TopComb.EquivariantThom.LineField.idem_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.LineField.idem_proj

#check TopComb.EquivariantThom.LineField.idem_idem
/-- info: 'TopComb.EquivariantThom.LineField.idem_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.LineField.idem_idem

#check TopComb.EquivariantThom.LineField.idemFun_prodBundle
/-- info: 'TopComb.EquivariantThom.LineField.idemFun_prodBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.LineField.idemFun_prodBundle

#check TopComb.EquivariantThom.LineField.dn_up_dn
/-- info: 'TopComb.EquivariantThom.LineField.dn_up_dn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.LineField.dn_up_dn

#check TopComb.EquivariantThom.LineField.up_dn_up
/-- info: 'TopComb.EquivariantThom.LineField.up_dn_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.LineField.up_dn_up

#check TopComb.EquivariantThom.LineField.integral_eq
/-- info: 'TopComb.EquivariantThom.LineField.integral_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.LineField.integral_eq

#check TopComb.EquivariantThom.LineField.comp_eq_smul
/-- info: 'TopComb.EquivariantThom.LineField.comp_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.LineField.comp_eq_smul

#check TopComb.EquivariantThom.LineField.isIndex
/-- info: 'TopComb.EquivariantThom.LineField.isIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.LineField.isIndex

#check TopComb.PoleSphere.norm_coords
/-- info: 'TopComb.PoleSphere.norm_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.norm_coords

#check TopComb.PoleSphere.continuous_coords
/-- info: 'TopComb.PoleSphere.continuous_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.continuous_coords

#check TopComb.PoleSphere.ext_iff
/-- info: 'TopComb.PoleSphere.ext_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.ext_iff

#check TopComb.PoleSphere.ext
/-- info: 'TopComb.PoleSphere.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.ext

#check TopComb.PoleSphere.coords_ne_zero
/-- info: 'TopComb.PoleSphere.coords_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.coords_ne_zero

#check TopComb.PoleSphere.coords_plusPole
/-- info: 'TopComb.PoleSphere.coords_plusPole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.coords_plusPole

#check TopComb.PoleSphere.coords_minusPole
/-- info: 'TopComb.PoleSphere.coords_minusPole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.coords_minusPole

#check TopComb.PoleSphere.norm_units_smul
/-- info: 'TopComb.PoleSphere.norm_units_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.norm_units_smul

#check TopComb.PoleSphere.coords_smul
/-- info: 'TopComb.PoleSphere.coords_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.coords_smul

#check TopComb.PoleSphere.smul_plusPole
/-- info: 'TopComb.PoleSphere.smul_plusPole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.smul_plusPole

#check TopComb.PoleSphere.smul_minusPole
/-- info: 'TopComb.PoleSphere.smul_minusPole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.smul_minusPole

#check TopComb.PoleSphere.continuous_units_smul
/-- info: 'TopComb.PoleSphere.continuous_units_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.continuous_units_smul

#check TopComb.PoleSphere.units_smul_real_smul
/-- info: 'TopComb.PoleSphere.units_smul_real_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.units_smul_real_smul

#check TopComb.PoleSphere.coords_normalize
/-- info: 'TopComb.PoleSphere.coords_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.coords_normalize

#check TopComb.PoleSphere.normalize_coords
/-- info: 'TopComb.PoleSphere.normalize_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.normalize_coords

#check TopComb.PoleSphere.continuous_normalize
/-- info: 'TopComb.PoleSphere.continuous_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.continuous_normalize

#check TopComb.PoleSphere.normalize_congr
/-- info: 'TopComb.PoleSphere.normalize_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.normalize_congr

#check TopComb.PoleSphere.smul_normalize
/-- info: 'TopComb.PoleSphere.smul_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.smul_normalize

#check TopComb.PoleSphere.normalize_smul
/-- info: 'TopComb.PoleSphere.normalize_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.normalize_smul

#check TopComb.PoleSphere.coords_inclRight
/-- info: 'TopComb.PoleSphere.coords_inclRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.coords_inclRight

#check TopComb.PoleSphere.continuous_inclRight
/-- info: 'TopComb.PoleSphere.continuous_inclRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.continuous_inclRight

#check TopComb.PoleSphere.smul_inclRight
/-- info: 'TopComb.PoleSphere.smul_inclRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.smul_inclRight

#check TopComb.PoleSphere.inclRight_plusPole
/-- info: 'TopComb.PoleSphere.inclRight_plusPole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.inclRight_plusPole

#check TopComb.PoleSphere.inclRight_minusPole
/-- info: 'TopComb.PoleSphere.inclRight_minusPole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.inclRight_minusPole

#check TopComb.PoleSphere.fst_eq_of_snd_eq_zero
/-- info: 'TopComb.PoleSphere.fst_eq_of_snd_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.fst_eq_of_snd_eq_zero

#check TopComb.PoleSphere.joinVec_plusPole
/-- info: 'TopComb.PoleSphere.joinVec_plusPole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.joinVec_plusPole

#check TopComb.PoleSphere.joinVec_minusPole
/-- info: 'TopComb.PoleSphere.joinVec_minusPole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.joinVec_minusPole

#check TopComb.PoleSphere.joinVec_ne_zero
/-- info: 'TopComb.PoleSphere.joinVec_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.joinVec_ne_zero

#check TopComb.PoleSphere.continuous_joinMap
/-- info: 'TopComb.PoleSphere.continuous_joinMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.continuous_joinMap

#check TopComb.PoleSphere.smul_joinMap
/-- info: 'TopComb.PoleSphere.smul_joinMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.smul_joinMap

#check TopComb.PoleSphere.joinMap_plusPole
/-- info: 'TopComb.PoleSphere.joinMap_plusPole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.joinMap_plusPole

#check TopComb.PoleSphere.joinMap_minusPole
/-- info: 'TopComb.PoleSphere.joinMap_minusPole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.joinMap_minusPole

#check TopComb.PoleSphere.stereoVec_ne_zero
/-- info: 'TopComb.PoleSphere.stereoVec_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.stereoVec_ne_zero

#check TopComb.PoleSphere.ofOnePoint_infty
/-- info: 'TopComb.PoleSphere.ofOnePoint_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.ofOnePoint_infty

#check TopComb.PoleSphere.ofOnePoint_coe
/-- info: 'TopComb.PoleSphere.ofOnePoint_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.ofOnePoint_coe

#check TopComb.PoleSphere.radius_smul
/-- info: 'TopComb.PoleSphere.radius_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.radius_smul

#check TopComb.PoleSphere.radius_stereoVec
/-- info: 'TopComb.PoleSphere.radius_stereoVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.radius_stereoVec

#check TopComb.PoleSphere.continuous_radius
/-- info: 'TopComb.PoleSphere.continuous_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.continuous_radius

#check TopComb.PoleSphere.stereo_smul
/-- info: 'TopComb.PoleSphere.stereo_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.stereo_smul

#check TopComb.PoleSphere.stereo_stereoVec
/-- info: 'TopComb.PoleSphere.stereo_stereoVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.stereo_stereoVec

#check TopComb.PoleSphere.abs_fst_le_radius
/-- info: 'TopComb.PoleSphere.abs_fst_le_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.abs_fst_le_radius

#check TopComb.PoleSphere.fst_lt_radius
/-- info: 'TopComb.PoleSphere.fst_lt_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.fst_lt_radius

#check TopComb.PoleSphere.stereoVec_stereo
/-- info: 'TopComb.PoleSphere.stereoVec_stereo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.stereoVec_stereo

#check TopComb.PoleSphere.bijective_ofOnePoint
/-- info: 'TopComb.PoleSphere.bijective_ofOnePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.bijective_ofOnePoint

#check TopComb.PoleSphere.continuous_ofOnePoint
/-- info: 'TopComb.PoleSphere.continuous_ofOnePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.continuous_ofOnePoint

#check TopComb.PoleSphere.onePointHomeomorph_infty
/-- info: 'TopComb.PoleSphere.onePointHomeomorph_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.onePointHomeomorph_infty

#check TopComb.PoleSphere.onePointHomeomorph_zero
/-- info: 'TopComb.PoleSphere.onePointHomeomorph_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.onePointHomeomorph_zero

#check TopComb.PoleSphere.stereoVec_smul
/-- info: 'TopComb.PoleSphere.stereoVec_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.stereoVec_smul

#check TopComb.PoleSphere.onePointHomeomorph_coe_smul
/-- info: 'TopComb.PoleSphere.onePointHomeomorph_coe_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.onePointHomeomorph_coe_smul

#check TopComb.UnitSphere.measurePreserving_addHaar_real
/-- info: 'TopComb.UnitSphere.measurePreserving_addHaar_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.measurePreserving_addHaar_real

#check TopComb.UnitSphere.coe_realIsometry
/-- info: 'TopComb.UnitSphere.coe_realIsometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.coe_realIsometry

#check TopComb.UnitSphere.coe_realIsometry_symm
/-- info: 'TopComb.UnitSphere.coe_realIsometry_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.coe_realIsometry_symm

#check TopComb.UnitSphere.measurePreserving_realIsometry
/-- info: 'TopComb.UnitSphere.measurePreserving_realIsometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.measurePreserving_realIsometry

#check TopComb.TwoGroup.sign_gen
/-- info: 'TopComb.TwoGroup.sign_gen' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwoGroup.sign_gen

#check TopComb.TwoGroup.gen_ne_one
/-- info: 'TopComb.TwoGroup.gen_ne_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwoGroup.gen_ne_one

#check TopComb.TwoGroup.gen_mul_gen
/-- info: 'TopComb.TwoGroup.gen_mul_gen' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwoGroup.gen_mul_gen

#check TopComb.TwoGroup.eq_one_or
/-- info: 'TopComb.TwoGroup.eq_one_or' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwoGroup.eq_one_or

#check TopComb.PoleSphere.twoGroup_smul
/-- info: 'TopComb.PoleSphere.twoGroup_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.twoGroup_smul

#check TopComb.PoleSphere.twoGroup_smul_plusPole
/-- info: 'TopComb.PoleSphere.twoGroup_smul_plusPole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.twoGroup_smul_plusPole

#check TopComb.PoleSphere.twoGroup_smul_minusPole
/-- info: 'TopComb.PoleSphere.twoGroup_smul_minusPole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.twoGroup_smul_minusPole

#check TopComb.HopfSpace.coord_ofCoord
/-- info: 'TopComb.HopfSpace.coord_ofCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.coord_ofCoord

#check TopComb.HopfSpace.ext_iff
/-- info: 'TopComb.HopfSpace.ext_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.ext_iff

#check TopComb.HopfSpace.ext
/-- info: 'TopComb.HopfSpace.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.ext

#check TopComb.HopfSpace.coord_add
/-- info: 'TopComb.HopfSpace.coord_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.coord_add

#check TopComb.HopfSpace.coord_smul
/-- info: 'TopComb.HopfSpace.coord_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.coord_smul

#check TopComb.HopfSpace.coord_zero
/-- info: 'TopComb.HopfSpace.coord_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.coord_zero

#check TopComb.HopfSpace.coord_neg
/-- info: 'TopComb.HopfSpace.coord_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.coord_neg

#check TopComb.HopfSpace.continuous_coord
/-- info: 'TopComb.HopfSpace.continuous_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.continuous_coord

#check TopComb.HopfSpace.inner_eq
/-- info: 'TopComb.HopfSpace.inner_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.inner_eq

#check TopComb.HopfSpace.weight_one
/-- info: 'TopComb.HopfSpace.weight_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.weight_one

#check TopComb.HopfSpace.weight_mul
/-- info: 'TopComb.HopfSpace.weight_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.weight_mul

#check TopComb.HopfSpace.conj_weight
/-- info: 'TopComb.HopfSpace.conj_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.conj_weight

#check TopComb.HopfSpace.weight_mul_self
/-- info: 'TopComb.HopfSpace.weight_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.weight_mul_self

#check TopComb.HopfSpace.coord_units_smul
/-- info: 'TopComb.HopfSpace.coord_units_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.coord_units_smul

#check TopComb.HopfSpace.inner_units_smul
/-- info: 'TopComb.HopfSpace.inner_units_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.inner_units_smul

#check TopComb.HopfSpace.coord_quat
/-- info: 'TopComb.HopfSpace.coord_quat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.coord_quat

#check TopComb.HopfSpace.quat_quat
/-- info: 'TopComb.HopfSpace.quat_quat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.quat_quat

#check TopComb.HopfSpace.inner_quat_quat
/-- info: 'TopComb.HopfSpace.inner_quat_quat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.inner_quat_quat

#check TopComb.HopfSpace.inner_quat_self
/-- info: 'TopComb.HopfSpace.inner_quat_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.inner_quat_self

#check TopComb.HopfSpace.quat_units_smul
/-- info: 'TopComb.HopfSpace.quat_units_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.quat_units_smul

#check TopComb.HopfSpace.symmetry_smul
/-- info: 'TopComb.HopfSpace.symmetry_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.symmetry_smul

#check TopComb.SignSpace.fst_ofCoord
/-- info: 'TopComb.SignSpace.fst_ofCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignSpace.fst_ofCoord

#check TopComb.SignSpace.snd_ofCoord
/-- info: 'TopComb.SignSpace.snd_ofCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignSpace.snd_ofCoord

#check TopComb.SignSpace.ext_iff
/-- info: 'TopComb.SignSpace.ext_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignSpace.ext_iff

#check TopComb.SignSpace.ext
/-- info: 'TopComb.SignSpace.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignSpace.ext

#check TopComb.SignSpace.continuous_fst
/-- info: 'TopComb.SignSpace.continuous_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignSpace.continuous_fst

#check TopComb.SignSpace.continuous_snd
/-- info: 'TopComb.SignSpace.continuous_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignSpace.continuous_snd

#check TopComb.SignSpace.norm_sq
/-- info: 'TopComb.SignSpace.norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignSpace.norm_sq

#check TopComb.SignSpace.continuous_ofCoord
/-- info: 'TopComb.SignSpace.continuous_ofCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignSpace.continuous_ofCoord

#check TopComb.SignSpace.fst_neg
/-- info: 'TopComb.SignSpace.fst_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignSpace.fst_neg

#check TopComb.SignSpace.snd_neg
/-- info: 'TopComb.SignSpace.snd_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignSpace.snd_neg

#check TopComb.SignSpace.twoGroup_smul
/-- info: 'TopComb.SignSpace.twoGroup_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignSpace.twoGroup_smul

#check TopComb.SignSpace.one_or_gen_smul
/-- info: 'TopComb.SignSpace.one_or_gen_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignSpace.one_or_gen_smul

#check TopComb.HopfSpace.continuous_hopfVec
/-- info: 'TopComb.HopfSpace.continuous_hopfVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.continuous_hopfVec

#check TopComb.HopfSpace.norm_sq
/-- info: 'TopComb.HopfSpace.norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.norm_sq

#check TopComb.HopfSpace.radius_hopfVec
/-- info: 'TopComb.HopfSpace.radius_hopfVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.radius_hopfVec

#check TopComb.HopfSpace.radius_hopfVec_coe
/-- info: 'TopComb.HopfSpace.radius_hopfVec_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.radius_hopfVec_coe

#check TopComb.HopfSpace.hopfVec_ne_zero
/-- info: 'TopComb.HopfSpace.hopfVec_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.hopfVec_ne_zero

#check TopComb.HopfSpace.hopfVec_smul
/-- info: 'TopComb.HopfSpace.hopfVec_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.hopfVec_smul

#check TopComb.HopfSpace.hopfVec_quat
/-- info: 'TopComb.HopfSpace.hopfVec_quat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.hopfVec_quat

#check TopComb.HopfSpace.hopfVec_twoGroup_smul
/-- info: 'TopComb.HopfSpace.hopfVec_twoGroup_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.hopfVec_twoGroup_smul

#check TopComb.HopfSpace.continuous_hopfPoint
/-- info: 'TopComb.HopfSpace.continuous_hopfPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.continuous_hopfPoint

#check TopComb.HopfSpace.hopfPoint_quat
/-- info: 'TopComb.HopfSpace.hopfPoint_quat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.hopfPoint_quat

#check TopComb.HopfSpace.hopfPoint_smul
/-- info: 'TopComb.HopfSpace.hopfPoint_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.hopfPoint_smul

#check TopComb.HopfSpace.hopfMap_mk
/-- info: 'TopComb.HopfSpace.hopfMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.hopfMap_mk

#check TopComb.HopfSpace.continuous_hopfMap
/-- info: 'TopComb.HopfSpace.continuous_hopfMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.continuous_hopfMap

#check TopComb.HopfSpace.hopfMap_quat
/-- info: 'TopComb.HopfSpace.hopfMap_quat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.hopfMap_quat

#check TopComb.HopfSpace.polyCharacter_two_mul
/-- info: 'TopComb.HopfSpace.polyCharacter_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.polyCharacter_two_mul

#check TopComb.HopfSpace.polyCharacter_two_mul_add_one
/-- info: 'TopComb.HopfSpace.polyCharacter_two_mul_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.polyCharacter_two_mul_add_one

#check TopComb.HopfSpace.polyCharacter_add_two
/-- info: 'TopComb.HopfSpace.polyCharacter_add_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.polyCharacter_add_two

#check TopComb.HopfSpace.polyCharacter_second_difference
/-- info: 'TopComb.HopfSpace.polyCharacter_second_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.polyCharacter_second_difference

#check TopComb.HopfSpace.coeff_two_mul_powerSeries
/-- info: 'TopComb.HopfSpace.coeff_two_mul_powerSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.coeff_two_mul_powerSeries

#check TopComb.HopfSpace.prod_powerSeries_weight
/-- info: 'TopComb.HopfSpace.prod_powerSeries_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.prod_powerSeries_weight

#check TopComb.HopfSpace.coord_basis
/-- info: 'TopComb.HopfSpace.coord_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.coord_basis

#check TopComb.HopfSpace.smul_basis
/-- info: 'TopComb.HopfSpace.smul_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.smul_basis

#check TopComb.HopfSpace.character_polynomials
/-- info: 'TopComb.HopfSpace.character_polynomials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.character_polynomials

#check TopComb.HopfSpace.hopfRho_apply
/-- info: 'TopComb.HopfSpace.hopfRho_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.hopfRho_apply

#check TopComb.HopfSpace.lineProjection_twoGroup_smul
/-- info: 'TopComb.HopfSpace.lineProjection_twoGroup_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.lineProjection_twoGroup_smul

#check TopComb.HopfSpace.lineProjection_idem
/-- info: 'TopComb.HopfSpace.lineProjection_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.lineProjection_idem

#check TopComb.HopfSpace.SphereField.continuous_toFun
/-- info: 'TopComb.HopfSpace.SphereField.continuous_toFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.SphereField.continuous_toFun

#check TopComb.HopfSpace.SphereField.smul_toFun
/-- info: 'TopComb.HopfSpace.SphereField.smul_toFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.SphereField.smul_toFun

#check TopComb.HopfSpace.SphereField.congr
/-- info: 'TopComb.HopfSpace.SphereField.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.SphereField.congr

#check TopComb.HopfSpace.SphereField.proj_mk
/-- info: 'TopComb.HopfSpace.SphereField.proj_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.SphereField.proj_mk

#check TopComb.HopfSpace.SphereField.continuous_proj
/-- info: 'TopComb.HopfSpace.SphereField.continuous_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.SphereField.continuous_proj

#check TopComb.HopfSpace.SphereField.proj_idem
/-- info: 'TopComb.HopfSpace.SphereField.proj_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.SphereField.proj_idem

#check TopComb.HopfSpace.SphereField.proj_smul
/-- info: 'TopComb.HopfSpace.SphereField.proj_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.SphereField.proj_smul

#check TopComb.HopfSpace.SphereField.trace_smulRight
/-- info: 'TopComb.HopfSpace.SphereField.trace_smulRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.SphereField.trace_smulRight

#check TopComb.HopfSpace.SphereField.fixedCharacter_lineClass
/-- info: 'TopComb.HopfSpace.SphereField.fixedCharacter_lineClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.SphereField.fixedCharacter_lineClass

#check TopComb.HopfSpace.SphereField.indexK_lineClass
/-- info: 'TopComb.HopfSpace.SphereField.indexK_lineClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.SphereField.indexK_lineClass

#check TopComb.HopfSpace.SphereField.indexK_self
/-- info: 'TopComb.HopfSpace.SphereField.indexK_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.SphereField.indexK_self

#check TopComb.HopfSpace.SphereField.indexK_quat
/-- info: 'TopComb.HopfSpace.SphereField.indexK_quat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.SphereField.indexK_quat

#check TopComb.HopfSpace.SphereField.indexK_const
/-- info: 'TopComb.HopfSpace.SphereField.indexK_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.SphereField.indexK_const

#check TopComb.BurnsideRing.pull_opBundle
/-- info: 'TopComb.BurnsideRing.pull_opBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pull_opBundle

#check TopComb.BurnsideRing.of_opBundle_add
/-- info: 'TopComb.BurnsideRing.of_opBundle_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.of_opBundle_add

#check TopComb.HopfSpace.coord_blockOp
/-- info: 'TopComb.HopfSpace.coord_blockOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.coord_blockOp

#check TopComb.HopfSpace.blockOp_blockOp
/-- info: 'TopComb.HopfSpace.blockOp_blockOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.blockOp_blockOp

#check TopComb.HopfSpace.blockOp_real_smul
/-- info: 'TopComb.HopfSpace.blockOp_real_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.blockOp_real_smul

#check TopComb.HopfSpace.blockOp_twoGroup_smul
/-- info: 'TopComb.HopfSpace.blockOp_twoGroup_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.blockOp_twoGroup_smul

#check TopComb.HopfSpace.continuous_blockOp
/-- info: 'TopComb.HopfSpace.continuous_blockOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.continuous_blockOp

#check TopComb.HopfSpace.quatProj_apply
/-- info: 'TopComb.HopfSpace.quatProj_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.quatProj_apply

#check TopComb.HopfSpace.radius_pos
/-- info: 'TopComb.HopfSpace.radius_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.radius_pos

#check TopComb.HopfSpace.quatProj_idem
/-- info: 'TopComb.HopfSpace.quatProj_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.quatProj_idem

#check TopComb.HopfSpace.quatProj_real_smul
/-- info: 'TopComb.HopfSpace.quatProj_real_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.quatProj_real_smul

#check TopComb.HopfSpace.quatProj_twoGroup_smul
/-- info: 'TopComb.HopfSpace.quatProj_twoGroup_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.quatProj_twoGroup_smul

#check TopComb.HopfSpace.quatProj_hopfVec
/-- info: 'TopComb.HopfSpace.quatProj_hopfVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.quatProj_hopfVec

#check TopComb.HopfSpace.continuous_hopfProj
/-- info: 'TopComb.HopfSpace.continuous_hopfProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.continuous_hopfProj

#check TopComb.HopfSpace.hopfProj_idem
/-- info: 'TopComb.HopfSpace.hopfProj_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.hopfProj_idem

#check TopComb.HopfSpace.hopfProj_smul
/-- info: 'TopComb.HopfSpace.hopfProj_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.hopfProj_smul

#check TopComb.HopfSpace.hopfProj_hopfPoint
/-- info: 'TopComb.HopfSpace.hopfProj_hopfPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.hopfProj_hopfPoint

#check TopComb.HopfSpace.pull_hopfClass
/-- info: 'TopComb.HopfSpace.pull_hopfClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.pull_hopfClass

#check TopComb.HopfSpace.gen_smul_unit
/-- info: 'TopComb.HopfSpace.gen_smul_unit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.gen_smul_unit

#check TopComb.HopfSpace.lineCharacter_apply
/-- info: 'TopComb.HopfSpace.lineCharacter_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.lineCharacter_apply

#check TopComb.HopfSpace.lineCharacter_smul
/-- info: 'TopComb.HopfSpace.lineCharacter_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.lineCharacter_smul

#check TopComb.HopfSpace.lineCharacter_of_index
/-- info: 'TopComb.HopfSpace.lineCharacter_of_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.lineCharacter_of_index

#check TopComb.HopfSpace.continuous_constPlus
/-- info: 'TopComb.HopfSpace.continuous_constPlus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.continuous_constPlus

#check TopComb.HopfSpace.fixedCharacter_minusPole_reduced
/-- info: 'TopComb.HopfSpace.fixedCharacter_minusPole_reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.fixedCharacter_minusPole_reduced

#check TopComb.HopfSpace.hopfCharacter_eq
/-- info: 'TopComb.HopfSpace.hopfCharacter_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.hopfCharacter_eq

#check TopComb.HopfSpace.coe_basis_smul
/-- info: 'TopComb.HopfSpace.coe_basis_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.coe_basis_smul

#check TopComb.HopfSpace.hopfProj_plusPole
/-- info: 'TopComb.HopfSpace.hopfProj_plusPole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.hopfProj_plusPole

#check TopComb.HopfSpace.pull_constPlus_hopfClass
/-- info: 'TopComb.HopfSpace.pull_constPlus_hopfClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.pull_constPlus_hopfClass

#check TopComb.HopfSpace.hopfCharacter_hopfClass
/-- info: 'TopComb.HopfSpace.hopfCharacter_hopfClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.hopfCharacter_hopfClass

#check TopComb.HopfSpace.trace_hopfRho_hopfProj
/-- info: 'TopComb.HopfSpace.trace_hopfRho_hopfProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.trace_hopfRho_hopfProj

#check TopComb.HopfSpace.poleDifference_hopfClass
/-- info: 'TopComb.HopfSpace.poleDifference_hopfClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.poleDifference_hopfClass

#check TopComb.HopfSpace.continuous_fromOnePoint
/-- info: 'TopComb.HopfSpace.continuous_fromOnePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.continuous_fromOnePoint

#check TopComb.HopfSpace.continuous_toOnePoint
/-- info: 'TopComb.HopfSpace.continuous_toOnePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.continuous_toOnePoint

#check TopComb.HopfSpace.exists_reduced_eq
/-- info: 'TopComb.HopfSpace.exists_reduced_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.exists_reduced_eq

#check TopComb.HopfSpace.hopfCharacter_mul_poleDifference
/-- info: 'TopComb.HopfSpace.hopfCharacter_mul_poleDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.hopfCharacter_mul_poleDifference

#check TopComb.HopfSpace.neg_four_mul_hopfCharacter
/-- info: 'TopComb.HopfSpace.neg_four_mul_hopfCharacter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfSpace.neg_four_mul_hopfCharacter

#check TopComb.EquivariantThom.idemFun_polyBundle
/-- info: 'TopComb.EquivariantThom.idemFun_polyBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.idemFun_polyBundle

#check TopComb.EquivariantThom.fixedCharacter_polyBundle
/-- info: 'TopComb.EquivariantThom.fixedCharacter_polyBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.fixedCharacter_polyBundle

#check TopComb.EquivariantThom.exists_indexDatum_polyBundle
/-- info: 'TopComb.EquivariantThom.exists_indexDatum_polyBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.exists_indexDatum_polyBundle

#check TopComb.EquivariantThom.exists_isIndex_polyBundle
/-- info: 'TopComb.EquivariantThom.exists_isIndex_polyBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.exists_isIndex_polyBundle

#check TopComb.trace_eq_finrank_range
/-- info: 'TopComb.trace_eq_finrank_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trace_eq_finrank_range

#check TopComb.exists_trace_eq_int
/-- info: 'TopComb.exists_trace_eq_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_trace_eq_int

#check TopComb.SymmetricFamily.finiteDimensional
/-- info: 'TopComb.SymmetricFamily.finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.finiteDimensional

#check TopComb.SymmetricFamily.invol_invol
/-- info: 'TopComb.SymmetricFamily.invol_invol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.invol_invol

#check TopComb.SymmetricFamily.struct_struct
/-- info: 'TopComb.SymmetricFamily.struct_struct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.struct_struct

#check TopComb.SymmetricFamily.struct_invol
/-- info: 'TopComb.SymmetricFamily.struct_invol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.struct_invol

#check TopComb.SymmetricFamily.continuous_idem
/-- info: 'TopComb.SymmetricFamily.continuous_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.continuous_idem

#check TopComb.SymmetricFamily.idem_idem
/-- info: 'TopComb.SymmetricFamily.idem_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.idem_idem

#check TopComb.SymmetricFamily.idem_gen_smul
/-- info: 'TopComb.SymmetricFamily.idem_gen_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.idem_gen_smul

#check TopComb.SymmetricFamily.struct_idem
/-- info: 'TopComb.SymmetricFamily.struct_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.struct_idem

#check TopComb.SymmetricFamily.rep_gen
/-- info: 'TopComb.SymmetricFamily.rep_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.rep_gen

#check TopComb.SymmetricFamily.idem_smul
/-- info: 'TopComb.SymmetricFamily.idem_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.idem_smul

#check TopComb.SymmetricFamily.fixedCharacter_bundle
/-- info: 'TopComb.SymmetricFamily.fixedCharacter_bundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.fixedCharacter_bundle

#check TopComb.SymmetricFamily.exists_fixedTrace_eq
/-- info: 'TopComb.SymmetricFamily.exists_fixedTrace_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.exists_fixedTrace_eq

#check TopComb.SymmetricFamily.exists_poleTrace_eq
/-- info: 'TopComb.SymmetricFamily.exists_poleTrace_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.exists_poleTrace_eq

#check TopComb.PoleDivisible.of_map
/-- info: 'TopComb.PoleDivisible.of_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleDivisible.of_map

#check TopComb.PoleSphere.mapInjective_ne_zero
/-- info: 'TopComb.PoleSphere.mapInjective_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.mapInjective_ne_zero

#check TopComb.PoleSphere.coords_mapInjective
/-- info: 'TopComb.PoleSphere.coords_mapInjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.coords_mapInjective

#check TopComb.PoleSphere.continuous_mapInjective
/-- info: 'TopComb.PoleSphere.continuous_mapInjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleSphere.continuous_mapInjective

#check TopComb.PoleDivisible.of_injective
/-- info: 'TopComb.PoleDivisible.of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleDivisible.of_injective

#check TopComb.SymmetricFamily.coordStruct_coordCLE
/-- info: 'TopComb.SymmetricFamily.coordStruct_coordCLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.coordStruct_coordCLE

#check TopComb.SymmetricFamily.coordStruct_coordStruct
/-- info: 'TopComb.SymmetricFamily.coordStruct_coordStruct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.coordStruct_coordStruct

#check TopComb.SymmetricFamily.coordAction_coordCLE
/-- info: 'TopComb.SymmetricFamily.coordAction_coordCLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.coordAction_coordCLE

#check TopComb.SymmetricFamily.coordStruct_coordAction
/-- info: 'TopComb.SymmetricFamily.coordStruct_coordAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.coordStruct_coordAction

#check TopComb.SymmetricFamily.idemOp_bundle_coordCLE
/-- info: 'TopComb.SymmetricFamily.idemOp_bundle_coordCLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.idemOp_bundle_coordCLE

#check TopComb.SymmetricFamily.polyAction_gen_gen
/-- info: 'TopComb.SymmetricFamily.polyAction_gen_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.polyAction_gen_gen

#check TopComb.SymmetricFamily.polyConj_polyIdem_bundle
/-- info: 'TopComb.SymmetricFamily.polyConj_polyIdem_bundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.polyConj_polyIdem_bundle

#check TopComb.SymmetricFamily.polyIdem_gen_smul
/-- info: 'TopComb.SymmetricFamily.polyIdem_gen_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.polyIdem_gen_smul

#check TopComb.SymmetricFamily.polyIdem_polyIdem
/-- info: 'TopComb.SymmetricFamily.polyIdem_polyIdem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.polyIdem_polyIdem

#check TopComb.SymmetricFamily.polyConj_gen
/-- info: 'TopComb.SymmetricFamily.polyConj_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.polyConj_gen

#check TopComb.SymmetricFamily.fixedTrace_indexFamily
/-- info: 'TopComb.SymmetricFamily.fixedTrace_indexFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.fixedTrace_indexFamily

#check TopComb.continuous_hopfJoinFun
/-- info: 'TopComb.continuous_hopfJoinFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_hopfJoinFun

#check TopComb.hopfJoinFun_smul
/-- info: 'TopComb.hopfJoinFun_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hopfJoinFun_smul

#check TopComb.continuous_hopfJoin
/-- info: 'TopComb.continuous_hopfJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_hopfJoin

#check TopComb.continuous_inclSign
/-- info: 'TopComb.continuous_inclSign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_inclSign

#check TopComb.character_indexK_hopfJoin
/-- info: 'TopComb.character_indexK_hopfJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.character_indexK_hopfJoin

#check TopComb.character_indexK_hopfJoin_sub
/-- info: 'TopComb.character_indexK_hopfJoin_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.character_indexK_hopfJoin_sub

#check TopComb.PoleDivisible.periodicity
/-- info: 'TopComb.PoleDivisible.periodicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleDivisible.periodicity

#check TopComb.subsingleton_homotopyGroup_two_specialOrthogonalGroup
/-- info: 'TopComb.subsingleton_homotopyGroup_two_specialOrthogonalGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_homotopyGroup_two_specialOrthogonalGroup

#check TopComb.nullhomotopic_glPos
/-- info: 'TopComb.nullhomotopic_glPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nullhomotopic_glPos

#check TopComb.exists_extension_det_ne_zero
/-- info: 'TopComb.exists_extension_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_det_ne_zero

#check TopComb.exists_real_coordinates
/-- info: 'TopComb.exists_real_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_real_coordinates

#check TopComb.even_finrank_of_struct
/-- info: 'TopComb.even_finrank_of_struct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.even_finrank_of_struct

#check TopComb.realOp_apply
/-- info: 'TopComb.realOp_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realOp_apply

#check TopComb.realOp_mul
/-- info: 'TopComb.realOp_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realOp_mul

#check TopComb.realOp_one
/-- info: 'TopComb.realOp_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realOp_one

#check TopComb.continuous_realOp
/-- info: 'TopComb.continuous_realOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_realOp

#check TopComb.trace_realOp
/-- info: 'TopComb.trace_realOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trace_realOp

#check TopComb.conjCLM_apply
/-- info: 'TopComb.conjCLM_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjCLM_apply

#check TopComb.conjCLM_realOp
/-- info: 'TopComb.conjCLM_realOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjCLM_realOp

#check TopComb.SymmetricFamily.fixedTrace_ofReal
/-- info: 'TopComb.SymmetricFamily.fixedTrace_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.fixedTrace_ofReal

#check TopComb.SymmetricFamily.exists_real_matrices
/-- info: 'TopComb.SymmetricFamily.exists_real_matrices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.exists_real_matrices

#check TopComb.ClutchingDivisible.of_fintype
/-- info: 'TopComb.ClutchingDivisible.of_fintype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClutchingDivisible.of_fintype

#check TopComb.abs_fst_coords_le
/-- info: 'TopComb.abs_fst_coords_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.abs_fst_coords_le

#check TopComb.equatorWeight_mul_self
/-- info: 'TopComb.equatorWeight_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equatorWeight_mul_self

#check TopComb.norm_snd_coords_eq_one
/-- info: 'TopComb.norm_snd_coords_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_snd_coords_eq_one

#check TopComb.continuous_clutchingIdem
/-- info: 'TopComb.continuous_clutchingIdem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_clutchingIdem

#check TopComb.clutchingIdem_mul_self
/-- info: 'TopComb.clutchingIdem_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.clutchingIdem_mul_self

#check TopComb.clutchingIdem_neg
/-- info: 'TopComb.clutchingIdem_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.clutchingIdem_neg

#check TopComb.trace_four_blocks
/-- info: 'TopComb.trace_four_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trace_four_blocks

#check TopComb.PoleDivisible.clutchingDivisible
/-- info: 'TopComb.PoleDivisible.clutchingDivisible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleDivisible.clutchingDivisible

#check TopComb.mul_transportStep
/-- info: 'TopComb.mul_transportStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_transportStep

#check TopComb.transportStep_self
/-- info: 'TopComb.transportStep_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transportStep_self

#check TopComb.mul_transport
/-- info: 'TopComb.mul_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_transport

#check TopComb.transport_mul_of_comm
/-- info: 'TopComb.transport_mul_of_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transport_mul_of_comm

#check TopComb.det_transport_ne_zero
/-- info: 'TopComb.det_transport_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.det_transport_ne_zero

#check TopComb.continuous_transportStep
/-- info: 'TopComb.continuous_transportStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_transportStep

#check TopComb.continuous_transport
/-- info: 'TopComb.continuous_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_transport

#check TopComb.exists_subdivision
/-- info: 'TopComb.exists_subdivision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_subdivision

#check TopComb.extend_involution_mul_self
/-- info: 'TopComb.extend_involution_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.extend_involution_mul_self

#check TopComb.meridianVec_ne_zero
/-- info: 'TopComb.meridianVec_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.meridianVec_ne_zero

#check TopComb.continuous_meridian
/-- info: 'TopComb.continuous_meridian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_meridian

#check TopComb.meridian_zero
/-- info: 'TopComb.meridian_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.meridian_zero

#check TopComb.meridian_one
/-- info: 'TopComb.meridian_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.meridian_one

#check TopComb.gen_smul_meridian
/-- info: 'TopComb.gen_smul_meridian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gen_smul_meridian

#check TopComb.ClutchingDivisible.poleDivisible
/-- info: 'TopComb.ClutchingDivisible.poleDivisible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClutchingDivisible.poleDivisible

#check TopComb.monotone_adamsCliffordExp
/-- info: 'TopComb.monotone_adamsCliffordExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.monotone_adamsCliffordExp

#check TopComb.even_finrank_range
/-- info: 'TopComb.even_finrank_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.even_finrank_range

#check TopComb.trace_involution_comp
/-- info: 'TopComb.trace_involution_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trace_involution_comp

#check TopComb.SymmetricFamily.fixedTrace_eq
/-- info: 'TopComb.SymmetricFamily.fixedTrace_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.fixedTrace_eq

#check TopComb.SymmetricFamily.poleTrace_eq
/-- info: 'TopComb.SymmetricFamily.poleTrace_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.poleTrace_eq

#check TopComb.SymmetricFamily.even_ranks
/-- info: 'TopComb.SymmetricFamily.even_ranks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.even_ranks

#check TopComb.SymmetricFamily.finrank_poles
/-- info: 'TopComb.SymmetricFamily.finrank_poles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SymmetricFamily.finrank_poles

#check TopComb.poleDivisible_one
/-- info: 'TopComb.poleDivisible_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poleDivisible_one

#check TopComb.poleDivisible_neg_two
/-- info: 'TopComb.poleDivisible_neg_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poleDivisible_neg_two

#check TopComb.poleDivisible_two
/-- info: 'TopComb.poleDivisible_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poleDivisible_two

#check TopComb.poleDivisible_neg_four
/-- info: 'TopComb.poleDivisible_neg_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poleDivisible_neg_four

#check TopComb.exists_det_trace_involution
/-- info: 'TopComb.exists_det_trace_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_det_trace_involution

#check TopComb.clutchingDivisible_four
/-- info: 'TopComb.clutchingDivisible_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.clutchingDivisible_four

#check TopComb.ClutchingDivisible.of_three_le
/-- info: 'TopComb.ClutchingDivisible.of_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClutchingDivisible.of_three_le

#check TopComb.ClutchingDivisible.exists_trace_eq_of_extension
/-- info: 'TopComb.ClutchingDivisible.exists_trace_eq_of_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClutchingDivisible.exists_trace_eq_of_extension

#check TopComb.ClutchingDivisible.of_prod_real
/-- info: 'TopComb.ClutchingDivisible.of_prod_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClutchingDivisible.of_prod_real

#check TopComb.PoleDivisible.of_finrank_eq
/-- info: 'TopComb.PoleDivisible.of_finrank_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleDivisible.of_finrank_eq

#check TopComb.finrank_signSpace
/-- info: 'TopComb.finrank_signSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_signSpace

#check TopComb.PoleDivisible.of_finrank_eq_add_four
/-- info: 'TopComb.PoleDivisible.of_finrank_eq_add_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PoleDivisible.of_finrank_eq_add_four

#check TopComb.poleDivisible_low
/-- info: 'TopComb.poleDivisible_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poleDivisible_low

#check TopComb.poleDivisible_adamsCliffordExp_aux
/-- info: 'TopComb.poleDivisible_adamsCliffordExp_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poleDivisible_adamsCliffordExp_aux

#check TopComb.poleDivisible_adamsCliffordExp
/-- info: 'TopComb.poleDivisible_adamsCliffordExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poleDivisible_adamsCliffordExp

#check TopComb.clutchingDivisible_adamsCliffordExp
/-- info: 'TopComb.clutchingDivisible_adamsCliffordExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.clutchingDivisible_adamsCliffordExp

#check TopComb.exists_matrix_family
/-- info: 'TopComb.exists_matrix_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_matrix_family

#check TopComb.ClutchingDivisible.exists_trace_eq_of_family
/-- info: 'TopComb.ClutchingDivisible.exists_trace_eq_of_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClutchingDivisible.exists_trace_eq_of_family

#check TopComb.exists_trace_eq_of_family
/-- info: 'TopComb.exists_trace_eq_of_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_trace_eq_of_family

#check TopComb.norm_radialBallPoint
/-- info: 'TopComb.norm_radialBallPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_radialBallPoint

#check TopComb.isQuotientMap_radialBallPoint
/-- info: 'TopComb.isQuotientMap_radialBallPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isQuotientMap_radialBallPoint

#check TopComb.exists_trace_eq_of_homotopy
/-- info: 'TopComb.exists_trace_eq_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_trace_eq_of_homotopy

#check TopComb.Cech.IsCohomologyProjectiveSpace.degree_pos
/-- info: 'TopComb.Cech.IsCohomologyProjectiveSpace.degree_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCohomologyProjectiveSpace.degree_pos

#check TopComb.Cech.IsCohomologyProjectiveSpace.finrank_plane
/-- info: 'TopComb.Cech.IsCohomologyProjectiveSpace.finrank_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCohomologyProjectiveSpace.finrank_plane

#check TopComb.Cech.IsCohomologyProjectiveSpace.totalRank_plane
/-- info: 'TopComb.Cech.IsCohomologyProjectiveSpace.totalRank_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCohomologyProjectiveSpace.totalRank_plane

#check TopComb.Cech.IsCohomologyProjectiveSpace.exists_plane_basis
/-- info: 'TopComb.Cech.IsCohomologyProjectiveSpace.exists_plane_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCohomologyProjectiveSpace.exists_plane_basis

#check TopComb.Cech.of_sq_self
/-- info: 'TopComb.Cech.of_sq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.of_sq_self

#check TopComb.CechBorel.sphereProduct_independent
/-- info: 'TopComb.CechBorel.sphereProduct_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sphereProduct_independent

#check TopComb.CechBorel.exists_evalOf_eq_low
/-- info: 'TopComb.CechBorel.exists_evalOf_eq_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_evalOf_eq_low

#check TopComb.CechBorel.exists_relation_plane
/-- info: 'TopComb.CechBorel.exists_relation_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_relation_plane

#check TopComb.CechBorel.fixedCoord_sq_double
/-- info: 'TopComb.CechBorel.fixedCoord_sq_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedCoord_sq_double

#check TopComb.CechBorel.fixedCoord_mul_self_eq_zero
/-- info: 'TopComb.CechBorel.fixedCoord_mul_self_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedCoord_mul_self_eq_zero

#check TopComb.CechBorel.independent_on_part
/-- info: 'TopComb.CechBorel.independent_on_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.independent_on_part

#check TopComb.CechBorel.involution_projectivePlane
/-- info: 'TopComb.CechBorel.involution_projectivePlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.involution_projectivePlane

#check TopComb.exists_iso_of_pointPullback_eq_zero
/-- info: 'TopComb.exists_iso_of_pointPullback_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_iso_of_pointPullback_eq_zero

#check TopComb.exists_trivial_of_forgetGroup
/-- info: 'TopComb.exists_trivial_of_forgetGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_trivial_of_forgetGroup

#check TopComb.exists_family_of_trivial
/-- info: 'TopComb.exists_family_of_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_family_of_trivial

#check TopComb.traceHom_complexGroup_sub
/-- info: 'TopComb.traceHom_complexGroup_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.traceHom_complexGroup_sub

#check TopComb.EquivariantVectorBundle.pointFiberRep_involution
/-- info: 'TopComb.EquivariantVectorBundle.pointFiberRep_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.pointFiberRep_involution

#check TopComb.exists_traceHom_eq_of_pointPullback
/-- info: 'TopComb.exists_traceHom_eq_of_pointPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_traceHom_eq_of_pointPullback

#check TopComb.exists_traceHom_eq_of_forgetGroup
/-- info: 'TopComb.exists_traceHom_eq_of_forgetGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_traceHom_eq_of_forgetGroup

#check TopComb.one_sub_mul_pow
/-- info: 'TopComb.one_sub_mul_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_sub_mul_pow

#check TopComb.CyclicRepRing.one_sub_gen_mul
/-- info: 'TopComb.CyclicRepRing.one_sub_gen_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicRepRing.one_sub_gen_mul

#check TopComb.character_eq_neg_one
/-- info: 'TopComb.character_eq_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.character_eq_neg_one

#check TopComb.eq_mul_of_traceHom
/-- info: 'TopComb.eq_mul_of_traceHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_mul_of_traceHom

#check TopComb.two_pow_dvd_of_traceHom
/-- info: 'TopComb.two_pow_dvd_of_traceHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_pow_dvd_of_traceHom

#check TopComb.two_pow_mul_dvd_of_pointPullback_eq_zero
/-- info: 'TopComb.two_pow_mul_dvd_of_pointPullback_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_pow_mul_dvd_of_pointPullback_eq_zero

#check TopComb.two_pow_dvd_of_pointPullback_eq_zero
/-- info: 'TopComb.two_pow_dvd_of_pointPullback_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_pow_dvd_of_pointPullback_eq_zero

#check TopComb.continuous_realCharacter
/-- info: 'TopComb.continuous_realCharacter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_realCharacter

#check TopComb.continuousSMul_antipodalAction
/-- info: 'TopComb.continuousSMul_antipodalAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_antipodalAction

#check TopComb.antipodalAction_smul
/-- info: 'TopComb.antipodalAction_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.antipodalAction_smul

#check TopComb.exists_map_cyclicSkeleton
/-- info: 'TopComb.exists_map_cyclicSkeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_map_cyclicSkeleton

#check TopComb.exists_antipodal_join_even
/-- info: 'TopComb.exists_antipodal_join_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_antipodal_join_even

#check TopComb.exists_antipodal_join_odd
/-- info: 'TopComb.exists_antipodal_join_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_antipodal_join_odd

#check TopComb.nonempty_suspension_sphere_homeomorph
/-- info: 'TopComb.nonempty_suspension_sphere_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_suspension_sphere_homeomorph

#check TopComb.exists_homotopic_mapsTo_skeleton_sphere
/-- info: 'TopComb.exists_homotopic_mapsTo_skeleton_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopic_mapsTo_skeleton_sphere

#check TopComb.homotopic_translation_antipodal
/-- info: 'TopComb.homotopic_translation_antipodal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_translation_antipodal

#check TopComb.exists_traceHom_eq_of_divisible
/-- info: 'TopComb.exists_traceHom_eq_of_divisible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_traceHom_eq_of_divisible

#check TopComb.complexGroup_tangentRep_sub
/-- info: 'TopComb.complexGroup_tangentRep_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexGroup_tangentRep_sub

#check TopComb.two_pow_dvd_tangentDifference_of_traceHom
/-- info: 'TopComb.two_pow_dvd_tangentDifference_of_traceHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_pow_dvd_tangentDifference_of_traceHom

#check TopComb.two_pow_dvd_finrank_sub_of_traceHom
/-- info: 'TopComb.two_pow_dvd_finrank_sub_of_traceHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_pow_dvd_finrank_sub_of_traceHom

#check TopComb.exists_traceHom_tangentDifference_of_map
/-- info: 'TopComb.exists_traceHom_tangentDifference_of_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_traceHom_tangentDifference_of_map

#check TopComb.exists_traceHom_tangentDifference_of_pathConnected
/-- info: 'TopComb.exists_traceHom_tangentDifference_of_pathConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_traceHom_tangentDifference_of_pathConnected

#check TopComb.exists_traceHom_tangentDifference
/-- info: 'TopComb.exists_traceHom_tangentDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_traceHom_tangentDifference

#check TopComb.two_pow_dvd_tangentDifference
/-- info: 'TopComb.two_pow_dvd_tangentDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_pow_dvd_tangentDifference

#check TopComb.two_pow_dvd_finrank_sub
/-- info: 'TopComb.two_pow_dvd_finrank_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_pow_dvd_finrank_sub

#check TopComb.exists_traceHom_tangentDifference_of_isStablyDivisible
/-- info: 'TopComb.exists_traceHom_tangentDifference_of_isStablyDivisible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_traceHom_tangentDifference_of_isStablyDivisible

#check TopComb.two_pow_dvd_of_pullback_isStablyDivisible
/-- info: 'TopComb.two_pow_dvd_of_pullback_isStablyDivisible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_pow_dvd_of_pullback_isStablyDivisible

#check TopComb.isStablyDivisible_pullback_of_skeleton
/-- info: 'TopComb.isStablyDivisible_pullback_of_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isStablyDivisible_pullback_of_skeleton

#check TopComb.two_pow_dvd_of_isStablyDivisible
/-- info: 'TopComb.two_pow_dvd_of_isStablyDivisible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_pow_dvd_of_isStablyDivisible

#check TopComb.two_pow_dvd_finrank_sub_of_isStablyDivisible
/-- info: 'TopComb.two_pow_dvd_finrank_sub_of_isStablyDivisible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_pow_dvd_finrank_sub_of_isStablyDivisible

#check TopComb.SignRep.smul_def
/-- info: 'TopComb.SignRep.smul_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignRep.smul_def

#check TopComb.pointFiberRep_signRep
/-- info: 'TopComb.pointFiberRep_signRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointFiberRep_signRep

#check TopComb.trace_signRep
/-- info: 'TopComb.trace_signRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trace_signRep

#check TopComb.pointPullback_signRep
/-- info: 'TopComb.pointPullback_signRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointPullback_signRep

#check TopComb.exists_pointPullback_eq_zero_iff
/-- info: 'TopComb.exists_pointPullback_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pointPullback_eq_zero_iff

#check TopComb.isLocallyEuclideanAt_fixedPoints_of_contMDiffSMul
/-- info: 'TopComb.isLocallyEuclideanAt_fixedPoints_of_contMDiffSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclideanAt_fixedPoints_of_contMDiffSMul

#check TopComb.Cech.not_subsingleton_of_isLocallyEuclideanAt
/-- info: 'TopComb.Cech.not_subsingleton_of_isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.not_subsingleton_of_isLocallyEuclideanAt

#check TopComb.Cech.subsingleton_of_isLocallyEuclideanAt
/-- info: 'TopComb.Cech.subsingleton_of_isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_of_isLocallyEuclideanAt

#check TopComb.Cech.IsModCohomologyDisk.eq_of_isLocallyEuclideanAt
/-- info: 'TopComb.Cech.IsModCohomologyDisk.eq_of_isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsModCohomologyDisk.eq_of_isLocallyEuclideanAt

#check TopComb.Cech.IsModCohomologySphere.eq_of_isLocallyEuclideanAt
/-- info: 'TopComb.Cech.IsModCohomologySphere.eq_of_isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsModCohomologySphere.eq_of_isLocallyEuclideanAt

#check TopComb.Cech.IsCohomologyProjectiveSpace.eq_of_isLocallyEuclideanAt
/-- info: 'TopComb.Cech.IsCohomologyProjectiveSpace.eq_of_isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCohomologyProjectiveSpace.eq_of_isLocallyEuclideanAt

#check TopComb.compactSpace_fixedPoints
/-- info: 'TopComb.compactSpace_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSpace_fixedPoints

#check TopComb.two_pow_dvd_finrank_sub_sphere_prod
/-- info: 'TopComb.two_pow_dvd_finrank_sub_sphere_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_pow_dvd_finrank_sub_sphere_prod

#check TopComb.isLocallyEuclideanAt_sphere_prod
/-- info: 'TopComb.isLocallyEuclideanAt_sphere_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclideanAt_sphere_prod

#check TopComb.two_pow_dvd_sub_of_isModCohomologySphere
/-- info: 'TopComb.two_pow_dvd_sub_of_isModCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_pow_dvd_sub_of_isModCohomologySphere

#check TopComb.sq_sphere_prod_eq_zero
/-- info: 'TopComb.sq_sphere_prod_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sq_sphere_prod_eq_zero

#check TopComb.two_mul_le_two_pow_adamsCliffordExp
/-- info: 'TopComb.two_mul_le_two_pow_adamsCliffordExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_mul_le_two_pow_adamsCliffordExp

#check TopComb.eq_of_two_pow_dvd
/-- info: 'TopComb.eq_of_two_pow_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_two_pow_dvd

#check TopComb.sphere_prod_projectivePlane
/-- info: 'TopComb.sphere_prod_projectivePlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphere_prod_projectivePlane
