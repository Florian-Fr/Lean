module

import TopComb.TransformationGroups.SigmaSpaceSymmetry
import TopComb.TransformationGroups.SigmaSpaceFixed
import TopComb.TransformationGroups.SigmaSpaceBrieskorn

/-! # Axiom audit of the library: the `O(n)`-spaces `Σ_k^{2n-1}`

Prints the main statements on the `O(n)`-spaces `Σ_k^{2n-1}` of Section I.7 of Bredon's
*Introduction to Compact Transformation Groups* and on `W_0^{2n-1}` of Exercise V.4, and checks
that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/SigmaSpace.lean`. -/

#check TopComb.AdjunctionSpace.compactSpace
/-- info: 'TopComb.AdjunctionSpace.compactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdjunctionSpace.compactSpace

#check TopComb.AdjunctionSpace.homeomorphOfDesc
/-- info: 'TopComb.AdjunctionSpace.homeomorphOfDesc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdjunctionSpace.homeomorphOfDesc

#check TopComb.AdjunctionSpace.homeomorphOfDesc_apply
/-- info: 'TopComb.AdjunctionSpace.homeomorphOfDesc_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdjunctionSpace.homeomorphOfDesc_apply

#check TopComb.AdjunctionSpace.injective_desc
/-- info: 'TopComb.AdjunctionSpace.injective_desc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdjunctionSpace.injective_desc

#check TopComb.AdjunctionSpace.mapHomeomorph
/-- info: 'TopComb.AdjunctionSpace.mapHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdjunctionSpace.mapHomeomorph

#check TopComb.AdjunctionSpace.mapHomeomorph_inl
/-- info: 'TopComb.AdjunctionSpace.mapHomeomorph_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdjunctionSpace.mapHomeomorph_inl

#check TopComb.AdjunctionSpace.mapHomeomorph_inr
/-- info: 'TopComb.AdjunctionSpace.mapHomeomorph_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdjunctionSpace.mapHomeomorph_inr

#check TopComb.AdjunctionSpace.surjective_desc
/-- info: 'TopComb.AdjunctionSpace.surjective_desc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdjunctionSpace.surjective_desc

#check TopComb.AdjunctionSpace.t2Space
/-- info: 'TopComb.AdjunctionSpace.t2Space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdjunctionSpace.t2Space

#check TopComb.AdjunctionSpace.t2Space_of_separating
/-- info: 'TopComb.AdjunctionSpace.t2Space_of_separating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdjunctionSpace.t2Space_of_separating

#check TopComb.SigmaPiece.exists_smul_eq
/-- info: 'TopComb.SigmaPiece.exists_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaPiece.exists_smul_eq

#check TopComb.SigmaPiece.halfDiskCoord_smul
/-- info: 'TopComb.SigmaPiece.halfDiskCoord_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaPiece.halfDiskCoord_smul

#check TopComb.SigmaPiece.orbitTypeOf_eq
/-- info: 'TopComb.SigmaPiece.orbitTypeOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaPiece.orbitTypeOf_eq

#check TopComb.SigmaSpace
/-- info: 'TopComb.SigmaSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace

#check TopComb.SigmaSpace.diskCoord_psiEquiv
/-- info: 'TopComb.SigmaSpace.diskCoord_psiEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.diskCoord_psiEquiv

#check TopComb.SigmaSpace.diskCoord_swapEquiv
/-- info: 'TopComb.SigmaSpace.diskCoord_swapEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.diskCoord_swapEquiv

#check TopComb.SigmaSpace.diskMap
/-- info: 'TopComb.SigmaSpace.diskMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.diskMap

#check TopComb.SigmaSpace.exists_diskCoord_eq
/-- info: 'TopComb.SigmaSpace.exists_diskCoord_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.exists_diskCoord_eq

#check TopComb.SigmaSpace.exists_smul_eq_of_diskCoord_eq
/-- info: 'TopComb.SigmaSpace.exists_smul_eq_of_diskCoord_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.exists_smul_eq_of_diskCoord_eq

#check TopComb.SigmaSpace.extendMap_injective
/-- info: 'TopComb.SigmaSpace.extendMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.extendMap_injective

#check TopComb.SigmaSpace.fixedHomeomorph
/-- info: 'TopComb.SigmaSpace.fixedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.fixedHomeomorph

#check TopComb.SigmaSpace.fixedOrthogonalHomeomorph
/-- info: 'TopComb.SigmaSpace.fixedOrthogonalHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.fixedOrthogonalHomeomorph

#check TopComb.SigmaSpace.hasOrthogonalIsotropy
/-- info: 'TopComb.SigmaSpace.hasOrthogonalIsotropy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.hasOrthogonalIsotropy

#check TopComb.SigmaSpace.homeomorphOfDesc
/-- info: 'TopComb.SigmaSpace.homeomorphOfDesc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.homeomorphOfDesc

#check TopComb.SigmaSpace.homeomorphOfDesc_apply
/-- info: 'TopComb.SigmaSpace.homeomorphOfDesc_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.homeomorphOfDesc_apply

#check TopComb.SigmaSpace.injective_desc
/-- info: 'TopComb.SigmaSpace.injective_desc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.injective_desc

#check TopComb.SigmaSpace.inl_torus
/-- info: 'TopComb.SigmaSpace.inl_torus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.inl_torus

#check TopComb.SigmaSpace.isEquivariantGluing
/-- info: 'TopComb.SigmaSpace.isEquivariantGluing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.isEquivariantGluing

#check TopComb.SigmaSpace.oneEquiv
/-- info: 'TopComb.SigmaSpace.oneEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.oneEquiv

#check TopComb.SigmaSpace.oneMap_bijective
/-- info: 'TopComb.SigmaSpace.oneMap_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.oneMap_bijective

#check TopComb.SigmaSpace.orbitTypeOf_eq
/-- info: 'TopComb.SigmaSpace.orbitTypeOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.orbitTypeOf_eq

#check TopComb.SigmaSpace.psiEquiv
/-- info: 'TopComb.SigmaSpace.psiEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.psiEquiv

#check TopComb.SigmaSpace.range_extendMap
/-- info: 'TopComb.SigmaSpace.range_extendMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.range_extendMap

#check TopComb.SigmaSpace.stabilizer_inl
/-- info: 'TopComb.SigmaSpace.stabilizer_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.stabilizer_inl

#check TopComb.SigmaSpace.stabilizer_inr
/-- info: 'TopComb.SigmaSpace.stabilizer_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.stabilizer_inr

#check TopComb.SigmaSpace.surjective_desc
/-- info: 'TopComb.SigmaSpace.surjective_desc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.surjective_desc

#check TopComb.SigmaSpace.swapEquiv
/-- info: 'TopComb.SigmaSpace.swapEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.swapEquiv

#check TopComb.SigmaSpace.zeroEquiv
/-- info: 'TopComb.SigmaSpace.zeroEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.zeroEquiv

#check TopComb.SigmaSpace.zeroMap_bijective
/-- info: 'TopComb.SigmaSpace.zeroMap_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.zeroMap_bijective

#check TopComb.SigmaTorus.extend_sigmaPhi_zpow
/-- info: 'TopComb.SigmaTorus.extend_sigmaPhi_zpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaTorus.extend_sigmaPhi_zpow

#check TopComb.WZero.sigmaSpaceEquiv
/-- info: 'TopComb.WZero.sigmaSpaceEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WZero.sigmaSpaceEquiv

#check TopComb.WZero.sphereProdEquiv
/-- info: 'TopComb.WZero.sphereProdEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WZero.sphereProdEquiv

#check TopComb.diskOrbitStructure
/-- info: 'TopComb.diskOrbitStructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskOrbitStructure

#check TopComb.exists_smul_eq_sigmaCrossSection
/-- info: 'TopComb.exists_smul_eq_sigmaCrossSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_eq_sigmaCrossSection

#check TopComb.forall_smul_eq_iff
/-- info: 'TopComb.forall_smul_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forall_smul_eq_iff

#check TopComb.halfDiskOrbitStructure
/-- info: 'TopComb.halfDiskOrbitStructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfDiskOrbitStructure

#check TopComb.inner_sigmaPhi_zpow
/-- info: 'TopComb.inner_sigmaPhi_zpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_sigmaPhi_zpow

#check TopComb.inner_sigmaTheta
/-- info: 'TopComb.inner_sigmaTheta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_sigmaTheta

#check TopComb.mem_wZeroSet_iff
/-- info: 'TopComb.mem_wZeroSet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_wZeroSet_iff

#check TopComb.norm_sigmaTheta
/-- info: 'TopComb.norm_sigmaTheta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sigmaTheta

#check TopComb.orbitHomeomorphOfFibers
/-- info: 'TopComb.orbitHomeomorphOfFibers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitHomeomorphOfFibers

#check TopComb.sigmaPhi
/-- info: 'TopComb.sigmaPhi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaPhi

#check TopComb.sigmaPhi_zpow_smul
/-- info: 'TopComb.sigmaPhi_zpow_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaPhi_zpow_smul

#check TopComb.sigmaPieceSpaceOver
/-- info: 'TopComb.sigmaPieceSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaPieceSpaceOver

#check TopComb.sigmaPsiTorus_mul_sigmaPhi_zpow
/-- info: 'TopComb.sigmaPsiTorus_mul_sigmaPhi_zpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaPsiTorus_mul_sigmaPhi_zpow

#check TopComb.sigmaSpaceOver
/-- info: 'TopComb.sigmaSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaSpaceOver

#check TopComb.sigmaSpaceOver_neg_equivalent
/-- info: 'TopComb.sigmaSpaceOver_neg_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaSpaceOver_neg_equivalent

#check TopComb.sigmaSpaceOver_proj
/-- info: 'TopComb.sigmaSpaceOver_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaSpaceOver_proj

#check TopComb.sigmaTheta_sigmaTheta
/-- info: 'TopComb.sigmaTheta_sigmaTheta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaTheta_sigmaTheta

#check TopComb.smul_sigmaTheta
/-- info: 'TopComb.smul_sigmaTheta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_sigmaTheta

#check TopComb.stabilizer_sigmaCrossSection
/-- info: 'TopComb.stabilizer_sigmaCrossSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_sigmaCrossSection

#check TopComb.SigmaTorus.extend_fst
/-- info: 'TopComb.SigmaTorus.extend_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaTorus.extend_fst

#check TopComb.SigmaTorus.extend_snd
/-- info: 'TopComb.SigmaTorus.extend_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaTorus.extend_snd
