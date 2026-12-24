import TopComb.Homotopy.Agree
import TopComb.Homotopy.Cube
import TopComb.Homotopy.CubeProd
import TopComb.Homotopy.Freudenthal.Basic
import TopComb.Homotopy.Freudenthal.Hopf
import TopComb.Homotopy.Freudenthal.Meridian
import TopComb.Homotopy.Freudenthal.StableStem
import TopComb.Homotopy.GLPos
import TopComb.Homotopy.JoinSuspension
import TopComb.Homotopy.LowConn
import TopComb.Homotopy.OffDiag
import TopComb.Homotopy.RelUpgrade
import TopComb.Homotopy.SlabGlue
import TopComb.Homotopy.Sphere

/-! # Axiom audit: Homotopy

Axiom audit of Freudenthal's suspension theorem, join suspensions, spheres, low connectivity and
off-diagonal maps (`TopComb/Homotopy/`), from the MWPos program. It imports only the
modules it checks. For each main result (28 here), a `#guard_msgs` check that its axioms are only
`propext`, `Classical.choice` and `Quot.sound`. Run by `scripts/verify.sh` as `lake env lean
-DwarningAsError=true Audit/Homotopy.lean`. -/

-- Freudenthal suspension theorem for spheres (by homology).

-- the meridian Sⁿ → ΩSⁿ⁺¹ is (2n−1)-connected.
#check TopComb.Freudenthal.sphereMeridian_isNConnected

/-- info: 'TopComb.Freudenthal.sphereMeridian_isNConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Freudenthal.sphereMeridian_isNConnected

-- Freudenthal: E : π_{m+1}(Sⁿ) → π_{m+2}(Sⁿ⁺¹) onto for m+1 ≤ 2n−1, n ≥ 2.
#check TopComb.Freudenthal.sphereSuspensionHom_surjective

/-- info: 'TopComb.Freudenthal.sphereSuspensionHom_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Freudenthal.sphereSuspensionHom_surjective

-- Freudenthal: E injective for m+1 ≤ 2n−2, n ≥ 2.
#check TopComb.Freudenthal.sphereSuspensionHom_injective

/-- info: 'TopComb.Freudenthal.sphereSuspensionHom_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Freudenthal.sphereSuspensionHom_injective

-- Freudenthal for the d-fold suspension, onto.
#check TopComb.Freudenthal.sphereSuspensionIter_surjective

/-- info: 'TopComb.Freudenthal.sphereSuspensionIter_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Freudenthal.sphereSuspensionIter_surjective

-- Freudenthal for the d-fold suspension, injective.
#check TopComb.Freudenthal.sphereSuspensionIter_injective

/-- info: 'TopComb.Freudenthal.sphereSuspensionIter_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Freudenthal.sphereSuspensionIter_injective

-- the stable value: ι_{k,j} into the stable stem is bijective for j ≥ k.
#check TopComb.Freudenthal.stableStem_ι_bijective

/-- info: 'TopComb.Freudenthal.stableStem_ι_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Freudenthal.stableStem_ι_bijective

-- Homotopy core, part 1: models, HEP kit, LowConn (an interface of the globalization, proved), agreement.

#check TopComb.lowConnStmt

/-- info: 'TopComb.lowConnStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.lowConnStmt

#check TopComb.offDiagRetraction

/-- info: 'TopComb.offDiagRetraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.offDiagRetraction

#check TopComb.offDiagHomotopy_tupAct

/-- info: 'TopComb.offDiagHomotopy_tupAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.offDiagHomotopy_tupAct

#check TopComb.hasHomotopyExtensionProperty_of_isClosed_union

/-- info: 'TopComb.hasHomotopyExtensionProperty_of_isClosed_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.hasHomotopyExtensionProperty_of_isClosed_union

#check TopComb.hasHomotopyExtensionProperty_frontier_of_convex

/-- info: 'TopComb.hasHomotopyExtensionProperty_frontier_of_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.hasHomotopyExtensionProperty_frontier_of_convex

#check TopComb.AgreeAlong.of_homotopicRel

/-- info: 'TopComb.AgreeAlong.of_homotopicRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.AgreeAlong.of_homotopicRel

#check TopComb.nullhomotopic_sphere_of_lt

/-- info: 'TopComb.nullhomotopic_sphere_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.nullhomotopic_sphere_of_lt

-- Homotopy core: the join-model (radial) suspension and Freudenthal in that model, on free homotopy classes.

#check TopComb.JoinSusp.radialSuspIter_surjective

/-- info: 'TopComb.JoinSusp.radialSuspIter_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.JoinSusp.radialSuspIter_surjective

#check TopComb.JoinSusp.radialSuspIter_injective

/-- info: 'TopComb.JoinSusp.radialSuspIter_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.JoinSusp.radialSuspIter_injective

#check TopComb.JoinSusp.mk_radialSusp

/-- info: 'TopComb.JoinSusp.mk_radialSusp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.JoinSusp.mk_radialSusp

-- pi_{n+1}(S^n), n >= 3, is cyclic of order at most 2, generated by E^{n-2} eta.

#check TopComb.Freudenthal.zpowers_etaClass

/-- info: 'TopComb.Freudenthal.zpowers_etaClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Freudenthal.zpowers_etaClass

#check TopComb.Freudenthal.etaClass_sq

/-- info: 'TopComb.Freudenthal.etaClass_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Freudenthal.etaClass_sq

#check TopComb.Freudenthal.exists_zpowers_eq_top_sq_eq_one

/-- info: 'TopComb.Freudenthal.exists_zpowers_eq_top_sq_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Freudenthal.exists_zpowers_eq_top_sq_eq_one

#check TopComb.Freudenthal.nonempty_addEquiv_zmod_two

/-- info: 'TopComb.Freudenthal.nonempty_addEquiv_zmod_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Freudenthal.nonempty_addEquiv_zmod_two

-- Homotopy core, part 2: slab boundary realization (free form) and reflection gluing (group-free relDiff).

#check TopComb.Slab.exists_homotopic_stack

/-- info: 'TopComb.Slab.exists_homotopic_stack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Slab.exists_homotopic_stack

#check TopComb.Slab.extends_glue_of_homotopic

/-- info: 'TopComb.Slab.extends_glue_of_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Slab.extends_glue_of_homotopic

-- Free homotopy to homotopy rel a face (group-free relDiff, complete).

#check TopComb.Slab.relUpgradeStmt

/-- info: 'TopComb.Slab.relUpgradeStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Slab.relUpgradeStmt

-- The product of cubes is a cube (sup norm), and its slab-boundary form, for the Freudenthal product form.

#check TopComb.finAppendIsometry_image_sphere

/-- info: 'TopComb.finAppendIsometry_image_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.finAppendIsometry_image_sphere

#check TopComb.Slab.bdProdHomeomorph

/-- info: 'TopComb.Slab.bdProdHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Slab.bdProdHomeomorph

-- π₂(GL⁺₃) = 0 in extension form (for the linear frames), and GL⁺(n) ≃ SO(n).

#check TopComb.GLPos.exists_extension_cube_three

/-- info: 'TopComb.GLPos.exists_extension_cube_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.GLPos.exists_extension_cube_three

#check TopComb.GLPos.exists_extension_three

/-- info: 'TopComb.GLPos.exists_extension_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.GLPos.exists_extension_three

#check TopComb.GLPos.homotopic_incl_gsRetract

/-- info: 'TopComb.GLPos.homotopic_incl_gsRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.GLPos.homotopic_incl_gsRetract
