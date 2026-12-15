import TopComb.Riemannian.Jung.DeksterModel

/-! # Axiom audit of the library: Dekster's Jung theorem against the model spaces

Prints the main results of `TopComb/Riemannian/Jung/ModelSpace.lean`, `ModelHinge.lean` and
`DeksterModel.lean` (the model spaces of constant curvature in polar coordinates, the spherical
and hyperbolic laws of cosines, the hinge comparison against the model spaces, and the spherical
and hyperbolic forms of Dekster's extension of Jung's theorem) and checks that each of them depends
on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/JungModel.lean` (`scripts/verify.sh` runs every file
of `Audit/`). The file imports only the modules of the results it checks, not the root `TopComb`.

Comments cite the numbering of the paper a result first served ("[2309.16648, ...]"). -/

-- The model spaces in polar coordinates, laws of cosines [2309.16648, Thm. 7.1].
#check TopComb.Jung.curvatureCosine_sq_add_mul_norm_modelVec_sq
/-- info: 'TopComb.Jung.curvatureCosine_sq_add_mul_norm_modelVec_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.curvatureCosine_sq_add_mul_norm_modelVec_sq
#check TopComb.Jung.modelCos_of_norm_eq
/-- info: 'TopComb.Jung.modelCos_of_norm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.modelCos_of_norm_eq
#check TopComb.Jung.sq_modelForm_le
/-- info: 'TopComb.Jung.sq_modelForm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.sq_modelForm_le
#check TopComb.Jung.exists_hasDerivAt_modelCos
/-- info: 'TopComb.Jung.exists_hasDerivAt_modelCos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.exists_hasDerivAt_modelCos
#check TopComb.Jung.arccos_modelCos_le
/-- info: 'TopComb.Jung.arccos_modelCos_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.arccos_modelCos_le
#check TopComb.Jung.arcosh_modelCos_le
/-- info: 'TopComb.Jung.arcosh_modelCos_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.arcosh_modelCos_le
#check TopComb.Jung.two_mul_arcsin_le_arccos_modelCos
/-- info: 'TopComb.Jung.two_mul_arcsin_le_arccos_modelCos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.two_mul_arcsin_le_arccos_modelCos
#check TopComb.Jung.two_mul_arsinh_le_arcosh_modelCos
/-- info: 'TopComb.Jung.two_mul_arsinh_le_arcosh_modelCos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.two_mul_arsinh_le_arcosh_modelCos

-- Hinge comparison against the model spaces.
#check TopComb.Jung.exists_hasDerivAt_riemannianLog_comp
/-- info: 'TopComb.Jung.exists_hasDerivAt_riemannianLog_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.exists_hasDerivAt_riemannianLog_comp
#check TopComb.Jung.exists_modelCurve_of_hinge
/-- info: 'TopComb.Jung.exists_modelCurve_of_hinge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.exists_modelCurve_of_hinge
#check TopComb.Jung.arccos_modelCos_le_of_hinge
/-- info: 'TopComb.Jung.arccos_modelCos_le_of_hinge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.arccos_modelCos_le_of_hinge
#check TopComb.Jung.arcosh_modelCos_le_of_hinge
/-- info: 'TopComb.Jung.arcosh_modelCos_le_of_hinge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.arcosh_modelCos_le_of_hinge

-- Dekster's Jung theorem, spherical and hyperbolic forms [2309.16648, Thm. 7.1].
#check TopComb.Jung.exists_hinge_of_finite
/-- info: 'TopComb.Jung.exists_hinge_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.exists_hinge_of_finite
#check TopComb.Jung.dekster_jung_neg
/-- info: 'TopComb.Jung.dekster_jung_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.dekster_jung_neg
#check TopComb.Jung.dekster_jung_pos_arcsin
/-- info: 'TopComb.Jung.dekster_jung_pos_arcsin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.dekster_jung_pos_arcsin
