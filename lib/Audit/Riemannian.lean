import TopComb.Riemannian.Convexity
import TopComb.Riemannian.ConvexContractible
import TopComb.Riemannian.Jung.DeksterPos

/-! # Axiom audit of the library: Riemannian geometry

Prints the main results of `TopComb/Riemannian/` (geodesic convexity, the convexity radius,
contractibility of convex sets, and Dekster's extension of Jung's theorem with the comparison
results it uses) and checks that each of them depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/Riemannian.lean` (`scripts/verify.sh` runs every file
of `Audit/`). The file imports only the modules of the results it checks, not the root `TopComb`.

Comments cite the numbering of the paper a result first served ("[2309.16648, ...]"). -/

-- Riemannian convexity [2309.16648, Def. 2.2].
#check TopComb.isMetricSegment_iff_isGeodesicSegment
/-- info: 'TopComb.isMetricSegment_iff_isGeodesicSegment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMetricSegment_iff_isGeodesicSegment
#check TopComb.GeodesicallyConvex.biInter
/-- info: 'TopComb.GeodesicallyConvex.biInter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeodesicallyConvex.biInter
#check TopComb.GeodesicallyConvex.inter
/-- info: 'TopComb.GeodesicallyConvex.inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeodesicallyConvex.inter
#check TopComb.geodesicallyConvex_ball_of_lt_convexityRadius
/-- info: 'TopComb.geodesicallyConvex_ball_of_lt_convexityRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.geodesicallyConvex_ball_of_lt_convexityRadius
#check TopComb.le_convexityRadius
/-- info: 'TopComb.le_convexityRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_convexityRadius
#check TopComb.geodesicallyConvex_biInter_ball
/-- info: 'TopComb.geodesicallyConvex_biInter_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.geodesicallyConvex_biInter_ball
#check TopComb.isMetricSegment_of_isGeodesicSegment
/-- info: 'TopComb.isMetricSegment_of_isGeodesicSegment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMetricSegment_of_isGeodesicSegment

-- Convex sets are contractible, good ball covers [2309.16648, Cor. 2.4].
#check TopComb.isMetricSegment_riemannianExp_smul
/-- info: 'TopComb.isMetricSegment_riemannianExp_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMetricSegment_riemannianExp_smul
#check TopComb.exists_isMetricSegment
/-- info: 'TopComb.exists_isMetricSegment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isMetricSegment
#check TopComb.IsMetricSegment.contMDiffAt
/-- info: 'TopComb.IsMetricSegment.contMDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMetricSegment.contMDiffAt
#check TopComb.eq_of_forall_riemannianExp_smul_eq
/-- info: 'TopComb.eq_of_forall_riemannianExp_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_forall_riemannianExp_smul_eq
#check TopComb.GeodesicallyConvex.contractibleSpace
/-- info: 'TopComb.GeodesicallyConvex.contractibleSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeodesicallyConvex.contractibleSpace
#check TopComb.contractibleSpace_biInter_ball
/-- info: 'TopComb.contractibleSpace_biInter_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_biInter_ball

-- Circumcenters [2309.16648, §7].
#check TopComb.exists_isCircumcenter
/-- info: 'TopComb.exists_isCircumcenter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isCircumcenter
#check TopComb.exists_finite_lt_circumradius
/-- info: 'TopComb.exists_finite_lt_circumradius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_finite_lt_circumradius
#check TopComb.le_of_forall_finite_circumradius_le
/-- info: 'TopComb.le_of_forall_finite_circumradius_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_of_forall_finite_circumradius_le
#check TopComb.exists_isCircumcenter_of_proper
/-- info: 'TopComb.exists_isCircumcenter_of_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isCircumcenter_of_proper
#check TopComb.circumradius_le_diam
/-- info: 'TopComb.circumradius_le_diam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circumradius_le_diam

-- Jung's lemma and the Euclidean Jung theorem.
#check TopComb.Jung.exists_finrank_mul_inner_le_of_zero_mem_convexHull
/-- info: 'TopComb.Jung.exists_finrank_mul_inner_le_of_zero_mem_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.exists_finrank_mul_inner_le_of_zero_mem_convexHull
#check TopComb.Jung.exists_forall_inner_pos_of_zero_notMem_convexHull
/-- info: 'TopComb.Jung.exists_forall_inner_pos_of_zero_notMem_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.exists_forall_inner_pos_of_zero_notMem_convexHull
#check TopComb.Jung.two_mul_finrank_succ_mul_sq_le_of_inner_le
/-- info: 'TopComb.Jung.two_mul_finrank_succ_mul_sq_le_of_inner_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.two_mul_finrank_succ_mul_sq_le_of_inner_le
#check TopComb.Jung.euclidean_jung
/-- info: 'TopComb.Jung.euclidean_jung' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.euclidean_jung
#check TopComb.Jung.isCircumcenter_unique
/-- info: 'TopComb.Jung.isCircumcenter_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.isCircumcenter_unique
#check TopComb.Jung.zero_mem_convexHull_sub_of_isCircumcenter
/-- info: 'TopComb.Jung.zero_mem_convexHull_sub_of_isCircumcenter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.zero_mem_convexHull_sub_of_isCircumcenter

-- Rauch comparison for the exponential map.
#check TopComb.Jung.curvatureSine_mul_norm_le_norm_mfderiv_riemannianExp
/-- info: 'TopComb.Jung.curvatureSine_mul_norm_le_norm_mfderiv_riemannianExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.curvatureSine_mul_norm_le_norm_mfderiv_riemannianExp
#check TopComb.Jung.model_le_norm_sq_mfderiv_riemannianExp
/-- info: 'TopComb.Jung.model_le_norm_sq_mfderiv_riemannianExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.model_le_norm_sq_mfderiv_riemannianExp
#check TopComb.Jung.injective_mfderiv_riemannianExp
/-- info: 'TopComb.Jung.injective_mfderiv_riemannianExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.injective_mfderiv_riemannianExp

-- Normal balls.
#check TopComb.Jung.isNormalDomain_ball_of_unique
/-- info: 'TopComb.Jung.isNormalDomain_ball_of_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.isNormalDomain_ball_of_unique
#check TopComb.Jung.isNormalDomain_ball_of_geodesicallyConvex
/-- info: 'TopComb.Jung.isNormalDomain_ball_of_geodesicallyConvex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.isNormalDomain_ball_of_geodesicallyConvex

-- First variation and the circumcenter condition.
#check TopComb.Jung.eventually_dist_riemannianExp_smul_lt
/-- info: 'TopComb.Jung.eventually_dist_riemannianExp_smul_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.eventually_dist_riemannianExp_smul_lt
#check TopComb.Jung.zero_mem_convexHull_of_isCircumcenter
/-- info: 'TopComb.Jung.zero_mem_convexHull_of_isCircumcenter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.zero_mem_convexHull_of_isCircumcenter

-- Hinge comparison.
#check TopComb.Jung.norm_sub_le_of_hinge
/-- info: 'TopComb.Jung.norm_sub_le_of_hinge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.norm_sub_le_of_hinge
#check TopComb.Jung.norm_sub_le_of_hinge_id
/-- info: 'TopComb.Jung.norm_sub_le_of_hinge_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.norm_sub_le_of_hinge_id

-- Dekster's Jung theorem [2309.16648, Thm. 7.1].
#check TopComb.Jung.dekster_jung_nonpos
/-- info: 'TopComb.Jung.dekster_jung_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.dekster_jung_nonpos
#check TopComb.Jung.dekster_jung_nonpos_sqrt
/-- info: 'TopComb.Jung.dekster_jung_nonpos_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.dekster_jung_nonpos_sqrt
#check TopComb.Jung.dekster_jung_pos
/-- info: 'TopComb.Jung.dekster_jung_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.dekster_jung_pos
