import TopComb.Riemannian.FlatTorus

/-! # Axiom audit of the library: the flat torus

Prints the main results of `TopComb/Riemannian/FlatTorus.lean` (the flat torus `Tⁿ` as a closed
Riemannian manifold, its distance, its convexity radius and its curvature) and checks that each of
them depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/FlatTorus.lean` (`scripts/verify.sh` runs every file
of `Audit/`). The file imports only the module of the results it checks, not the root `TopComb`.

Comments cite the numbering of the paper a result first served ("[2309.16648, ...]"). -/

-- The flat torus is a compact Riemannian manifold [2309.16648, Ex. 7.5].
#check TopComb.FlatTorus.instCompactSpace
/-- info: 'TopComb.FlatTorus.instCompactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatTorus.instCompactSpace
#check TopComb.FlatTorus.instIsRiemannianManifold
/-- info: 'TopComb.FlatTorus.instIsRiemannianManifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatTorus.instIsRiemannianManifold
#check TopComb.FlatTorus.isLocalRiemannianIsometry_mk
/-- info: 'TopComb.FlatTorus.isLocalRiemannianIsometry_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatTorus.isLocalRiemannianIsometry_mk

-- Its distance [2309.16648, Ex. 7.5].
#check TopComb.FlatTorus.dist_mk_mk
/-- info: 'TopComb.FlatTorus.dist_mk_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatTorus.dist_mk_mk
#check TopComb.FlatTorus.exists_mk_add_eq
/-- info: 'TopComb.FlatTorus.exists_mk_add_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatTorus.exists_mk_add_eq
#check TopComb.FlatTorus.dist_mk_eq
/-- info: 'TopComb.FlatTorus.dist_mk_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatTorus.dist_mk_eq
#check TopComb.FlatTorus.isMetricSegment_mk
/-- info: 'TopComb.FlatTorus.isMetricSegment_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatTorus.isMetricSegment_mk
#check TopComb.FlatTorus.eq_of_isMetricSegment
/-- info: 'TopComb.FlatTorus.eq_of_isMetricSegment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatTorus.eq_of_isMetricSegment

-- Its convexity radius [2309.16648, Ex. 7.5].
#check TopComb.FlatTorus.geodesicallyConvex_ball
/-- info: 'TopComb.FlatTorus.geodesicallyConvex_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatTorus.geodesicallyConvex_ball
#check TopComb.FlatTorus.convexityRadius_eq
/-- info: 'TopComb.FlatTorus.convexityRadius_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatTorus.convexityRadius_eq

-- Its curvature [2309.16648, Ex. 7.5].
#check TopComb.FlatTorus.sectionalCurvature_eq_zero
/-- info: 'TopComb.FlatTorus.sectionalCurvature_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatTorus.sectionalCurvature_eq_zero
#check TopComb.FlatTorus.sectionalCurvatureLE_zero
/-- info: 'TopComb.FlatTorus.sectionalCurvatureLE_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatTorus.sectionalCurvatureLE_zero
