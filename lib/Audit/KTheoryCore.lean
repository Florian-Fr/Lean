import TopComb.KTheory.Pull
import TopComb.KTheory.OddMap

/-! # Axiom audit of the library: the K-ring of a compact space

Prints the main results on the K-ring `K X` built from continuous families of projections (the
retraction of near-projections, Murray–von Neumann equivalence of homotopic families, the ring
structure, pullback and homotopy invariance, the rank, and the relation `a · ([L_ℂ] − 1) = 0` on
`ℝPᵏ` given by an odd family of invertible matrices), and checks that each depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/KTheoryCore.lean`. The file imports only the modules of
the results it checks, not the root `TopComb`. -/

-- Close families of projections are homotopic (KTheory/Retract.lean).
#check @TopComb.KTheory.Proj.homotopic_of_norm_sub_le

/--
info: 'TopComb.KTheory.Proj.homotopic_of_norm_sub_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Proj.homotopic_of_norm_sub_le

-- The retraction of near-projections and its distance bound (KTheory/Retract.lean).
#check @TopComb.KTheory.Proj.norm_ofNear_sub_le

/--
info: 'TopComb.KTheory.Proj.norm_ofNear_sub_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Proj.norm_ofNear_sub_le

-- The rotation trick (KTheory/MvN.lean).
#check @TopComb.KTheory.Proj.homotopic_blockSum_zero_of_mvnEquiv

/--
info: 'TopComb.KTheory.Proj.homotopic_blockSum_zero_of_mvnEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Proj.homotopic_blockSum_zero_of_mvnEquiv

-- Homotopic families on a compact space are equivalent (KTheory/Polar.lean).
#check @TopComb.KTheory.Proj.Homotopic.mvnEquiv

/--
info: 'TopComb.KTheory.Proj.Homotopic.mvnEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Proj.Homotopic.mvnEquiv

-- Stable homotopy is Murray–von Neumann equivalence (KTheory/Polar.lean).
#check @TopComb.KTheory.Proj.stablyHomotopic_iff_mvnEquiv

/--
info: 'TopComb.KTheory.Proj.stablyHomotopic_iff_mvnEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Proj.stablyHomotopic_iff_mvnEquiv

-- The K-ring (KTheory/Basic.lean).
#check @TopComb.KTheory.K.instCommRing

/--
info: 'TopComb.KTheory.K.instCommRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.K.instCommRing

-- Equality of classes (KTheory/Basic.lean).
#check @TopComb.KTheory.Proj.toK_eq_toK_iff

/--
info: 'TopComb.KTheory.Proj.toK_eq_toK_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Proj.toK_eq_toK_iff

-- Every class is [P] - n (KTheory/Basic.lean).
#check @TopComb.KTheory.K.exists_eq_toK_sub_natCast

/--
info: 'TopComb.KTheory.K.exists_eq_toK_sub_natCast' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.K.exists_eq_toK_sub_natCast

-- Homotopy invariance of the pullback (KTheory/Pull.lean).
#check @TopComb.KTheory.pull_eq_of_homotopic

/--
info: 'TopComb.KTheory.pull_eq_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pull_eq_of_homotopic

-- The rank is constant on connected spaces (KTheory/Pull.lean).
#check @TopComb.KTheory.K.rankAt_eq_rankAt

/--
info: 'TopComb.KTheory.K.rankAt_eq_rankAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.K.rankAt_eq_rankAt

-- An odd family S^k → GL_a(ℂ) gives a · ([L_ℂ] − 1) = 0 in K(ℝP^k) (KTheory/OddMap.lean).
#check @TopComb.Adams.OddGL.natCast_mul_rpLineC_sub_one

/--
info: 'TopComb.Adams.OddGL.natCast_mul_rpLineC_sub_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.OddGL.natCast_mul_rpLineC_sub_one

-- The same for real odd families (KTheory/OddMap.lean).
#check @TopComb.Adams.OddGL.natCast_mul_rpLineC_sub_one_real

/--
info: 'TopComb.Adams.OddGL.natCast_mul_rpLineC_sub_one_real' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.OddGL.natCast_mul_rpLineC_sub_one_real
