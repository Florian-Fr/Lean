module

import TopComb.AdditiveInvariant.ProjectiveInjectivity.ConeExtension
import TopComb.AdditiveInvariant.ProjectiveInjectivity.FreeClass
import TopComb.AdditiveInvariant.ProjectiveInjectivity.Injectivity
import TopComb.AdditiveInvariant.ProjectiveInjectivity.WedgeClasses

/-!
# Axiom audit: the universal additive invariant of free `G`-complexes and `K₀(ℤ[G])`

Declarations of `TopComb/AdditiveInvariant/ProjectiveInjectivity`.
Every guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

/-! ### `ConeExtension` -/

/--
info: 'TopComb.projective_cycles_of_exactAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.projective_cycles_of_exactAt

/--
info: 'TopComb.projective_homology_of_exactAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.projective_homology_of_exactAt

/--
info: 'TopComb.PointedGSpace.exists_cone_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exists_cone_triangle

/--
info: 'TopComb.PointedGSpace.exists_reducedHomology_cone_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exists_reducedHomology_cone_exact

/--
info: 'TopComb.PointedGSpace.nonempty_reducedHomology_susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.nonempty_reducedHomology_susp

/--
info: 'TopComb.PointedGSpace.exists_projective_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exists_projective_complex

/--
info: 'TopComb.PointedGSpace.subsingleton_reducedHomology_of_dim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.subsingleton_reducedHomology_of_dim

/--
info: 'TopComb.PointedGSpace.projective_reducedHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.projective_reducedHomology

/-! ### `FreeClass` -/

/--
info: 'TopComb.PointedGSpace.coneComplex_skeletonLT_succ_eq_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.coneComplex_skeletonLT_succ_eq_univ

/--
info: 'TopComb.PointedGSpace.subsingleton_homotopyGroup_of_reducedHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.subsingleton_homotopyGroup_of_reducedHomology

/--
info: 'TopComb.PointedGSpace.homotopyEquivalent_point_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.homotopyEquivalent_point_of_free

/--
info: 'TopComb.freeClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeClass

/--
info: 'TopComb.exists_freeClass_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_freeClass_cone

/--
info: 'TopComb.freeClass_susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeClass_susp

/--
info: 'TopComb.exists_freeClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_freeClass_eq

/--
info: 'TopComb.freeClass_eq_zero_of_acyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeClass_eq_zero_of_acyclic

/-! ### `WedgeClasses` -/

/--
info: 'TopComb.exists_freeClass_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_freeClass_extension

/--
info: 'TopComb.freeClass_eq_wedgeClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeClass_eq_wedgeClass

/--
info: 'TopComb.wedgeClass_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wedgeClass_succ

/--
info: 'TopComb.wedgeClass_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wedgeClass_add

/--
info: 'TopComb.wedgeClass_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wedgeClass_mem

/--
info: 'TopComb.freeClass_mem_of_stablyFree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeClass_mem_of_stablyFree

/-! ### `Injectivity` -/

/--
info: 'TopComb.exists_stablyFree_of_eq_zsmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_stablyFree_of_eq_zsmul

/--
info: 'TopComb.exists_freeClass_attach' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_freeClass_attach

/--
info: 'TopComb.exists_freeClass_concentrated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_freeClass_concentrated

/--
info: 'TopComb.toProjectiveClassGroup_wedgeClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toProjectiveClassGroup_wedgeClass

/--
info: 'TopComb.ConeGroup.injective_toProjectiveClassGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.injective_toProjectiveClassGroup

/--
info: 'TopComb.ConeGroup.projectiveClassEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.projectiveClassEquiv

/--
info: 'TopComb.ConeGroup.projectiveClassEquiv_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.projectiveClassEquiv_univ

/--
info: 'TopComb.ConeGroup.projectiveClassEquiv_symm_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.projectiveClassEquiv_symm_of

/--
info: 'TopComb.ConeGroup.univ_eq_iff_projectiveClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConeGroup.univ_eq_iff_projectiveClass_eq
