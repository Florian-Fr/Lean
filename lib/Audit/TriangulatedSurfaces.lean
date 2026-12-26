module

import TopComb.TriangulatedSurfaces.Overview

/-! Triangulated surfaces: classification, numbers of faces, colourings, examples. -/

#check TopComb.TriangulatedSurfaces.isCycleComplex_iff
/--
info: 'TopComb.TriangulatedSurfaces.isCycleComplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.isCycleComplex_iff

#check TopComb.TriangulatedSurfaces.isTriangulatedSurface_iff
/--
info: 'TopComb.TriangulatedSurfaces.isTriangulatedSurface_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.isTriangulatedSurface_iff

#check TopComb.TriangulatedSurfaces.isTriangulatedSurface_and_isConnectedComplex_iff
/--
info: 'TopComb.TriangulatedSurfaces.isTriangulatedSurface_and_isConnectedComplex_iff'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.isTriangulatedSurface_and_isConnectedComplex_iff

#check TopComb.TriangulatedSurfaces.IsTriangulatedSurface.nonempty_chartedSpace
/--
info: 'TopComb.TriangulatedSurfaces.IsTriangulatedSurface.nonempty_chartedSpace'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.IsTriangulatedSurface.nonempty_chartedSpace

#check TopComb.TriangulatedSurfaces.IsTriangulatedSurface.isManifoldWithBoundaryOfDim
/--
info: 'TopComb.TriangulatedSurfaces.IsTriangulatedSurface.isManifoldWithBoundaryOfDim'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.IsTriangulatedSurface.isManifoldWithBoundaryOfDim

#check TopComb.TriangulatedSurfaces.IsTriangulatedSurface.isOrientable_iff_exists_cycle
/--
info: 'TopComb.TriangulatedSurfaces.IsTriangulatedSurface.isOrientable_iff_exists_cycle'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.IsTriangulatedSurface.isOrientable_iff_exists_cycle

#check TopComb.TriangulatedSurfaces.IsTriangulatedSurface.isOrientable_iff_nontrivial_redHom
/--
info: 'TopComb.TriangulatedSurfaces.IsTriangulatedSurface.isOrientable_iff_nontrivial_redHom'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.IsTriangulatedSurface.isOrientable_iff_nontrivial_redHom

#check TopComb.TriangulatedSurfaces.IsTriangulatedSurface.two_mul_faceCount_one
/--
info: 'TopComb.TriangulatedSurfaces.IsTriangulatedSurface.two_mul_faceCount_one'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.IsTriangulatedSurface.two_mul_faceCount_one

#check TopComb.TriangulatedSurfaces.IsTriangulatedSurface.faceCount_one_eq
/--
info: 'TopComb.TriangulatedSurfaces.IsTriangulatedSurface.faceCount_one_eq'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.IsTriangulatedSurface.faceCount_one_eq

#check TopComb.TriangulatedSurfaces.IsTriangulatedSurface.faceCount_two_eq
/--
info: 'TopComb.TriangulatedSurfaces.IsTriangulatedSurface.faceCount_two_eq'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.IsTriangulatedSurface.faceCount_two_eq

#check TopComb.TriangulatedSurfaces.IsTriangulatedSurface.neg_six_mul_eulerChar_le
/--
info: 'TopComb.TriangulatedSurfaces.IsTriangulatedSurface.neg_six_mul_eulerChar_le'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.IsTriangulatedSurface.neg_six_mul_eulerChar_le

#check TopComb.TriangulatedSurfaces.IsTriangulatedSurface.neighborly_iff
/--
info: 'TopComb.TriangulatedSurfaces.IsTriangulatedSurface.neighborly_iff'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.IsTriangulatedSurface.neighborly_iff

#check TopComb.TriangulatedSurfaces.IsTriangulatedSurface.heawood_le
/--
info: 'TopComb.TriangulatedSurfaces.IsTriangulatedSurface.heawood_le'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.IsTriangulatedSurface.heawood_le

#check TopComb.TriangulatedSurfaces.IsSurfaceWord.exists_wordEquiv
/--
info: 'TopComb.TriangulatedSurfaces.IsSurfaceWord.exists_wordEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.IsSurfaceWord.exists_wordEquiv

#check TopComb.TriangulatedSurfaces.nonempty_fundamentalGroup_orientable
/--
info: 'TopComb.TriangulatedSurfaces.nonempty_fundamentalGroup_orientable'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.nonempty_fundamentalGroup_orientable

#check TopComb.TriangulatedSurfaces.nonempty_fundamentalGroup_nonorientable
/--
info: 'TopComb.TriangulatedSurfaces.nonempty_fundamentalGroup_nonorientable'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.nonempty_fundamentalGroup_nonorientable

#check TopComb.TriangulatedSurfaces.SurfaceType.eulerChar_word
/--
info: 'TopComb.TriangulatedSurfaces.SurfaceType.eulerChar_word' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.SurfaceType.eulerChar_word

#check TopComb.TriangulatedSurfaces.SurfaceType.eq_of_homeomorph
/--
info: 'TopComb.TriangulatedSurfaces.SurfaceType.eq_of_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.SurfaceType.eq_of_homeomorph

#check TopComb.TriangulatedSurfaces.existsUnique_surfaceType
/--
info: 'TopComb.TriangulatedSurfaces.existsUnique_surfaceType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.existsUnique_surfaceType

#check TopComb.TriangulatedSurfaces.IsTriangulatedSurface.existsUnique_surfaceType
/--
info: 'TopComb.TriangulatedSurfaces.IsTriangulatedSurface.existsUnique_surfaceType'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.IsTriangulatedSurface.existsUnique_surfaceType

#check TopComb.TriangulatedSurfaces.IsTriangulatedSurface.eulerChar_surfaceType
/--
info: 'TopComb.TriangulatedSurfaces.IsTriangulatedSurface.eulerChar_surfaceType'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.IsTriangulatedSurface.eulerChar_surfaceType

#check TopComb.TriangulatedSurfaces.IsTriangulatedSurface.isOrientable_iff_surfaceType
/--
info: 'TopComb.TriangulatedSurfaces.IsTriangulatedSurface.isOrientable_iff_surfaceType'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.IsTriangulatedSurface.isOrientable_iff_surfaceType

#check TopComb.TriangulatedSurfaces.IsTriangulatedSurface.nonempty_homeomorph_iff
/--
info: 'TopComb.TriangulatedSurfaces.IsTriangulatedSurface.nonempty_homeomorph_iff'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.IsTriangulatedSurface.nonempty_homeomorph_iff

#check TopComb.TriangulatedSurfaces.IsTriangulatedSurface.nonempty_homeomorph_sphere_iff
/--
info: 'TopComb.TriangulatedSurfaces.IsTriangulatedSurface.nonempty_homeomorph_sphere_iff'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.IsTriangulatedSurface.nonempty_homeomorph_sphere_iff

#check TopComb.TriangulatedSurfaces.IsTriangulatedSurface.even_eulerChar
/--
info: 'TopComb.TriangulatedSurfaces.IsTriangulatedSurface.even_eulerChar'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.IsTriangulatedSurface.even_eulerChar

#check TopComb.TriangulatedSurfaces.IsTriangulatedSurface.ncard_add_eulerChar_le
/--
info: 'TopComb.TriangulatedSurfaces.IsTriangulatedSurface.ncard_add_eulerChar_le'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.IsTriangulatedSurface.ncard_add_eulerChar_le

#check TopComb.TriangulatedSurfaces.IsTriangulatedSurface.three_mul_card_region_le
/--
info: 'TopComb.TriangulatedSurfaces.IsTriangulatedSurface.three_mul_card_region_le'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.IsTriangulatedSurface.three_mul_card_region_le

#check TopComb.TriangulatedSurfaces.IsTriangulatedSurface.ncard_le
/--
info: 'TopComb.TriangulatedSurfaces.IsTriangulatedSurface.ncard_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.IsTriangulatedSurface.ncard_le

#check TopComb.TriangulatedSurfaces.colorable_of_forall_exists_degree
/--
info: 'TopComb.TriangulatedSurfaces.colorable_of_forall_exists_degree'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.colorable_of_forall_exists_degree

#check TopComb.TriangulatedSurfaces.IsTriangulatedSurface.colorable
/--
info: 'TopComb.TriangulatedSurfaces.IsTriangulatedSurface.colorable'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.IsTriangulatedSurface.colorable

#check TopComb.TriangulatedSurfaces.nonempty_tetrahedronBoundary_homeomorph_sphere
/--
info: 'TopComb.TriangulatedSurfaces.nonempty_tetrahedronBoundary_homeomorph_sphere'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.nonempty_tetrahedronBoundary_homeomorph_sphere

#check TopComb.TriangulatedSurfaces.isTriangulatedSurface_projectivePlaneSix
/--
info: 'TopComb.TriangulatedSurfaces.isTriangulatedSurface_projectivePlaneSix'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.isTriangulatedSurface_projectivePlaneSix

#check TopComb.TriangulatedSurfaces.isNeighborly_projectivePlaneSix
/--
info: 'TopComb.TriangulatedSurfaces.isNeighborly_projectivePlaneSix'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.isNeighborly_projectivePlaneSix

#check TopComb.TriangulatedSurfaces.not_isOrientable_projectivePlaneSix
/--
info: 'TopComb.TriangulatedSurfaces.not_isOrientable_projectivePlaneSix'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.not_isOrientable_projectivePlaneSix

#check TopComb.TriangulatedSurfaces.nonempty_projectivePlaneSix_homeomorph
/--
info: 'TopComb.TriangulatedSurfaces.nonempty_projectivePlaneSix_homeomorph'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.nonempty_projectivePlaneSix_homeomorph

#check TopComb.TriangulatedSurfaces.isTriangulatedSurface_torusSeven
/--
info: 'TopComb.TriangulatedSurfaces.isTriangulatedSurface_torusSeven'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.isTriangulatedSurface_torusSeven

#check TopComb.TriangulatedSurfaces.isNeighborly_torusSeven
/--
info: 'TopComb.TriangulatedSurfaces.isNeighborly_torusSeven' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.isNeighborly_torusSeven

#check TopComb.TriangulatedSurfaces.isOrientable_torusSeven
/--
info: 'TopComb.TriangulatedSurfaces.isOrientable_torusSeven' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.isOrientable_torusSeven

#check TopComb.TriangulatedSurfaces.nonempty_torusSeven_homeomorph
/--
info: 'TopComb.TriangulatedSurfaces.nonempty_torusSeven_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.nonempty_torusSeven_homeomorph

#check TopComb.TriangulatedSurfaces.nonempty_torus_homeomorph
/--
info: 'TopComb.TriangulatedSurfaces.nonempty_torus_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.nonempty_torus_homeomorph

#check TopComb.TriangulatedSurfaces.nonempty_torusSeven_homeomorph_torus
/--
info: 'TopComb.TriangulatedSurfaces.nonempty_torusSeven_homeomorph_torus'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.nonempty_torusSeven_homeomorph_torus

#check TopComb.TriangulatedSurfaces.nonempty_realProjectiveSpace_homeomorph
/--
info: 'TopComb.TriangulatedSurfaces.nonempty_realProjectiveSpace_homeomorph'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TriangulatedSurfaces.nonempty_realProjectiveSpace_homeomorph
