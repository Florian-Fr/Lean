import TopComb.Circle.Arcs
import TopComb.Circle.Homology
import TopComb.GromovHausdorff.CechInterleaving
import TopComb.GromovHausdorff.ConvexHull
import TopComb.GromovHausdorff.Hausdorff
import TopComb.GromovHausdorff.FillingRadius
import TopComb.Manifold.OpenSubset
import TopComb.Manifold.FundamentalClassModTwo

/-! # Axiom audit of the library: Hausdorff and Gromov–Hausdorff distances

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/GromovHausdorff.lean` (`scripts/verify.sh` runs every
file of `Audit/`). The file imports only the modules of the results it checks, not the root
`TopComb`.

Comments cite the numbering of the paper a result first served ("[2309.16648, ...]"). -/

-- d_GH ≤ d_H for isometric embeddings [2309.16648, Thm. 5].
#check TopComb.correspondenceEGHDist_le_hausdorffEDist_range
/-- info: 'TopComb.correspondenceEGHDist_le_hausdorffEDist_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.correspondenceEGHDist_le_hausdorffEDist_range
#check TopComb.correspondenceEGHDist_le_hausdorffEDist_image
/-- info: 'TopComb.correspondenceEGHDist_le_hausdorffEDist_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.correspondenceEGHDist_le_hausdorffEDist_image
#check TopComb.correspondenceEGHDist_le_hausdorffEDist
/-- info: 'TopComb.correspondenceEGHDist_le_hausdorffEDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.correspondenceEGHDist_le_hausdorffEDist

-- Hausdorff distance of convex hulls [2309.16648, Rem. 8.1].
#check TopComb.hausdorffEDist_convexHull_le
/-- info: 'TopComb.hausdorffEDist_convexHull_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hausdorffEDist_convexHull_le
#check TopComb.infEDist_convexHull_le
/-- info: 'TopComb.infEDist_convexHull_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.infEDist_convexHull_le

-- Čech interleaving of a subset and the ambient space [2309.16648, Lem. 2.1].
#check TopComb.exists_cech_interleaving_of_edistortion_lt
/-- info: 'TopComb.exists_cech_interleaving_of_edistortion_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cech_interleaving_of_edistortion_lt
#check TopComb.exists_cech_interleaving_of_correspondenceEGHDist_lt
/-- info: 'TopComb.exists_cech_interleaving_of_correspondenceEGHDist_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cech_interleaving_of_correspondenceEGHDist_lt

-- Proper open subsets of connected manifolds have vanishing top homology [2309.16648, Lem. 2.5].
#check TopComb.not_isCompact_connectedComponent_of_isOpen_ne_univ
/-- info: 'TopComb.not_isCompact_connectedComponent_of_isOpen_ne_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isCompact_connectedComponent_of_isOpen_ne_univ
#check TopComb.isZero_singularHomology_opens_of_ne_univ
/-- info: 'TopComb.isZero_singularHomology_opens_of_ne_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_singularHomology_opens_of_ne_univ

-- Arcs of the circle [2309.16648, Lem. 4.4].
#check TopComb.AddCircle.norm_coe_le_abs
/-- info: 'TopComb.AddCircle.norm_coe_le_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AddCircle.norm_coe_le_abs
#check TopComb.AddCircle.abs_lt_of_norm_coe_lt
/-- info: 'TopComb.AddCircle.abs_lt_of_norm_coe_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AddCircle.abs_lt_of_norm_coe_lt
#check TopComb.AddCircle.exists_coe_eq_sub
/-- info: 'TopComb.AddCircle.exists_coe_eq_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AddCircle.exists_coe_eq_sub
#check TopComb.AddCircle.dist_coe_coe
/-- info: 'TopComb.AddCircle.dist_coe_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AddCircle.dist_coe_coe
#check TopComb.AddCircle.contractibleSpace_iInter_ball
/-- info: 'TopComb.AddCircle.contractibleSpace_iInter_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AddCircle.contractibleSpace_iInter_ball
#check TopComb.AddCircle.vietorisRipsComplex_eq_cechComplex
/-- info: 'TopComb.AddCircle.vietorisRipsComplex_eq_cechComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AddCircle.vietorisRipsComplex_eq_cechComplex

-- H₁ of the circle and of its proper open subsets [2309.16648, Thm. 2].
#check TopComb.AddCircle.not_isZero_singularHomology_one
/-- info: 'TopComb.AddCircle.not_isZero_singularHomology_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AddCircle.not_isZero_singularHomology_one
#check TopComb.AddCircle.isZero_singularHomology_one_of_isOpen_ne_univ
/-- info: 'TopComb.AddCircle.isZero_singularHomology_one_of_isOpen_ne_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AddCircle.isZero_singularHomology_one_of_isOpen_ne_univ

-- Mod-2 fundamental class [2309.16648, Sec. 2, eq. (2)].
#check TopComb.exists_ne_zero_singularHomology_zmod_two
/-- info: 'TopComb.exists_ne_zero_singularHomology_zmod_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_ne_zero_singularHomology_zmod_two
#check TopComb.singularHomologyZModTwoEquiv
/-- info: 'TopComb.singularHomologyZModTwoEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularHomologyZModTwoEquiv
#check TopComb.not_isZero_singularHomology_zmod_two
/-- info: 'TopComb.not_isZero_singularHomology_zmod_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isZero_singularHomology_zmod_two

-- Kuratowski embedding and Gromov's filling radius [2309.16648, Sec. 6].
#check TopComb.isometry_kuratowskiLinfty
/-- info: 'TopComb.isometry_kuratowskiLinfty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isometry_kuratowskiLinfty
#check TopComb.fillingRadius
/-- info: 'TopComb.fillingRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fillingRadius
#check TopComb.injective_of_lt_fillingRadius
/-- info: 'TopComb.injective_of_lt_fillingRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_of_lt_fillingRadius
#check TopComb.exists_dist_kuratowskiLinfty_lt
/-- info: 'TopComb.exists_dist_kuratowskiLinfty_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_dist_kuratowskiLinfty_lt
