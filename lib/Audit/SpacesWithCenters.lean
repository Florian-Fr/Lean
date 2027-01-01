import TopComb.SpacesWithCenters.BranchPoint
import TopComb.SpacesWithCenters.EuclideanReconstruction
import TopComb.SpacesWithCenters.Examples
import TopComb.SpacesWithCenters.Finiteness
import TopComb.SpacesWithCenters.Paths
import TopComb.SpacesWithCenters.Snowflakes

/-! The numbered results of R. Komendarczyk, *Homotopy stability and Vietoris–Rips reconstruction
for spaces with centers*, arXiv:2612.46767: public statements and their transitive axioms. No
statement has a cited theorem as a hypothesis. -/

#check TopComb.SpacesWithCenters.half_le_of_dist_lt
/--
info: 'TopComb.SpacesWithCenters.half_le_of_dist_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.half_le_of_dist_lt

#check TopComb.SpacesWithCenters.CenterMap.diam_insert_center
/--
info: 'TopComb.SpacesWithCenters.CenterMap.diam_insert_center' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.CenterMap.diam_insert_center

#check TopComb.SpacesWithCenters.HasCenters.mono
/--
info: 'TopComb.SpacesWithCenters.HasCenters.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.mono

#check TopComb.SpacesWithCenters.HasCenters.snowflaking
/--
info: 'TopComb.SpacesWithCenters.HasCenters.snowflaking' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.snowflaking

#check TopComb.SpacesWithCenters.HasCenters.exists_path
/--
info: 'TopComb.SpacesWithCenters.HasCenters.exists_path' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.exists_path

#check TopComb.SpacesWithCenters.HasCenters.exists_extension
/--
info: 'TopComb.SpacesWithCenters.HasCenters.exists_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.exists_extension

#check TopComb.SpacesWithCenters.realizationMap_homotopic_of_barycentricSubdivision
/--
info: 'TopComb.SpacesWithCenters.realizationMap_homotopic_of_barycentricSubdivision'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.realizationMap_homotopic_of_barycentricSubdivision

#check TopComb.SpacesWithCenters.HasCenters.isHomotopyEquiv_ripsInclusion
/--
info: 'TopComb.SpacesWithCenters.HasCenters.isHomotopyEquiv_ripsInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.isHomotopyEquiv_ripsInclusion

#check TopComb.SpacesWithCenters.HasCenters.exists_continuous_approximation
/--
info: 'TopComb.SpacesWithCenters.HasCenters.exists_continuous_approximation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.exists_continuous_approximation

#check TopComb.SpacesWithCenters.HasCenters.exists_homotopy_of_dist_le
/--
info: 'TopComb.SpacesWithCenters.HasCenters.exists_homotopy_of_dist_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.exists_homotopy_of_dist_le

#check TopComb.SpacesWithCenters.HasCenters.homotopic_of_dist_le
/--
info: 'TopComb.SpacesWithCenters.HasCenters.homotopic_of_dist_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.homotopic_of_dist_le

#check TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_ripsComplex_self
/--
info: 'TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_ripsComplex_self'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_ripsComplex_self

#check TopComb.SpacesWithCenters.HasCenters.hasRipsModelBelow
/--
info: 'TopComb.SpacesWithCenters.HasCenters.hasRipsModelBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.hasRipsModelBelow

#check TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_correspondence
/--
info: 'TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_correspondence'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_correspondence

#check TopComb.SpacesWithCenters.areClose_of_ghDist_lt
/--
info: 'TopComb.SpacesWithCenters.areClose_of_ghDist_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.areClose_of_ghDist_lt

#check TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose
/--
info: 'TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose

#check TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose_of_lt
/--
info: 'TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose_of_lt'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose_of_lt

#check TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_ghDist_lt
/--
info: 'TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_ghDist_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_ghDist_lt

#check TopComb.SpacesWithCenters.mem_ripsComplex_snowflaking
/--
info: 'TopComb.SpacesWithCenters.mem_ripsComplex_snowflaking' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.mem_ripsComplex_snowflaking

#check TopComb.SpacesWithCenters.HasRipsModelBelow.snowflaking
/--
info: 'TopComb.SpacesWithCenters.HasRipsModelBelow.snowflaking' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasRipsModelBelow.snowflaking

#check TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose_snowflaking
/--
info: 'TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose_snowflaking'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose_snowflaking

#check TopComb.SpacesWithCenters.exists_finite_representatives
/--
info: 'TopComb.SpacesWithCenters.exists_finite_representatives' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.exists_finite_representatives

#check TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_subset
/--
info: 'TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_subset

#check TopComb.SpacesWithCenters.HasCenters.exists_finite_ripsComplex
/--
info: 'TopComb.SpacesWithCenters.HasCenters.exists_finite_ripsComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.exists_finite_ripsComplex

#check TopComb.SpacesWithCenters.isGeodesicSubspace_of_isCompact
/--
info: 'TopComb.SpacesWithCenters.isGeodesicSubspace_of_isCompact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.isGeodesicSubspace_of_isCompact

#check TopComb.SpacesWithCenters.edist_le_epsPathEDist
/--
info: 'TopComb.SpacesWithCenters.edist_le_epsPathEDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.edist_le_epsPathEDist

#check TopComb.SpacesWithCenters.epsPathEDist_eq_of_dist_lt
/--
info: 'TopComb.SpacesWithCenters.epsPathEDist_eq_of_dist_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.epsPathEDist_eq_of_dist_lt

#check TopComb.SpacesWithCenters.EpsPathSpace.homeomorph
/--
info: 'TopComb.SpacesWithCenters.EpsPathSpace.homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.EpsPathSpace.homeomorph

#check TopComb.SpacesWithCenters.epsPathEDist_le_lengthEDist
/--
info: 'TopComb.SpacesWithCenters.epsPathEDist_le_lengthEDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.epsPathEDist_le_lengthEDist

#check TopComb.SpacesWithCenters.largestShortcut_mono
/--
info: 'TopComb.SpacesWithCenters.largestShortcut_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.largestShortcut_mono

#check TopComb.SpacesWithCenters.tendsto_largestShortcut
/--
info: 'TopComb.SpacesWithCenters.tendsto_largestShortcut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.tendsto_largestShortcut

#check TopComb.SpacesWithCenters.lengthEDist_le_epsPathEDist
/--
info: 'TopComb.SpacesWithCenters.lengthEDist_le_epsPathEDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.lengthEDist_le_epsPathEDist

#check TopComb.SpacesWithCenters.largestShortcut_le_max
/--
info: 'TopComb.SpacesWithCenters.largestShortcut_le_max' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.largestShortcut_le_max

#check TopComb.SpacesWithCenters.largeScaleDistortion_le_div
/--
info: 'TopComb.SpacesWithCenters.largeScaleDistortion_le_div' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.largeScaleDistortion_le_div

#check TopComb.SpacesWithCenters.largestShortcut_branchPoint_le
/--
info: 'TopComb.SpacesWithCenters.largestShortcut_branchPoint_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.largestShortcut_branchPoint_le

#check TopComb.SpacesWithCenters.LengthSubspace.completeSpace
/--
info: 'TopComb.SpacesWithCenters.LengthSubspace.completeSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.LengthSubspace.completeSpace

#check TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_epsPathSpace
/--
info: 'TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_epsPathSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_epsPathSpace

#check TopComb.SpacesWithCenters.HasCenters.isEuclideanModel
/--
info: 'TopComb.SpacesWithCenters.HasCenters.isEuclideanModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.isEuclideanModel

#check TopComb.SpacesWithCenters.HasCenters.dist_le_of_mem_nearCorrespondence
/--
info: 'TopComb.SpacesWithCenters.HasCenters.dist_le_of_mem_nearCorrespondence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.dist_le_of_mem_nearCorrespondence

#check TopComb.SpacesWithCenters.IsEuclideanModel.nonempty_homotopyEquiv_subspace
/--
info: 'TopComb.SpacesWithCenters.IsEuclideanModel.nonempty_homotopyEquiv_subspace'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.IsEuclideanModel.nonempty_homotopyEquiv_subspace

#check TopComb.SpacesWithCenters.HasCenters.isEuclideanModel_half
/--
info: 'TopComb.SpacesWithCenters.HasCenters.isEuclideanModel_half' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.isEuclideanModel_half

#check TopComb.SpacesWithCenters.HasCenters.isEuclideanModel_threeQuarters
/--
info: 'TopComb.SpacesWithCenters.HasCenters.isEuclideanModel_threeQuarters' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.isEuclideanModel_threeQuarters

#check TopComb.SpacesWithCenters.HasCenters.isEuclideanModel_threeQuarters_of_le
/--
info: 'TopComb.SpacesWithCenters.HasCenters.isEuclideanModel_threeQuarters_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.isEuclideanModel_threeQuarters_of_le

#check TopComb.SpacesWithCenters.HasCenters.isEuclideanModel_and_nonempty_homotopyEquiv
/--
info: 'TopComb.SpacesWithCenters.HasCenters.isEuclideanModel_and_nonempty_homotopyEquiv'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.isEuclideanModel_and_nonempty_homotopyEquiv

#check TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_hausdorffEDist_lt_half
/--
info: 'TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_hausdorffEDist_lt_half'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_hausdorffEDist_lt_half

#check
  TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_hausdorffEDist_lt_threeQuarters
/--
info:
  'TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_hausdorffEDist_lt_threeQuarters'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_hausdorffEDist_lt_threeQuarters

#check TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose_half
/--
info: 'TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose_half'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose_half

#check TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_ghDist_lt_half
/--
info: 'TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_ghDist_lt_half'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_ghDist_lt_half

#check TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose_threeQuarters
/--
info: 'TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose_threeQuarters'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose_threeQuarters

#check TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_ghDist_lt_threeQuarters
/--
info: 'TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_ghDist_lt_threeQuarters'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_ghDist_lt_threeQuarters

#check TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose_one_div_sqrt_two
/--
info: 'TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose_one_div_sqrt_two'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose_one_div_sqrt_two

#check TopComb.SpacesWithCenters.HasCenters.abs_constant_one_div_sqrt_two_sub_le
/--
info: 'TopComb.SpacesWithCenters.HasCenters.abs_constant_one_div_sqrt_two_sub_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.abs_constant_one_div_sqrt_two_sub_le

#check TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_subset_half
/--
info: 'TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_subset_half'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_subset_half

#check TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_subset_threeQuarters
/--
info: 'TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_subset_threeQuarters'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_subset_threeQuarters

#check TopComb.SpacesWithCenters.isCorrespondence_nearCorrespondence
/--
info: 'TopComb.SpacesWithCenters.isCorrespondence_nearCorrespondence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpacesWithCenters.isCorrespondence_nearCorrespondence
