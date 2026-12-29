import TopComb.GromovHausdorff.BorsukNumber
import TopComb.GromovHausdorff.DiametricalLusternikSchnirelmann

/-! # Axiom audit of the library: Gromov–Hausdorff distances and Borsuk numbers

Source: A. O. Ivanov, A. A. Tuzhilin, *Calculating Gromov-Hausdorff Distance by means of Borsuk
Number*, arXiv:2203.04030. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/GromovHausdorffBorsukNumber.lean`. The file imports only the modules of
the results it checks, not the root `TopComb`. -/

-- Theorem 3.1: partitions into `m` parts of smaller diameter and distances to simplexes.
#check TopComb.hasSmallerPartition_iff_two_mul_correspondenceEGHDist_lt

/-- info: 'TopComb.hasSmallerPartition_iff_two_mul_correspondenceEGHDist_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasSmallerPartition_iff_two_mul_correspondenceEGHDist_lt

-- Theorem 3.1, second part: the distance if there is no such partition.
#check TopComb.two_mul_correspondenceEGHDist_simplex_eq_diam

/-- info: 'TopComb.two_mul_correspondenceEGHDist_simplex_eq_diam' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_mul_correspondenceEGHDist_simplex_eq_diam

-- Section 3: the Borsuk number is attained, and it describes all numbers of parts.
#check TopComb.hasSmallerPartition_iff_borsukCardinal_le

/-- info: 'TopComb.hasSmallerPartition_iff_borsukCardinal_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasSmallerPartition_iff_borsukCardinal_le

-- Section 3: the Borsuk number is at most the number of points.
#check TopComb.borsukCardinal_le_mk

/-- info: 'TopComb.borsukCardinal_le_mk' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borsukCardinal_le_mk

-- Comparison with the natural number `BorsukPartition.borsukNumber`.
#check TopComb.borsukNumber_univ

/-- info: 'TopComb.borsukNumber_univ' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borsukNumber_univ

-- Theorem 4.1: the distance to a space with a large Borsuk number.
#check TopComb.two_mul_correspondenceEGHDist_eq_diam_of_card_lt_borsukCardinal

/-- info: 'TopComb.two_mul_correspondenceEGHDist_eq_diam_of_card_lt_borsukCardinal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_mul_correspondenceEGHDist_eq_diam_of_card_lt_borsukCardinal

-- Theorem 4.1 for compact spaces and Mathlib's distance.
#check TopComb.two_mul_ghDist_eq_diam_of_card_lt_borsukCardinal

/-- info: 'TopComb.two_mul_ghDist_eq_diam_of_card_lt_borsukCardinal' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_mul_ghDist_eq_diam_of_card_lt_borsukCardinal

-- Section 4: the Borsuk number of a simplex.
#check TopComb.IsMetricSimplex.borsukCardinal_eq

/-- info: 'TopComb.IsMetricSimplex.borsukCardinal_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMetricSimplex.borsukCardinal_eq

-- Simplexes exist for every cardinality and every positive distance.
#check TopComb.exists_isMetricSimplex

/-- info: 'TopComb.exists_isMetricSimplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isMetricSimplex

-- Corollary 4.2: the distance to a simplex with more points.
#check TopComb.two_mul_correspondenceEGHDist_eq_of_card_lt_simplex

/-- info: 'TopComb.two_mul_correspondenceEGHDist_eq_of_card_lt_simplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_mul_correspondenceEGHDist_eq_of_card_lt_simplex

-- Section 4: diametrical maps with the Borsuk–Ulam property.
#check TopComb.isDiametricalLS_add_one_of_borsukUlam

/-- info: 'TopComb.isDiametricalLS_add_one_of_borsukUlam' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isDiametricalLS_add_one_of_borsukUlam

-- Section 4: the Borsuk number of a diametrical Lusternik–Schnirelmann space.
#check TopComb.IsDiametricalLS.lt_borsukCardinal

/-- info: 'TopComb.IsDiametricalLS.lt_borsukCardinal' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiametricalLS.lt_borsukCardinal

-- Corollary 4.4: distances to diametrical Lusternik–Schnirelmann spaces.
#check TopComb.IsDiametricalLS.two_mul_correspondenceEGHDist_eq_diam

/-- info: 'TopComb.IsDiametricalLS.two_mul_correspondenceEGHDist_eq_diam' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDiametricalLS.two_mul_correspondenceEGHDist_eq_diam

-- Spheres are diametrical Lusternik–Schnirelmann spaces.
#check TopComb.isDiametricalLS_scaledSpace_geoSphere

/-- info: 'TopComb.isDiametricalLS_scaledSpace_geoSphere' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isDiametricalLS_scaledSpace_geoSphere

-- Corollary 4.5: the distance of a finite space to a sphere.
#check TopComb.correspondenceEGHDist_scaledSpace_geoSphere

/-- info: 'TopComb.correspondenceEGHDist_scaledSpace_geoSphere' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.correspondenceEGHDist_scaledSpace_geoSphere

-- Corollary 4.5 for Mathlib's distance.
#check TopComb.ghDist_scaledSpace_geoSphere

/-- info: 'TopComb.ghDist_scaledSpace_geoSphere' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ghDist_scaledSpace_geoSphere

-- The scaled angular metric is the intrinsic metric of the sphere of radius `R`.
#check TopComb.exists_isometryEquiv_intrinsicSpace_sphere

/-- info: 'TopComb.exists_isometryEquiv_intrinsicSpace_sphere' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isometryEquiv_intrinsicSpace_sphere

-- Corollary 4.6: the distance derived from the distance to one simplex.
#check TopComb.two_mul_correspondenceEGHDist_eq_diam_of_simplex

/-- info: 'TopComb.two_mul_correspondenceEGHDist_eq_diam_of_simplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_mul_correspondenceEGHDist_eq_diam_of_simplex
