import TopComb.QuasitoricManifolds.Lifting.BuchstaberSeparation

/-!
# Audit: polytopal spheres with different Buchstaber numbers

The statements and axioms of the main results for arXiv:2610.07631.
-/

/-! ### Lemma 2.1 -/

#check TopComb.QuasitoricManifolds.not_exists_mixed_families

/--
info: 'TopComb.QuasitoricManifolds.not_exists_mixed_families'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.not_exists_mixed_families

/-! ### Remark 2.2 -/

#check TopComb.QuasitoricManifolds.not_isCharacteristic_universalComplex

/--
info: 'TopComb.QuasitoricManifolds.not_isCharacteristic_universalComplex'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.not_isCharacteristic_universalComplex

/-! ### Lemma 2.3 -/

#check TopComb.QuasitoricManifolds.not_exists_det_ne_zero_of_alternatingBases

/--
info: 'TopComb.QuasitoricManifolds.not_exists_det_ne_zero_of_alternatingBases'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.not_exists_det_ne_zero_of_alternatingBases

#check TopComb.QuasitoricManifolds.alternatingBases_nonempty

/--
info: 'TopComb.QuasitoricManifolds.alternatingBases_nonempty'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.alternatingBases_nonempty

/-! ### Lemma 2.4 -/

#check TopComb.Matrix.IsKernelBasis.det_ne_zero_iff

/--
info: 'TopComb.Matrix.IsKernelBasis.det_ne_zero_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Matrix.IsKernelBasis.det_ne_zero_iff

#check TopComb.Matrix.exists_isKernelBasis

/--
info: 'TopComb.Matrix.exists_isKernelBasis'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Matrix.exists_isKernelBasis

/-! ### Lemma 2.5 -/

#check TopComb.QuasitoricManifolds.exists_relative_subdivision

/--
info: 'TopComb.QuasitoricManifolds.exists_relative_subdivision'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.exists_relative_subdivision

/-! ### The theorem of Ewald and Shephard on stellar subdivisions -/

#check TopComb.IsPolytopal.stellarSubdivision

/--
info: 'TopComb.IsPolytopal.stellarSubdivision'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPolytopal.stellarSubdivision

/-! ### Lemma 3.1 -/

#check TopComb.Polytope.compl_mem_cyclicBoundary_of_alternating

/--
info: 'TopComb.Polytope.compl_mem_cyclicBoundary_of_alternating'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.compl_mem_cyclicBoundary_of_alternating

#check TopComb.Polytope.isPolytopal_cyclicBoundary

/--
info: 'TopComb.Polytope.isPolytopal_cyclicBoundary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.isPolytopal_cyclicBoundary

#check TopComb.isCombinatorialSphere_of_isPolytopal

/--
info: 'TopComb.isCombinatorialSphere_of_isPolytopal'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCombinatorialSphere_of_isPolytopal

/-! ### Proposition 3.2 -/

#check TopComb.QuasitoricManifolds.exists_isPolytopal_compl_alternatingBases_mem

/--
info: 'TopComb.QuasitoricManifolds.exists_isPolytopal_compl_alternatingBases_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.exists_isPolytopal_compl_alternatingBases_mem

/-! ### Theorem 1.1, combinatorial form -/

#check TopComb.QuasitoricManifolds.exists_isPolytopal_isCharacteristic_two_not_three

/--
info: 'TopComb.QuasitoricManifolds.exists_isPolytopal_isCharacteristic_two_not_three'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.exists_isPolytopal_isCharacteristic_two_not_three

/-! ### Theorem 1.1 -/

#check TopComb.QuasitoricManifolds.exists_isPolytopal_buchstaberNumber_lt

/--
info: 'TopComb.QuasitoricManifolds.exists_isPolytopal_buchstaberNumber_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.exists_isPolytopal_buchstaberNumber_lt

/-! ### The Buchstaber numbers in Section 1 -/

#check TopComb.QuasitoricManifolds.buchstaberNumber_le

/--
info: 'TopComb.QuasitoricManifolds.buchstaberNumber_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.buchstaberNumber_le

#check TopComb.QuasitoricManifolds.realBuchstaberNumber_le

/--
info: 'TopComb.QuasitoricManifolds.realBuchstaberNumber_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.realBuchstaberNumber_le

#check TopComb.QuasitoricManifolds.realBuchstaberNumber_eq_of_isCharacteristic

/--
info: 'TopComb.QuasitoricManifolds.realBuchstaberNumber_eq_of_isCharacteristic'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.realBuchstaberNumber_eq_of_isCharacteristic

#check TopComb.QuasitoricManifolds.exists_isCharacteristic_of_buchstaberNumber_eq

/--
info: 'TopComb.QuasitoricManifolds.exists_isCharacteristic_of_buchstaberNumber_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.exists_isCharacteristic_of_buchstaberNumber_eq

#check TopComb.QuasitoricManifolds.buchstaberNumber_lt_realBuchstaberNumber

/--
info: 'TopComb.QuasitoricManifolds.buchstaberNumber_lt_realBuchstaberNumber'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.buchstaberNumber_lt_realBuchstaberNumber

/-! ### Corollary 1.2, first sentence -/

#check TopComb.QuasitoricManifolds.exists_isSimple_isCharacteristic_two_not_int

/--
info: 'TopComb.QuasitoricManifolds.exists_isSimple_isCharacteristic_two_not_int'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.exists_isSimple_isCharacteristic_two_not_int

/-! ### Characteristic functions as in Section 1 -/

#check TopComb.QuasitoricManifolds.isCharacteristic_iff_isBasis

/--
info: 'TopComb.QuasitoricManifolds.isCharacteristic_iff_isBasis'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.isCharacteristic_iff_isBasis

#check TopComb.QuasitoricManifolds.isCharacteristic_facetComplex_iff

/--
info: 'TopComb.QuasitoricManifolds.isCharacteristic_facetComplex_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.isCharacteristic_facetComplex_iff

#check TopComb.QuasitoricManifolds.nonempty_chartedSpace_smallCover_facetComplex

/--
info: 'TopComb.QuasitoricManifolds.nonempty_chartedSpace_smallCover_facetComplex'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.nonempty_chartedSpace_smallCover_facetComplex

#check TopComb.QuasitoricManifolds.nonempty_chartedSpace_quasitoricSpace_facetComplex

/--
info: 'TopComb.QuasitoricManifolds.nonempty_chartedSpace_quasitoricSpace_facetComplex'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.nonempty_chartedSpace_quasitoricSpace_facetComplex
