import TopComb.OverlapHelly.GeodesicSpaces

/-! # Axiom audit of the library: Helly's theorem in geodesic spaces

Source: S. Ivanov, *On Helly's theorem in geodesic spaces*, arXiv:1401.6654. Each result is checked
to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/GeodesicHelly.lean`. The file
imports only the module of the results it checks, not the root `TopComb`. -/

-- The two forms of the continuous dependence of segments.
#check TopComb.LengthSpaces.isUniquelyGeodesic_iff

/-- info: 'TopComb.LengthSpaces.isUniquelyGeodesic_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isUniquelyGeodesic_iff

-- The remark on proper spaces in the introduction.
#check TopComb.LengthSpaces.isUniquelyGeodesic_of_properSpace

/-- info: 'TopComb.LengthSpaces.isUniquelyGeodesic_of_properSpace' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isUniquelyGeodesic_of_properSpace

-- CAT(0) spaces are uniquely geodesic.
#check TopComb.LengthSpaces.isUniquelyGeodesic_of_isCATZeroSpace

/-- info: 'TopComb.LengthSpaces.isUniquelyGeodesic_of_isCATZeroSpace' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isUniquelyGeodesic_of_isCATZeroSpace

-- The definition of convex sets by segments.
#check TopComb.LengthSpaces.isGeodConvex_iff_forall_isSegment

/-- info: 'TopComb.LengthSpaces.isGeodConvex_iff_forall_isSegment' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.isGeodConvex_iff_forall_isSegment

-- Nonempty convex sets are contractible.
#check TopComb.LengthSpaces.IsUniquelyGeodesic.contractibleSpace

/-- info: 'TopComb.LengthSpaces.IsUniquelyGeodesic.contractibleSpace' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LengthSpaces.IsUniquelyGeodesic.contractibleSpace

-- The compact topological dimension.
#check TopComb.compactCoveringDim_le_iff

/-- info: 'TopComb.compactCoveringDim_le_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactCoveringDim_le_iff

-- Lemma 2.1.
#check TopComb.OverlapHelly.exists_forall_mem_image_facet

/-- info: 'TopComb.OverlapHelly.exists_forall_mem_image_facet' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OverlapHelly.exists_forall_mem_image_facet

-- Proposition 2.2 with conditions on at most `n + 1` sets.
#check TopComb.OverlapHelly.nonempty_iInter_of_contractibleSpace

/-- info: 'TopComb.OverlapHelly.nonempty_iInter_of_contractibleSpace' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OverlapHelly.nonempty_iInter_of_contractibleSpace

-- Proposition 2.2.
#check TopComb.OverlapHelly.nonempty_iInter_of_contractible_or_empty

/-- info: 'TopComb.OverlapHelly.nonempty_iInter_of_contractible_or_empty' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OverlapHelly.nonempty_iInter_of_contractible_or_empty

-- Theorem 1.1.
#check TopComb.OverlapHelly.nonempty_iInter_of_isGeodConvex

/-- info: 'TopComb.OverlapHelly.nonempty_iInter_of_isGeodConvex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OverlapHelly.nonempty_iInter_of_isGeodConvex

-- Theorem 1.1 for proper spaces with unique segments.
#check TopComb.OverlapHelly.nonempty_iInter_of_isGeodConvex_of_properSpace

/-- info: 'TopComb.OverlapHelly.nonempty_iInter_of_isGeodConvex_of_properSpace' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OverlapHelly.nonempty_iInter_of_isGeodConvex_of_properSpace

-- Theorem 1.1 for CAT(0) spaces.
#check TopComb.OverlapHelly.nonempty_iInter_of_isGeodConvex_of_catZero

/-- info: 'TopComb.OverlapHelly.nonempty_iInter_of_isGeodConvex_of_catZero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OverlapHelly.nonempty_iInter_of_isGeodConvex_of_catZero
