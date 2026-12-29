import TopComb.Polytopes.CorrelationPolytope

/-! # Axiom audit of the library: extension complexity of the correlation polytope

The theorems of V. Kaibel and S. Weltge, *A Short Proof that the Extension Complexity of the
Correlation Polytope Grows Exponentially* (arXiv:1307.3543). Each result is checked to depend on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run
with `lake env lean -DwarningAsError=true Audit/CorrelationPolytope.lean`. The file imports only the
modules of the results it checks, not the root `TopComb`. -/

-- Theorem 1
#check TopComb.Polytopes.le_extensionComplexity_correlationPolytope

/-- info: 'TopComb.Polytopes.le_extensionComplexity_correlationPolytope' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.le_extensionComplexity_correlationPolytope

-- Theorem 1, for all polyhedra, bounded or not
#check TopComb.Polytopes.le_ncard_facets_of_image_eq_correlationPolytope

/-- info: 'TopComb.Polytopes.le_ncard_facets_of_image_eq_correlationPolytope' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.le_ncard_facets_of_image_eq_correlationPolytope

-- The extension complexity of a polytope is attained
#check TopComb.Polytopes.exists_extension

/-- info: 'TopComb.Polytopes.exists_extension' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.exists_extension

-- The extension complexity is a lower bound for the facets of all extensions
#check TopComb.Polytopes.extensionComplexity_le

/-- info: 'TopComb.Polytopes.extensionComplexity_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.extensionComplexity_le

-- Lemma 1
#check TopComb.Polytopes.exists_isFace_correlationPolytope

/-- info: 'TopComb.Polytopes.exists_isFace_correlationPolytope' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.exists_isFace_correlationPolytope

-- Lemma 2
#check TopComb.Polytopes.isRectangleCovering_facets

/-- info: 'TopComb.Polytopes.isRectangleCovering_facets' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isRectangleCovering_facets

-- Proof of Theorem 1, valid sets
#check TopComb.UniqueDisjointness.IsValid.card_le

/-- info: 'TopComb.UniqueDisjointness.IsValid.card_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniqueDisjointness.IsValid.card_le

-- Proof of Theorem 1, coverings
#check TopComb.UniqueDisjointness.le_card_of_covering

/-- info: 'TopComb.UniqueDisjointness.le_card_of_covering' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniqueDisjointness.le_card_of_covering

-- Abstract and Section 3, rectangle covering number
#check TopComb.UniqueDisjointness.le_rectangleCoverNumber

/-- info: 'TopComb.UniqueDisjointness.le_rectangleCoverNumber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniqueDisjointness.le_rectangleCoverNumber

-- Abstract and Section 3, communication complexity
#check TopComb.UniqueDisjointness.le_logb_rectangleCoverNumber

/-- info: 'TopComb.UniqueDisjointness.le_logb_rectangleCoverNumber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniqueDisjointness.le_logb_rectangleCoverNumber

-- The case n = 0
#check TopComb.Polytopes.extensionComplexity_correlationPolytope_zero

/-- info: 'TopComb.Polytopes.extensionComplexity_correlationPolytope_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.extensionComplexity_correlationPolytope_zero
