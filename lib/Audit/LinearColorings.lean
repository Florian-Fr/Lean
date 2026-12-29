import TopComb.Nerve.LinearColorings
import TopComb.Nerve.LinearColoringApplications
import TopComb.Nerve.ColoredMulticomplexes

/-! # Axiom audit of the library: linear colorings of simplicial complexes

Source: Y. Civan, E. Yalçın, *Linear colorings of simplicial complexes and collapsing*,
arXiv:math/0604628. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/LinearColorings.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Linear colorings, |F_κ ∩ F'_κ| = |F ∩ F'|, and Propositions 2.7 and 2.8: the equivalent forms.
#check TopComb.LinearColoring.isLinearColoring_iff_forall_ne

/-- info: 'TopComb.LinearColoring.isLinearColoring_iff_forall_ne' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearColoring.isLinearColoring_iff_forall_ne

#check TopComb.LinearColoring.isLinearColoring_iff_subset_or

/-- info: 'TopComb.LinearColoring.isLinearColoring_iff_subset_or' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearColoring.isLinearColoring_iff_subset_or

#check TopComb.LinearColoring.isLinearColoring_iff_isChain

/-- info: 'TopComb.LinearColoring.isLinearColoring_iff_isChain' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearColoring.isLinearColoring_iff_isChain


-- Proposition 2.9: a facet with all vertices of one color, a vertex in all facets of its color.
#check TopComb.LinearColoring.IsLinearColoring.exists_facet

/-- info: 'TopComb.LinearColoring.IsLinearColoring.exists_facet' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearColoring.IsLinearColoring.exists_facet

#check TopComb.LinearColoring.IsLinearColoring.exists_vertex

/-- info: 'TopComb.LinearColoring.IsLinearColoring.exists_vertex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearColoring.IsLinearColoring.exists_vertex


-- Theorem 1.1 and the abstract: strong deformation retraction onto a representative subcomplex.
#check TopComb.LinearColoring.IsRepresentative.exists_strong_deformation_retraction

/-- info: 'TopComb.LinearColoring.IsRepresentative.exists_strong_deformation_retraction' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearColoring.IsRepresentative.exists_strong_deformation_retraction

#check TopComb.LinearColoring.IsLinearColoring.exists_subcomplex

/-- info: 'TopComb.LinearColoring.IsLinearColoring.exists_subcomplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearColoring.IsLinearColoring.exists_subcomplex


-- Theorem 1.2 and Proposition 5.3: LC-reductions are NE-reductions and collapses.
#check TopComb.LinearColoring.lcReducesTo_iff_strongCollapse

/-- info: 'TopComb.LinearColoring.lcReducesTo_iff_strongCollapse' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearColoring.lcReducesTo_iff_strongCollapse

#check TopComb.LinearColoring.LCReducesTo.neReducesTo

/-- info: 'TopComb.LinearColoring.LCReducesTo.neReducesTo' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearColoring.LCReducesTo.neReducesTo

#check TopComb.LinearColoring.LCReducesTo.collapsesTo

/-- info: 'TopComb.LinearColoring.LCReducesTo.collapsesTo' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearColoring.LCReducesTo.collapsesTo


-- Proposition 5.9: joins.
#check TopComb.LinearColoring.LCReducesTo.join

/-- info: 'TopComb.LinearColoring.LCReducesTo.join' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearColoring.LCReducesTo.join


-- Corollary 4.3: vanishing of homology.
#check TopComb.LinearColoring.subsingleton_reducedHomology

/-- info: 'TopComb.LinearColoring.subsingleton_reducedHomology' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearColoring.subsingleton_reducedHomology


-- Example 6.3 and Proposition 5.5:
-- a nonevasive complex that is not LC-reducible to a point.
#check TopComb.LinearColoring.isNonevasive_sevenTriangles

/-- info: 'TopComb.LinearColoring.isNonevasive_sevenTriangles' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearColoring.isNonevasive_sevenTriangles

#check TopComb.LinearColoring.IsLinearColoring.injOn

/-- info: 'TopComb.LinearColoring.IsLinearColoring.injOn' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearColoring.IsLinearColoring.injOn

#check TopComb.LinearColoring.isIrreducible_sevenTriangles

/-- info: 'TopComb.LinearColoring.isIrreducible_sevenTriangles' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearColoring.isIrreducible_sevenTriangles

#check TopComb.LinearColoring.not_lcReducesTo_point_sevenTriangles

/-- info: 'TopComb.LinearColoring.not_lcReducesTo_point_sevenTriangles' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearColoring.not_lcReducesTo_point_sevenTriangles


-- Theorem 7.7: closure operators.
#check TopComb.LinearColoring.lcReducesTo_orderComplex_range

/-- info: 'TopComb.LinearColoring.lcReducesTo_orderComplex_range' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearColoring.lcReducesTo_orderComplex_range

#check TopComb.LinearColoring.collapsesTo_orderComplex_range

/-- info: 'TopComb.LinearColoring.collapsesTo_orderComplex_range' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearColoring.collapsesTo_orderComplex_range


-- Proposition 8.1, Corollary 8.2, Proposition 8.4: neighborhood complexes.
#check TopComb.LinearColoring.IsLinearColoring.ne_of_adj

/-- info: 'TopComb.LinearColoring.IsLinearColoring.ne_of_adj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearColoring.IsLinearColoring.ne_of_adj

#check TopComb.LinearColoring.chromaticNumber_le_linearChromaticNumber

/-- info: 'TopComb.LinearColoring.chromaticNumber_le_linearChromaticNumber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearColoring.chromaticNumber_le_linearChromaticNumber

#check TopComb.LinearColoring.isLinearColoring_neighborhoodPre

/-- info: 'TopComb.LinearColoring.isLinearColoring_neighborhoodPre' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearColoring.isLinearColoring_neighborhoodPre


-- Propositions 3.3 and 3.5, Theorem 3.6, Corollary 3.7: multicomplexes.
#check TopComb.LinearColoring.isLowerSet_multicomplex

/-- info: 'TopComb.LinearColoring.isLowerSet_multicomplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearColoring.isLowerSet_multicomplex

#check TopComb.LinearColoring.isLinearColoring_complexOfMulticomplex

/-- info: 'TopComb.LinearColoring.isLinearColoring_complexOfMulticomplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearColoring.isLinearColoring_complexOfMulticomplex

#check TopComb.LinearColoring.multicomplex_complexOfMulticomplex

/-- info: 'TopComb.LinearColoring.multicomplex_complexOfMulticomplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearColoring.multicomplex_complexOfMulticomplex

#check TopComb.LinearColoring.IsLinearColoring.exists_map_eq

/-- info: 'TopComb.LinearColoring.IsLinearColoring.exists_map_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearColoring.IsLinearColoring.exists_map_eq

#check TopComb.LinearColoring.IsLinearColoring.exists_labeling

/-- info: 'TopComb.LinearColoring.IsLinearColoring.exists_labeling' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearColoring.IsLinearColoring.exists_labeling
