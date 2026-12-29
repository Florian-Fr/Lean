import TopComb.GraphAsymptotics.BettiGrowth
import TopComb.GraphAsymptotics.ExplodedGraph
import TopComb.GraphAsymptotics.MultiplicityAsymptotics
import TopComb.GraphAsymptotics.Star
import TopComb.GraphAsymptotics.Torsion
import TopComb.GraphBraid.ExplodeMonotone

/-! # Axiom audit of the library: the growth of the homology of pure graph braid groups

Source: L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure
graph braid groups*, arXiv:2510.00201. The numbers refer to this paper. Here `W` is the set of the
vertices of degree at least three. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/GraphAsymptotics.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- The components of the realization of a graph are the components of the graph of its edges.
#check TopComb.Multigraph.componentsEquiv

/-- info: 'TopComb.Multigraph.componentsEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.componentsEquiv

-- The numbers of components do not change under a subdivision of edges.
#check TopComb.Multigraph.IsRefinement.num_eq

/-- info: 'TopComb.Multigraph.IsRefinement.num_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.IsRefinement.num_eq

-- A model without vertices of degree two, with the same numbers of components.
#check TopComb.Multigraph.exists_isSmoothing

/-- info: 'TopComb.Multigraph.exists_isSmoothing' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.exists_isSmoothing

-- Without vertices of degree two, `Λ^W` is the number of edges.
#check TopComb.Multigraph.numInessential_setOf_degree

/-- info: 'TopComb.Multigraph.numInessential_setOf_degree' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.numInessential_setOf_degree

-- `Λ^W` as the number of edges of a model without vertices of degree two.
#check TopComb.Multigraph.IsSmoothing.numInessential_setOf_degree

/-- info: 'TopComb.Multigraph.IsSmoothing.numInessential_setOf_degree' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.IsSmoothing.numInessential_setOf_degree

-- Sums over the sets `S` with `Λ^S = Λ^i` for a graph and its model.
#check TopComb.Multigraph.IsSmoothing.sum_filter_essentialSets

/-- info: 'TopComb.Multigraph.IsSmoothing.sum_filter_essentialSets' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.IsSmoothing.sum_filter_essentialSets

-- Lemma 3.4 for `Λ`, for sets of vertices.
#check TopComb.Multigraph.maxInessential_explode_le

/-- info: 'TopComb.Multigraph.maxInessential_explode_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.maxInessential_explode_le

-- Lemma 3.4 for `Δ`, for sets of vertices.
#check TopComb.Multigraph.maxComponents_explode_le

/-- info: 'TopComb.Multigraph.maxComponents_explode_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.maxComponents_explode_le

-- Lemma 3.5 for `Λ`.
#check TopComb.Multigraph.maxInessential_lt

/-- info: 'TopComb.Multigraph.maxInessential_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.maxInessential_lt

-- Lemma 3.5 for `Δ`.
#check TopComb.Multigraph.maxComponents_lt

/-- info: 'TopComb.Multigraph.maxComponents_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.maxComponents_lt

-- Lemma 3.5 for `Λ` and exploded graphs.
#check TopComb.Multigraph.maxInessential_explode_lt

/-- info: 'TopComb.Multigraph.maxInessential_explode_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.maxInessential_explode_lt

-- Lemma 3.5 for `Δ` and exploded graphs.
#check TopComb.Multigraph.maxComponents_explode_lt

/-- info: 'TopComb.Multigraph.maxComponents_explode_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.maxComponents_explode_lt

-- The patterns of labelled points at one more vertex form a vertex expansion.
#check TopComb.Multigraph.isVertexExpansion_contentPart

/-- info: 'TopComb.Multigraph.isVertexExpansion_contentPart' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.isVertexExpansion_contentPart

-- The homology of the patterns with a distinguished label.
#check TopComb.Multigraph.finrank_orderHomology_pointedPart_univ

/-- info: 'TopComb.Multigraph.finrank_orderHomology_pointedPart_univ' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.finrank_orderHomology_pointedPart_univ

-- The homology of the patterns without occupied vertices.
#check TopComb.Multigraph.finrank_orderHomology_labelPart_empty

/-- info: 'TopComb.Multigraph.finrank_orderHomology_labelPart_empty' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.finrank_orderHomology_labelPart_empty

-- The difference of the additions of a letter at two edges is injective.
#check TopComb.Multigraph.injective_letterMap_sub

/-- info: 'TopComb.Multigraph.injective_letterMap_sub' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.injective_letterMap_sub

-- The patterns of numbered points as patterns of labelled points.
#check TopComb.Multigraph.patternLabelIso

/-- info: 'TopComb.Multigraph.patternLabelIso' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.patternLabelIso

-- The homology of the space of ordered points on a graph as the homology of a poset.
#check TopComb.Multigraph.orderedHomologyEquiv

/-- info: 'TopComb.Multigraph.orderedHomologyEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.orderedHomologyEquiv

-- Lemma 3.4, the pointwise form.
#check TopComb.Multigraph.num_explode_eq

/-- info: 'TopComb.Multigraph.num_explode_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.num_explode_eq

-- Lemma 4.1, the second formula: the shift by one labelled point.
#check TopComb.GraphAsymptotics.isEquivalent_pointShift_growthScale

/-- info: 'TopComb.GraphAsymptotics.isEquivalent_pointShift_growthScale' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.isEquivalent_pointShift_growthScale

-- Corollary 4.3: the shift preserves `o(k ^ d * k!)`.
#check TopComb.GraphAsymptotics.isLittleO_pointShift

/-- info: 'TopComb.GraphAsymptotics.isLittleO_pointShift' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.isLittleO_pointShift

-- The leading term of the product of the operators `r w • pointShift - 1`.
#check TopComb.GraphAsymptotics.isLittleO_shiftFactors_sub

/-- info: 'TopComb.GraphAsymptotics.isLittleO_shiftFactors_sub' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.isLittleO_shiftFactors_sub

-- The number of tuples of words.
#check TopComb.GraphAsymptotics.isEquivalent_wordTupleCount

/-- info: 'TopComb.GraphAsymptotics.isEquivalent_wordTupleCount' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.isEquivalent_wordTupleCount

-- Theorem 5.1 for dimensions, `n > 0`.
#check TopComb.GraphAsymptotics.isLittleO_mapWordCount_sub

/-- info: 'TopComb.GraphAsymptotics.isLittleO_mapWordCount_sub' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.isLittleO_mapWordCount_sub

-- Theorem 5.1 for dimensions, `n > 0`, as an equivalence.
#check TopComb.GraphAsymptotics.isEquivalent_mapWordCount

/-- info: 'TopComb.GraphAsymptotics.isEquivalent_mapWordCount' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.isEquivalent_mapWordCount

-- Theorem 5.1 for dimensions, `n = 0`.
#check TopComb.GraphAsymptotics.mapWordCount_zero_right

/-- info: 'TopComb.GraphAsymptotics.mapWordCount_zero_right' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.mapWordCount_zero_right

-- Theorem 5.1 for dimensions: the bound `o(k ^ n * k!)`.
#check TopComb.GraphAsymptotics.isLittleO_mapWordCount

/-- info: 'TopComb.GraphAsymptotics.isLittleO_mapWordCount' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.isLittleO_mapWordCount

-- The dimension of the homology of a vertex expansion.
#check TopComb.IsVertexExpansion.finrank_orderHomology_succ

/-- info: 'TopComb.IsVertexExpansion.finrank_orderHomology_succ' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsVertexExpansion.finrank_orderHomology_succ

-- The Betti numbers for two ends of different edges at one vertex.
#check TopComb.Multigraph.patternBetti_pair

/-- info: 'TopComb.Multigraph.patternBetti_pair' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.patternBetti_pair

-- The Betti numbers if the ends at a set of vertices are used.
#check TopComb.Multigraph.patternBetti_endsAt

/-- info: 'TopComb.Multigraph.patternBetti_endsAt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.patternBetti_endsAt

-- The components of the configuration spaces of the graph exploded at `W`.
#check TopComb.Multigraph.bettiConf_explode_zero

/-- info: 'TopComb.Multigraph.bettiConf_explode_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.bettiConf_explode_zero

-- Theorem 1.1 for Betti numbers in the degree `i = |W|`.
#check TopComb.Multigraph.isLittleO_bettiConf_sub_explode

/-- info: 'TopComb.Multigraph.isLittleO_bettiConf_sub_explode' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.isLittleO_bettiConf_sub_explode

-- Theorem 1.2 in the degree `i = |W|`, with the sum over sets of vertices.
#check TopComb.Multigraph.isEquivalent_bettiConf_sum_essentialSets

/-- info: 'TopComb.Multigraph.isEquivalent_bettiConf_sum_essentialSets' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.isEquivalent_bettiConf_sum_essentialSets

-- Theorem 1.2 in the degree `i = |W|`, with one summand.
#check TopComb.Multigraph.isEquivalent_bettiConf_card_essentialVertices

/-- info: 'TopComb.Multigraph.isEquivalent_bettiConf_card_essentialVertices' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.isEquivalent_bettiConf_card_essentialVertices

-- The condition `Λ^i > 0` of Theorem 1.2 for `i = |W|`.
#check TopComb.Multigraph.maxInessential_card_pos

/-- info: 'TopComb.Multigraph.maxInessential_card_pos' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.maxInessential_card_pos

-- The Betti numbers in the degrees below `|W|`.
#check TopComb.Multigraph.isBigO_bettiConf_of_lt

/-- info: 'TopComb.Multigraph.isBigO_bettiConf_of_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.isBigO_bettiConf_of_lt

-- The dimensions in Proposition 3.8, for graphs with one vertex that is not a leaf.
#check TopComb.Multigraph.bettiConf_one_add

/-- info: 'TopComb.Multigraph.bettiConf_one_add' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.bettiConf_one_add

-- The dimensions in Proposition 3.8 for stars.
#check TopComb.Multigraph.bettiConf_starGraph_one_add

/-- info: 'TopComb.Multigraph.bettiConf_starGraph_one_add' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.bettiConf_starGraph_one_add

-- The star with three legs.
#check TopComb.Multigraph.bettiConf_starGraph_three

/-- info: 'TopComb.Multigraph.bettiConf_starGraph_three' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.bettiConf_starGraph_three

-- The homology of the space of ordered points as the homology of the iterated cone (Theorem 3.14).
#check TopComb.Multigraph.nonempty_orderedHomologyEquiv_iteratedCone

/-- info: 'TopComb.Multigraph.nonempty_orderedHomologyEquiv_iteratedCone' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.nonempty_orderedHomologyEquiv_iteratedCone

-- The same with the cones at two disjoint sets of vertices.
#check TopComb.Multigraph.nonempty_orderedHomologyEquiv_iteratedCone_append

/-- info: 'TopComb.Multigraph.nonempty_orderedHomologyEquiv_iteratedCone_append' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.nonempty_orderedHomologyEquiv_iteratedCone_append

-- The complex of a vertex expansion and the cone at the vertex.
#check TopComb.GraphAsymptotics.isZigzag_vertexCone

/-- info: 'TopComb.GraphAsymptotics.isZigzag_vertexCone' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.isZigzag_vertexCone

-- The dimension of the homology of a cone at a vertex.
#check TopComb.GraphAsymptotics.finrank_homology_vertexCone_succ

/-- info: 'TopComb.GraphAsymptotics.finrank_homology_vertexCone_succ' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.finrank_homology_vertexCone_succ

-- The long exact sequence of the functors `Tor_p`.
#check TopComb.GraphAsymptotics.coneTor_exact₁

/-- info: 'TopComb.GraphAsymptotics.coneTor_exact₁' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.coneTor_exact₁

#check TopComb.GraphAsymptotics.coneTor_exact₂

/-- info: 'TopComb.GraphAsymptotics.coneTor_exact₂' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.coneTor_exact₂

#check TopComb.GraphAsymptotics.coneTor_exact₃

/-- info: 'TopComb.GraphAsymptotics.coneTor_exact₃' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.coneTor_exact₃

-- `Tor_0` as a quotient.
#check TopComb.GraphAsymptotics.coneTorZeroEquiv

/-- info: 'TopComb.GraphAsymptotics.coneTorZeroEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.coneTorZeroEquiv

-- The homology of an iterated cone and `Tor_0` of the homology.
#check TopComb.GraphAsymptotics.abs_letterDim_homology_iteratedCone_sub_le

/-- info: 'TopComb.GraphAsymptotics.abs_letterDim_homology_iteratedCone_sub_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.abs_letterDim_homology_iteratedCone_sub_le

#check TopComb.GraphAsymptotics.isLittleO_homology_iteratedCone_sub

/-- info: 'TopComb.GraphAsymptotics.isLittleO_homology_iteratedCone_sub' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.isLittleO_homology_iteratedCone_sub

-- The removal of a vertex with an injective vertex map (Lemma 6.3).
#check TopComb.GraphAsymptotics.nonempty_coneTor_iso

/-- info: 'TopComb.GraphAsymptotics.nonempty_coneTor_iso' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.nonempty_coneTor_iso

-- Lemma 6.2: the exact sequences of the auxiliary modules.
#check TopComb.GraphAsymptotics.exists_shortExact_auxFunctor

/-- info: 'TopComb.GraphAsymptotics.exists_shortExact_auxFunctor' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.exists_shortExact_auxFunctor

-- Lemma 6.4: the homology of the iterated cone as a direct sum over sets of vertices.
#check TopComb.GraphAsymptotics.nonempty_homology_iteratedCone_iso

/-- info: 'TopComb.GraphAsymptotics.nonempty_homology_iteratedCone_iso' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.nonempty_homology_iteratedCone_iso

-- Lemma 6.4 for a graph.
#check TopComb.Multigraph.nonempty_homology_iteratedCone_edgeWordModule_iso

/-- info: 'TopComb.Multigraph.nonempty_homology_iteratedCone_edgeWordModule_iso' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.nonempty_homology_iteratedCone_edgeWordModule_iso

-- The number of classes of tuples of words and multisets.
#check TopComb.GraphAsymptotics.ComponentLinks.finrank_quotient_letterSub

/-- info: 'TopComb.GraphAsymptotics.ComponentLinks.finrank_quotient_letterSub' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.ComponentLinks.finrank_quotient_letterSub

-- The classes for the graph cut at the midpoints of its edges.
#check TopComb.Multigraph.finrank_quotient_starLinks

/-- info: 'TopComb.Multigraph.finrank_quotient_starLinks' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.finrank_quotient_starLinks

-- Lemma 6.7 for dimensions.
#check TopComb.Multigraph.hasSmallDim_coneTor_star

/-- info: 'TopComb.Multigraph.hasSmallDim_coneTor_star' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.hasSmallDim_coneTor_star

#check TopComb.Multigraph.letterDim_coneTor_star_zero

/-- info: 'TopComb.Multigraph.letterDim_coneTor_star_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.letterDim_coneTor_star_zero

#check TopComb.Multigraph.hasSmallDim_coneTor_innerCone

/-- info: 'TopComb.Multigraph.hasSmallDim_coneTor_innerCone' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.hasSmallDim_coneTor_innerCone

-- Theorem 6.6, for a family of modules with the exact sequences of Lemma 6.2.
#check TopComb.GraphAsymptotics.IsStarFamily.hasSmallDim_coneTor

/-- info: 'TopComb.GraphAsymptotics.IsStarFamily.hasSmallDim_coneTor' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.IsStarFamily.hasSmallDim_coneTor

-- Corollary 6.9 at one vertex.
#check TopComb.GraphAsymptotics.HasStarSequences.isLittleO_letterDim_sub

/-- info: 'TopComb.GraphAsymptotics.HasStarSequences.isLittleO_letterDim_sub' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.HasStarSequences.isLittleO_letterDim_sub

-- Corollary 6.9 for a set of vertices.
#check TopComb.GraphAsymptotics.IsStarFamily.isLittleO_letterDim_sub

/-- info: 'TopComb.GraphAsymptotics.IsStarFamily.isLittleO_letterDim_sub' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.IsStarFamily.isLittleO_letterDim_sub

-- `Λ^q < Λ^i` for `q < i`.
#check TopComb.Multigraph.maxInessential_lt_of_lt

/-- info: 'TopComb.Multigraph.maxInessential_lt_of_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.maxInessential_lt_of_lt

-- Theorem 5.6 for dimensions, for the iterated cone.
#check TopComb.Multigraph.exists_isLittleO_letterDim_iteratedCone_sub

/-- info: 'TopComb.Multigraph.exists_isLittleO_letterDim_iteratedCone_sub' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.exists_isLittleO_letterDim_iteratedCone_sub

-- Proposition 3.10 for dimensions.
#check TopComb.Multigraph.bettiConf_zero_eq_mapWordCount

/-- info: 'TopComb.Multigraph.bettiConf_zero_eq_mapWordCount' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.bettiConf_zero_eq_mapWordCount

#check TopComb.Multigraph.bettiConf_explode_zero_eq_mapWordCount

/-- info: 'TopComb.Multigraph.bettiConf_explode_zero_eq_mapWordCount' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.bettiConf_explode_zero_eq_mapWordCount

-- The degree zero.
#check TopComb.Multigraph.bettiConf_zero_eq_sum_essentialSets

/-- info: 'TopComb.Multigraph.bettiConf_zero_eq_sum_essentialSets' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.bettiConf_zero_eq_sum_essentialSets

-- The Betti numbers and the numbers of tuples of words.
#check TopComb.Multigraph.isLittleO_bettiConf_sub_mapWordCount

/-- info: 'TopComb.Multigraph.isLittleO_bettiConf_sub_mapWordCount' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.isLittleO_bettiConf_sub_mapWordCount

-- Theorem 1.1 for dimensions.
#check TopComb.Multigraph.isLittleO_bettiConf_sub_sum_explode

/-- info: 'TopComb.Multigraph.isLittleO_bettiConf_sub_sum_explode' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.isLittleO_bettiConf_sub_sum_explode

-- Theorem 1.2.
#check TopComb.Multigraph.isEquivalent_bettiConf

/-- info: 'TopComb.Multigraph.isEquivalent_bettiConf' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.isEquivalent_bettiConf

-- Theorem 6.6 and Corollary 6.9 for a growth scale, applied to a graph.
#check TopComb.Multigraph.exists_isLittleO_letterDim_iteratedCone_sub_of_hasStarBounds

/-- info: 'TopComb.Multigraph.exists_isLittleO_letterDim_iteratedCone_sub_of_hasStarBounds'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.exists_isLittleO_letterDim_iteratedCone_sub_of_hasStarBounds

-- The number of tuples for contents with many equal labels (Theorem 5.1).
#check TopComb.GraphAsymptotics.isLittleO_partCount_sub

/-- info: 'TopComb.GraphAsymptotics.isLittleO_partCount_sub' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.isLittleO_partCount_sub

-- Lemma 6.7 for contents with many equal labels.
#check TopComb.GraphAsymptotics.ComponentLinks.hasPaddedDim_coneTor

/-- info: 'TopComb.GraphAsymptotics.ComponentLinks.hasPaddedDim_coneTor' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.ComponentLinks.hasPaddedDim_coneTor

#check TopComb.Multigraph.hasPaddedDim_coneTor_star

/-- info: 'TopComb.Multigraph.hasPaddedDim_coneTor_star' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.hasPaddedDim_coneTor_star

#check TopComb.Multigraph.hasStarBounds_paddedScale

/-- info: 'TopComb.Multigraph.hasStarBounds_paddedScale' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.hasStarBounds_paddedScale

-- Theorem 5.6 for contents with many equal labels, for the iterated cone.
#check TopComb.Multigraph.exists_isLittleO_letterDim_iteratedCone_sub_partCount

/-- info: 'TopComb.Multigraph.exists_isLittleO_letterDim_iteratedCone_sub_partCount' depends on
  axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.exists_isLittleO_letterDim_iteratedCone_sub_partCount

-- The patterns with repeated labels and the orbit space.
#check TopComb.Multigraph.nonempty_homotopyEquiv_labelledPoints

/-- info: 'TopComb.Multigraph.nonempty_homotopyEquiv_labelledPoints' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.nonempty_homotopyEquiv_labelledPoints

-- The invariants of a labelling in the homology of the space of ordered points.
#check TopComb.GraphAsymptotics.finrank_invariants_homologyRep

/-- info: 'TopComb.GraphAsymptotics.finrank_invariants_homologyRep' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.finrank_invariants_homologyRep

-- The stability of the Kostka numbers.
#check TopComb.GraphAsymptotics.kostkaNumber_padPartition

/-- info: 'TopComb.GraphAsymptotics.kostkaNumber_padPartition' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.kostkaNumber_padPartition

-- `dim Hom(V_μ, X)` is the multiplicity of the Specht module.
#check TopComb.GraphAsymptotics.nonempty_equiv_directSum_iff

/-- info: 'TopComb.GraphAsymptotics.nonempty_equiv_directSum_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.nonempty_equiv_directSum_iff

-- The invariants of a labelling and the multiplicities.
#check TopComb.GraphAsymptotics.finrank_labellingInvariants

/-- info: 'TopComb.GraphAsymptotics.finrank_labellingInvariants' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.finrank_labellingInvariants

-- The dimensions of the Specht modules and the Kostka numbers.
#check TopComb.GraphAsymptotics.sum_kostkaNumber_mul_finrank_spechtModule

/-- info: 'TopComb.GraphAsymptotics.sum_kostkaNumber_mul_finrank_spechtModule' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.sum_kostkaNumber_mul_finrank_spechtModule

-- The multiplicity of a padded partition as a linear combination of dimensions of invariants.
#check TopComb.GraphAsymptotics.paddedMult_eq_sum

/-- info: 'TopComb.GraphAsymptotics.paddedMult_eq_sum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphAsymptotics.paddedMult_eq_sum

-- The multiplicity for the empty partition.
#check TopComb.Multigraph.multConf_zero_eq_finrank_unordered

/-- info: 'TopComb.Multigraph.multConf_zero_eq_finrank_unordered' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.multConf_zero_eq_finrank_unordered

-- Theorem 1.1 for multiplicities.
#check TopComb.Multigraph.isLittleO_multConf_sub_sum_explode

/-- info: 'TopComb.Multigraph.isLittleO_multConf_sub_sum_explode' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.isLittleO_multConf_sub_sum_explode

-- Theorem 1.3 in a form without conditions on the partition.
#check TopComb.Multigraph.isLittleO_multConf_sub

/-- info: 'TopComb.Multigraph.isLittleO_multConf_sub' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.isLittleO_multConf_sub

-- Theorem 1.3, the two cases.
#check TopComb.Multigraph.isLittleO_multConf_sub_choose

/-- info: 'TopComb.Multigraph.isLittleO_multConf_sub_choose' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.isLittleO_multConf_sub_choose

#check TopComb.Multigraph.isLittleO_multConf_sub_of_maxEssential_le

/-- info: 'TopComb.Multigraph.isLittleO_multConf_sub_of_maxEssential_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.isLittleO_multConf_sub_of_maxEssential_le

-- Theorem 1.3 as an equivalence.
#check TopComb.Multigraph.isEquivalent_multConf

/-- info: 'TopComb.Multigraph.isEquivalent_multConf' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.isEquivalent_multConf

-- The Betti numbers of the spaces of unordered points.
#check TopComb.Multigraph.isEquivalent_finrank_unordered

/-- info: 'TopComb.Multigraph.isEquivalent_finrank_unordered' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.isEquivalent_finrank_unordered

-- The multiplicities for stars.
#check TopComb.Multigraph.isEquivalent_multConf_starGraph

/-- info: 'TopComb.Multigraph.isEquivalent_multConf_starGraph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.isEquivalent_multConf_starGraph

-- Corollary 1.8 for the elements of order dividing `p`.
#check TopComb.Multigraph.exists_isLittleO_natCard_torsion

/-- info: 'TopComb.Multigraph.exists_isLittleO_natCard_torsion' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.exists_isLittleO_natCard_torsion

#check TopComb.Multigraph.isLittleO_natCard_torsion

/-- info: 'TopComb.Multigraph.isLittleO_natCard_torsion' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.isLittleO_natCard_torsion

-- The bound of Theorem 6.6 for a graph.
#check TopComb.Multigraph.hasSmallDim_coneTor_kernelType

/-- info: 'TopComb.Multigraph.hasSmallDim_coneTor_kernelType' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.hasSmallDim_coneTor_kernelType
