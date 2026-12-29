import TopComb.Hom.TwoPentagons

/-! # Axiom audit: homotopy test graphs and the graph made of two pentagons

Prints the main results of `Index/HomotopyTestGraphs.lean` and `Hom/TwoPentagons.lean`
(T. Matsushita, *Answers to some problems about graph coloring test graphs*, arXiv:1303.1277) and
checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
Run with `lake env lean -DwarningAsError=true Audit/TwoPentagons.lean`. -/

-- Theorem 3: graphs with chromatic number 2.
#check TopComb.HomComplex.isHomotopyTestGraph_of_chromaticNumber_eq_two

/-- info: 'TopComb.HomComplex.isHomotopyTestGraph_of_chromaticNumber_eq_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.isHomotopyTestGraph_of_chromaticNumber_eq_two

-- Lemma 6: retracts.
#check TopComb.HomComplex.IsHomotopyTestGraph.of_retract

/-- info: 'TopComb.HomComplex.IsHomotopyTestGraph.of_retract' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsHomotopyTestGraph.of_retract

-- Theorem 7: graphs with chromatic number n ≥ 2 that contain K_n.
#check TopComb.HomComplex.isHomotopyTestGraph_of_isContained

/-- info: 'TopComb.HomComplex.isHomotopyTestGraph_of_isContained' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.isHomotopyTestGraph_of_isContained

-- Theorem 7 with the cases n = 0 and n = 1.
#check TopComb.HomComplex.isHomotopyTestGraph_iff_two_le

/-- info: 'TopComb.HomComplex.isHomotopyTestGraph_iff_two_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.isHomotopyTestGraph_iff_two_le

-- A homotopy test graph has an edge.
#check TopComb.HomComplex.IsHomotopyTestGraph.exists_adj

/-- info: 'TopComb.HomComplex.IsHomotopyTestGraph.exists_adj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsHomotopyTestGraph.exists_adj

-- Hom(T, G) is a point if G has one vertex, with or without a loop.
#check TopComb.HomComplex.conn_homSp_eq_top_of_subsingleton

/-- info: 'TopComb.HomComplex.conn_homSp_eq_top_of_subsingleton' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.conn_homSp_eq_top_of_subsingleton

-- Proposition 8: graphs between two Stiefel–Whitney test graphs.
#check TopComb.HomComplex.IsStiefelWhitneyTestGraph.of_between

/-- info: 'TopComb.HomComplex.IsStiefelWhitneyTestGraph.of_between' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsStiefelWhitneyTestGraph.of_between

-- Corollary 9: the first involution.
#check TopComb.HomComplex.isStiefelWhitneyTestGraph_twoPentagonsReflection

/-- info: 'TopComb.HomComplex.isStiefelWhitneyTestGraph_twoPentagonsReflection' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.isStiefelWhitneyTestGraph_twoPentagonsReflection

-- The first Stiefel–Whitney class for the second involution and K₃.
#check TopComb.HomComplex.w₁Power_one_twoPentagonsExchange_ne_zero

/-- info: 'TopComb.HomComplex.w₁Power_one_twoPentagonsExchange_ne_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.w₁Power_one_twoPentagonsExchange_ne_zero

-- Proposition 10: the second involution.
#check TopComb.HomComplex.not_isStiefelWhitneyTestGraph_twoPentagonsExchange

/-- info: 'TopComb.HomComplex.not_isStiefelWhitneyTestGraph_twoPentagonsExchange' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.not_isStiefelWhitneyTestGraph_twoPentagonsExchange

-- Remark 11: the bound for the chromatic number.
#check TopComb.HomComplex.not_satisfiesHeightBound_twoPentagonsExchange

/-- info: 'TopComb.HomComplex.not_satisfiesHeightBound_twoPentagonsExchange' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.not_satisfiesHeightBound_twoPentagonsExchange

-- Theorem 4: a graph with two involutions.
#check TopComb.HomComplex.exists_isStiefelWhitneyTestGraph_and_not

/-- info: 'TopComb.HomComplex.exists_isStiefelWhitneyTestGraph_and_not' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.exists_isStiefelWhitneyTestGraph_and_not

-- Corollary 12: a homotopy test graph that is not a Stiefel–Whitney test graph.
#check TopComb.HomComplex.exists_isHomotopyTestGraph_and_not_isStiefelWhitneyTestGraph

/-- info:
  'TopComb.HomComplex.exists_isHomotopyTestGraph_and_not_isStiefelWhitneyTestGraph'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.exists_isHomotopyTestGraph_and_not_isStiefelWhitneyTestGraph
