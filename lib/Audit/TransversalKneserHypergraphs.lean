import TopComb.Kneser.ExactTuples
import TopComb.Kneser.TransversalChromatic

/-! # Axiom audit of the library: Kneser hypergraphs with classes and with multiplicities

Source: S. Azarpendar, A. Jafari, *On some topological and combinatorial lower bounds on the
chromatic number of Kneser type hypergraphs*, arXiv:2002.01748. Each result is checked to depend
on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/TransversalKneserHypergraphs.lean`. The file imports only the modules of the results it
checks, not the root `TopComb`. -/

-- Theorem 1.1.
#check TopComb.hypergraphChromaticNumber_transversalKneserHypergraph

/-- info:
  'TopComb.hypergraphChromaticNumber_transversalKneserHypergraph'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hypergraphChromaticNumber_transversalKneserHypergraph

-- Corollary 1.1.
#check TopComb.le_hypergraphChromaticNumber_multiplicityKneserHypergraph

/-- info:
  'TopComb.le_hypergraphChromaticNumber_multiplicityKneserHypergraph'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_hypergraphChromaticNumber_multiplicityKneserHypergraph

-- Section 1, `k` values `s i` equal to `r`.
#check TopComb.hypergraphChromaticNumber_multiplicityKneserHypergraph_eq_top

/-- info:
  'TopComb.hypergraphChromaticNumber_multiplicityKneserHypergraph_eq_top'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hypergraphChromaticNumber_multiplicityKneserHypergraph_eq_top

-- Section 1, the coloring of Erdős.
#check TopComb.hypergraphChromaticNumber_multiplicityKneserHypergraph_le

/-- info:
  'TopComb.hypergraphChromaticNumber_multiplicityKneserHypergraph_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hypergraphChromaticNumber_multiplicityKneserHypergraph_le

-- Corollary 1.2.
#check TopComb.hypergraphChromaticNumber_multiplicityKneserHypergraph_const

/-- info:
  'TopComb.hypergraphChromaticNumber_multiplicityKneserHypergraph_const'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hypergraphChromaticNumber_multiplicityKneserHypergraph_const

-- Remark 1.1.
#check TopComb.hypergraphChromaticNumber_multiplicityKneserHypergraph_one_or_pred

/-- info:
  'TopComb.hypergraphChromaticNumber_multiplicityKneserHypergraph_one_or_pred'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hypergraphChromaticNumber_multiplicityKneserHypergraph_one_or_pred

-- Lemma 3.1.
#check TopComb.ExactTuples.exists_exact_tuple

/-- info:
  'TopComb.ExactTuples.exists_exact_tuple'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExactTuples.exists_exact_tuple

-- Lemma 3.4.
#check TopComb.ExactTuples.nonempty_homotopyEquiv_update

/-- info:
  'TopComb.ExactTuples.nonempty_homotopyEquiv_update'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExactTuples.nonempty_homotopyEquiv_update

-- Theorem 3.2.
#check TopComb.ExactTuples.connGE_exactTupleComplex

/-- info:
  'TopComb.ExactTuples.connGE_exactTupleComplex'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExactTuples.connGE_exactTupleComplex

-- Equivariant monotone maps to free posets.
#check TopComb.lt_of_equivariant_monotone_of_free

/-- info:
  'TopComb.lt_of_equivariant_monotone_of_free'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lt_of_equivariant_monotone_of_free

-- Contiguous retractions.
#check TopComb.Nerve.nonempty_homotopyEquiv_poly_of_retraction

/-- info:
  'TopComb.Nerve.nonempty_homotopyEquiv_poly_of_retraction'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.nonempty_homotopyEquiv_poly_of_retraction
