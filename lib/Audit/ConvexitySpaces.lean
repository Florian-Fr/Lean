import TopComb.AbstractConvexity.PQ
import TopComb.AbstractConvexity.WeakNets
import TopComb.AbstractConvexity.Euclidean

/-! # Axiom audit of the library: Radon numbers and the fractional Helly theorem for convexity
spaces

Source: A. F. Holmsen, D.-G. Lee, *Radon numbers and the fractional Helly theorem*,
arXiv:1903.01068. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/ConvexitySpaces.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Lemma 2.1: Jamison's bound for the partition numbers.
#check TopComb.AbstractConvexity.partitionNumber_le_pow

/-- info: 'TopComb.AbstractConvexity.partitionNumber_le_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.partitionNumber_le_pow

-- Lemma 2.2: Levi's inequality.
#check TopComb.AbstractConvexity.hellyNumber_add_one_le

/-- info: 'TopComb.AbstractConvexity.hellyNumber_add_one_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.hellyNumber_add_one_le

-- Lemma 2.3: a colorful Helly theorem.
#check TopComb.AbstractConvexity.exists_iInter_nonempty_of_radonNumber_le

/-- info: 'TopComb.AbstractConvexity.exists_iInter_nonempty_of_radonNumber_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.exists_iInter_nonempty_of_radonNumber_le

-- Lemma 3.1: large cliques in uniform hypergraphs.
#check TopComb.exists_isUniformClique_card_ge_of_one_lt

/-- info: 'TopComb.exists_isUniformClique_card_ge_of_one_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isUniformClique_card_ge_of_one_lt

-- Theorem 1.1: the fractional Helly theorem.
#check TopComb.AbstractConvexity.fractionalHelly_of_radonNumber_le

/-- info: 'TopComb.AbstractConvexity.fractionalHelly_of_radonNumber_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.fractionalHelly_of_radonNumber_le

-- The selection lemma.
#check TopComb.AbstractConvexity.exists_hasSelection_of_radonNumber_le

/-- info: 'TopComb.AbstractConvexity.exists_hasSelection_of_radonNumber_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.exists_hasSelection_of_radonNumber_le

-- Weak `ε`-nets.
#check TopComb.AbstractConvexity.exists_weakNet_of_radonNumber_le

/-- info: 'TopComb.AbstractConvexity.exists_weakNet_of_radonNumber_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.exists_weakNet_of_radonNumber_le

-- Theorem 1.2.
#check TopComb.AbstractConvexity.exists_piercing_le_fractionalTransversalNumber

/-- info: 'TopComb.AbstractConvexity.exists_piercing_le_fractionalTransversalNumber'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.exists_piercing_le_fractionalTransversalNumber

-- Theorem 4.1: the `(p, q)`-theorem.
#check TopComb.AbstractConvexity.exists_piercing_of_hasPQProperty_of_radonNumber_le

/-- info: 'TopComb.AbstractConvexity.exists_piercing_of_hasPQProperty_of_radonNumber_le'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.exists_piercing_of_hasPQProperty_of_radonNumber_le

-- The Radon number of a real vector space.
#check TopComb.AbstractConvexity.radonNumber_two_ofModule

/-- info: 'TopComb.AbstractConvexity.radonNumber_two_ofModule' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.radonNumber_two_ofModule
