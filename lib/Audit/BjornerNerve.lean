import TopComb.Connectivity.GlueReverse
import TopComb.Nerve.Connectivity
/-! # Axiom audit of the library: Björner's connectivity nerve lemma

Prints the reverse gluing lemma (removing a piece of an open cover, a subcomplex, or a vertex with
highly connected link), the connectivity of joins of order complexes and of the boundary of a
simplex, the connectivity fiber lemma for finite posets and Björner's connectivity nerve lemma
(Lemma 14 of arXiv:2604.01510), and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/BjornerNerve.lean`. The file imports only the modules
of the results it checks, not the root `TopComb`. -/

-- Removing a piece of an open cover (Connectivity/GlueReverse.lean).
#check TopComb.isConnBelow_of_isOpen_cover_left

/-- info: 'TopComb.isConnBelow_of_isOpen_cover_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_of_isOpen_cover_left

-- Removing a subcomplex (Connectivity/GlueReverse.lean).
#check TopComb.isConnBelow_poly_of_sup_left

/-- info: 'TopComb.isConnBelow_poly_of_sup_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_poly_of_sup_left

-- Deleting a vertex with highly connected link (Connectivity/GlueReverse.lean).
#check TopComb.isConnBelow_poly_deletion

/-- info: 'TopComb.isConnBelow_poly_deletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_poly_deletion

-- Joins of order complexes (Nerve/Connectivity.lean).
#check TopComb.Nerve.isConnBelow_orderComplex_union_of_lt

/-- info: 'TopComb.Nerve.isConnBelow_orderComplex_union_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isConnBelow_orderComplex_union_of_lt

-- The boundary of a simplex (Nerve/Connectivity.lean).
#check TopComb.Nerve.isConnBelow_simplexBoundary

/-- info: 'TopComb.Nerve.isConnBelow_simplexBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isConnBelow_simplexBoundary

-- The connectivity fiber lemma for finite posets (Nerve/Connectivity.lean).
#check TopComb.Nerve.isConnBelow_orderComplex_of_fibers

/-- info: 'TopComb.Nerve.isConnBelow_orderComplex_of_fibers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isConnBelow_orderComplex_of_fibers

-- Björner's connectivity nerve lemma, polyhedra (Nerve/Connectivity.lean).
#check TopComb.Nerve.isConnBelow_poly_of_nerve

/-- info: 'TopComb.Nerve.isConnBelow_poly_of_nerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isConnBelow_poly_of_nerve

-- Björner's connectivity nerve lemma, realizations (Nerve/Connectivity.lean).
#check TopComb.Nerve.connGE_realization_of_nerve

/-- info: 'TopComb.Nerve.connGE_realization_of_nerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.connGE_realization_of_nerve
