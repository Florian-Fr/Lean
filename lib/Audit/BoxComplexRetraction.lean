import TopComb.Index.CompleteBipartiteBound

/-!
# Box complexes and Lovász complexes: statement and axiom audit

The main results of P. Csorba, C. Lange, I. Schurr and A. Wassmer, *Box complexes, neighborhood
complexes, and the chromatic number* (arXiv:math/0310339).
-/

#check TopComb.Lovasz.boxComplex
#check TopComb.Lovasz.lovaszComplex

#check TopComb.Lovasz.exists_equivariant_deformationRetraction
#check TopComb.Lovasz.ind_boxComplex_eq_ind_lovaszComplex
#check TopComb.Lovasz.succ_ind_boxComplex_add_two_le_of_free
#check TopComb.Lovasz.ind_boxComplex_top
#check TopComb.Lovasz.free_completeBipartiteGraph_top

/-- info: 'TopComb.Lovasz.exists_equivariant_deformationRetraction' depends on axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.exists_equivariant_deformationRetraction

/-- info: 'TopComb.Lovasz.ind_boxComplex_eq_ind_lovaszComplex' depends on axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.ind_boxComplex_eq_ind_lovaszComplex

/-- info: 'TopComb.Lovasz.succ_ind_boxComplex_add_two_le_of_free' depends on axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.succ_ind_boxComplex_add_two_le_of_free

/-- info: 'TopComb.Lovasz.ind_boxComplex_top' depends on axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.ind_boxComplex_top

/-- info: 'TopComb.Lovasz.free_completeBipartiteGraph_top' depends on axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.free_completeBipartiteGraph_top
