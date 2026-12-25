import TopComb.Hom.BoxComplexHomotopy

/-!
# Homotopy types of box complexes: statement and axiom audit

The main results of P. Csorba, *Homotopy types of box complexes* (arXiv:math/0406118), and the
equivariant fiber lemmas they use.
-/

#check TopComb.Lovasz.boxComplex
#check TopComb.Lovasz.boxComplexZero
#check TopComb.coneGraph
#check TopComb.neighborhoodPre

#check TopComb.Lovasz.nonempty_equivariantHomotopyEquiv_boxComplexZero_suspension
#check TopComb.Lovasz.nonempty_equivariantHomotopyEquiv_boxComplex_coneGraph
#check TopComb.Lovasz.exists_equivariantHomotopyEquiv_boxComplex
#check TopComb.Lovasz.exists_homotopyEquiv_neighborhoodPre
#check TopComb.Lovasz.nonempty_equivariantHomotopyEquiv_bip_boxComplex
#check TopComb.Lovasz.nonempty_homotopyEquiv_boxComplex_neighborhoodPre
#check TopComb.Lovasz.pointsHomeomorph_symm_neg_one_smul
#check TopComb.Lovasz.succ_ind_boxComplexZero_le
#check TopComb.Lovasz.succ_ind_boxComplex_coneGraph_le
#check TopComb.nonempty_equivariantHomotopyEquiv_of_fiber_ge
#check TopComb.nonempty_equivariantHomotopyEquiv_of_fiber_le
#check TopComb.nonempty_equivariantHomotopyEquiv_join_below
#check TopComb.nonempty_equivariantHomotopyEquiv_join_above

/-- info: 'TopComb.Lovasz.nonempty_equivariantHomotopyEquiv_boxComplexZero_suspension' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.nonempty_equivariantHomotopyEquiv_boxComplexZero_suspension

/-- info: 'TopComb.Lovasz.nonempty_equivariantHomotopyEquiv_boxComplex_coneGraph' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.nonempty_equivariantHomotopyEquiv_boxComplex_coneGraph

/-- info: 'TopComb.Lovasz.exists_equivariantHomotopyEquiv_boxComplex' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.exists_equivariantHomotopyEquiv_boxComplex

/-- info: 'TopComb.Lovasz.exists_homotopyEquiv_neighborhoodPre' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.exists_homotopyEquiv_neighborhoodPre

/-- info: 'TopComb.Lovasz.nonempty_equivariantHomotopyEquiv_bip_boxComplex' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.nonempty_equivariantHomotopyEquiv_bip_boxComplex

/-- info: 'TopComb.Lovasz.nonempty_homotopyEquiv_boxComplex_neighborhoodPre' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.nonempty_homotopyEquiv_boxComplex_neighborhoodPre

/-- info: 'TopComb.Lovasz.pointsHomeomorph_symm_neg_one_smul' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.pointsHomeomorph_symm_neg_one_smul

/-- info: 'TopComb.Lovasz.succ_ind_boxComplexZero_le' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.succ_ind_boxComplexZero_le

/-- info: 'TopComb.Lovasz.succ_ind_boxComplex_coneGraph_le' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.succ_ind_boxComplex_coneGraph_le

/-- info: 'TopComb.nonempty_equivariantHomotopyEquiv_of_fiber_ge' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_equivariantHomotopyEquiv_of_fiber_ge

/-- info: 'TopComb.nonempty_equivariantHomotopyEquiv_of_fiber_le' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_equivariantHomotopyEquiv_of_fiber_le

/-- info: 'TopComb.nonempty_equivariantHomotopyEquiv_join_below' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_equivariantHomotopyEquiv_join_below

/-- info: 'TopComb.nonempty_equivariantHomotopyEquiv_join_above' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_equivariantHomotopyEquiv_join_above
