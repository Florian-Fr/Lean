import TopComb.Morse.FreeChainComplex

/-! # Axiom audit of the library: discrete Morse theory for free chain complexes

Source: D. N. Kozlov, *Discrete Morse theory for free chain complexes*, arXiv:cs/0504090. Each
result is checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/FreeChainComplex.lean`. The file imports only the modules
of the results it checks, not the root `TopComb`. -/

-- Relations without cycles and linear orders.
#check TopComb.exists_injective_of_forall_not_transGen

/-- info: 'TopComb.exists_injective_of_forall_not_transGen' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_injective_of_forall_not_transGen

-- Proposition 1.3 for ranked posets.
#check TopComb.PosetMatching.isAcyclic_iff_exists_linearOrder_of_rank

/-- info: 'TopComb.PosetMatching.isAcyclic_iff_exists_linearOrder_of_rank' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.isAcyclic_iff_exists_linearOrder_of_rank

-- The complex of the matched pairs is acyclic.
#check TopComb.PosetMatching.acyclic_pairComplex

/-- info: 'TopComb.PosetMatching.acyclic_pairComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.acyclic_pairComplex

-- The boundary of a basis element.
#check TopComb.FreeChain.boundary_eq_sum

/-- info: 'TopComb.FreeChain.boundary_eq_sum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeChain.boundary_eq_sum

-- The poset of the basis elements.
#check TopComb.FreeChain.BasisPoset

/-- info: 'TopComb.FreeChain.BasisPoset' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeChain.BasisPoset

-- The covering relation of the poset.
#check TopComb.FreeChain.covBy_iff

/-- info: 'TopComb.FreeChain.covBy_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeChain.covBy_iff

-- The rank of the poset.
#check TopComb.FreeChain.basisDim_eq_of_covBy

/-- info: 'TopComb.FreeChain.basisDim_eq_of_covBy' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeChain.basisDim_eq_of_covBy

-- Definition 1.1.
#check TopComb.FreeChain.IsUnitMatching

/-- info: 'TopComb.FreeChain.IsUnitMatching' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeChain.IsUnitMatching

-- Definition 1.1 with pairs.
#check TopComb.FreeChain.isUnitMatching_iff

/-- info: 'TopComb.FreeChain.isUnitMatching_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeChain.isUnitMatching_iff

-- Definition 1.2.
#check TopComb.FreeChain.isAcyclic_iff_not_exists_cycle

/-- info: 'TopComb.FreeChain.isAcyclic_iff_not_exists_cycle' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeChain.isAcyclic_iff_not_exists_cycle

-- Proposition 1.3.
#check TopComb.FreeChain.isAcyclic_iff_exists_linearOrder

/-- info: 'TopComb.FreeChain.isAcyclic_iff_exists_linearOrder' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeChain.isAcyclic_iff_exists_linearOrder

-- The weights for a rescaled basis.
#check TopComb.FreeChain.boundaryCoeff_unitsSMul

/-- info: 'TopComb.FreeChain.boundaryCoeff_unitsSMul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeChain.boundaryCoeff_unitsSMul

-- The end of Section 1: rescaling the basis.
#check TopComb.FreeChain.exists_unitsSMul_basis

/-- info: 'TopComb.FreeChain.exists_unitsSMul_basis' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeChain.exists_unitsSMul_basis

-- The Morse complex.
#check TopComb.FreeChain.morseComplex

/-- info: 'TopComb.FreeChain.morseComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeChain.morseComplex

-- The modules of the Morse complex.
#check TopComb.FreeChain.morseComplex_X

/-- info: 'TopComb.FreeChain.morseComplex_X' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeChain.morseComplex_X

-- The sum in the boundary operator is finite.
#check TopComb.FreeChain.finite_isAlternatingPath

/-- info: 'TopComb.FreeChain.finite_isAlternatingPath' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeChain.finite_isAlternatingPath

-- The boundary operator of the Morse complex.
#check TopComb.FreeChain.morseComplex_d

/-- info: 'TopComb.FreeChain.morseComplex_d' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeChain.morseComplex_d

-- Alternating paths as sequences.
#check TopComb.PosetMatching.isAlternatingPath_ofFn

/-- info: 'TopComb.PosetMatching.isAlternatingPath_ofFn' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.isAlternatingPath_ofFn

-- The weight of an alternating path.
#check TopComb.PosetMatching.pathWeight_ofFn

/-- info: 'TopComb.PosetMatching.pathWeight_ofFn' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.pathWeight_ofFn

-- The atom chain complexes.
#check TopComb.FreeChain.atomComplex

/-- info: 'TopComb.FreeChain.atomComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeChain.atomComplex

-- Theorem 2.1.
#check TopComb.FreeChain.nonempty_iso_morseComplex_biprod

/-- info: 'TopComb.FreeChain.nonempty_iso_morseComplex_biprod' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeChain.nonempty_iso_morseComplex_biprod

-- Theorem 2.1 as a homotopy equivalence.
#check TopComb.FreeChain.nonempty_homotopyEquiv_morseComplex

/-- info: 'TopComb.FreeChain.nonempty_homotopyEquiv_morseComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeChain.nonempty_homotopyEquiv_morseComplex

-- The quasi-isomorphism of the abstract.
#check TopComb.FreeChain.quasiIso_morseComplex

/-- info: 'TopComb.FreeChain.quasiIso_morseComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeChain.quasiIso_morseComplex

-- Remark 2: homology.
#check TopComb.FreeChain.nonempty_homology_iso_morseComplex

/-- info: 'TopComb.FreeChain.nonempty_homology_iso_morseComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeChain.nonempty_homology_iso_morseComplex
