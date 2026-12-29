import TopComb.PolynomialMethod.SumMatrixRigidity

/-! # Axiom audit of the library: matrix rigidity and the lemma of Croot, Lev and Pach

Source: Z. Dvir, B. Edelman, *Matrix rigidity and the Croot-Lev-Pach lemma*, arXiv:1708.01646.
Each result is checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`
(in particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/MatrixRigidity.lean`. The file imports only the modules of the results it checks, not the
root `TopComb`. -/

-- Definition 1.1: the rigidity function, by its characterization.
#check TopComb.matrixRigidity_le_iff

/-- info: 'TopComb.matrixRigidity_le_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.matrixRigidity_le_iff

-- Introduction: the bound `R_M(r) ≤ (N - r)²`.
#check TopComb.matrixRigidity_le_sub_sq

/-- info: 'TopComb.matrixRigidity_le_sub_sq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.matrixRigidity_le_sub_sq

-- Theorem 1.3: matrices of the form `f(x + y)` are not rigid.
#check TopComb.PolynomialMethod.exists_forall_matrixRigidity_le

/-- info: 'TopComb.PolynomialMethod.exists_forall_matrixRigidity_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialMethod.exists_forall_matrixRigidity_le

-- Theorem 1.3, the form with an explicit matrix of small rank.
#check TopComb.PolynomialMethod.exists_forall_exists_rank_le_hammingDist_le

/-- info: 'TopComb.PolynomialMethod.exists_forall_exists_rank_le_hammingDist_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialMethod.exists_forall_exists_rank_le_hammingDist_le

-- Lemma 2.1: the lemma of Croot, Lev and Pach.
#check TopComb.PolynomialMethod.rank_eval_add_le

/-- info: 'TopComb.PolynomialMethod.rank_eval_add_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialMethod.rank_eval_add_le

-- Section 2: the dimension of the space of reduced polynomials of bounded degree.
#check TopComb.PolynomialMethod.finrank_reducedPolynomials

/-- info: 'TopComb.PolynomialMethod.finrank_reducedPolynomials' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialMethod.finrank_reducedPolynomials

-- Claim 2.2: the number of the reduced monomials of almost full degree.
#check TopComb.PolynomialMethod.exists_le_monomialCount

/-- info: 'TopComb.PolynomialMethod.exists_le_monomialCount' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialMethod.exists_le_monomialCount

-- Proof of Theorem 1.3: the Chernoff–Hoeffding bound for degrees below the middle.
#check TopComb.PolynomialMethod.exists_monomialCount_le

/-- info: 'TopComb.PolynomialMethod.exists_monomialCount_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialMethod.exists_monomialCount_le

-- Claim 2.3: approximation of a vector by an element of a subspace.
#check TopComb.exists_mem_card_repr_ne_le

/-- info: 'TopComb.exists_mem_card_repr_ne_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_card_repr_ne_le

-- Corollary 2.4: approximation of a function by a polynomial.
#check TopComb.PolynomialMethod.exists_mem_reducedPolynomials_card_ne_le

/-- info: 'TopComb.PolynomialMethod.exists_mem_reducedPolynomials_card_ne_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialMethod.exists_mem_reducedPolynomials_card_ne_le
