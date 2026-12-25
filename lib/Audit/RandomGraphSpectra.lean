import TopComb.Probability.RandomGraphSpectra

/-! # Axiom audit of the library: the spectra of random graphs with independent edges

Prints the main results and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/RandomGraphSpectra.lean`.

From F. Chung and M. Radcliffe, *On the spectra of general random graphs*, Electron. J. Combin. 18
(2011), no. 1, Paper 215. Bernstein's inequality for matrices follows J. A. Tropp, *User-friendly
tail bounds for sums of random matrices*, Found. Comput. Math. 12 (2012), 389–434. -/

#check TopComb.traceDivergence_nonneg

/-- info: 'TopComb.traceDivergence_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.traceDivergence_nonneg

#check TopComb.trace_exp_le_trace_exp

/-- info: 'TopComb.trace_exp_le_trace_exp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trace_exp_le_trace_exp

#check TopComb.exists_supporting_traceDivergence

/-- info: 'TopComb.exists_supporting_traceDivergence' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_supporting_traceDivergence

#check TopComb.integral_trace_exp_add_le

/-- info: 'TopComb.integral_trace_exp_add_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integral_trace_exp_add_le

#check TopComb.matrix_bernstein

/-- info: 'TopComb.matrix_bernstein' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.matrix_bernstein

#check TopComb.matrix_bernstein_sub_mean

/-- info: 'TopComb.matrix_bernstein_sub_mean' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.matrix_bernstein_sub_mean

#check TopComb.RandomGraphSpectra.bernstein_weighted

/-- info: 'TopComb.RandomGraphSpectra.bernstein_weighted' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraphSpectra.bernstein_weighted

#check TopComb.RandomGraphSpectra.adjacency_norm

/-- info: 'TopComb.RandomGraphSpectra.adjacency_norm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraphSpectra.adjacency_norm

#check TopComb.RandomGraphSpectra.adjacency_eigenvalues

/-- info: 'TopComb.RandomGraphSpectra.adjacency_eigenvalues' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraphSpectra.adjacency_eigenvalues

#check TopComb.RandomGraphSpectra.laplacian_norm

/-- info: 'TopComb.RandomGraphSpectra.laplacian_norm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraphSpectra.laplacian_norm

#check TopComb.RandomGraphSpectra.laplacian_eigenvalues

/-- info: 'TopComb.RandomGraphSpectra.laplacian_eigenvalues' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraphSpectra.laplacian_eigenvalues

#check TopComb.RandomGraphSpectra.simpleGraph_adjacency_eigenvalues

/-- info: 'TopComb.RandomGraphSpectra.simpleGraph_adjacency_eigenvalues' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraphSpectra.simpleGraph_adjacency_eigenvalues

#check TopComb.RandomGraphSpectra.simpleGraph_laplacian_eigenvalues

/-- info: 'TopComb.RandomGraphSpectra.simpleGraph_laplacian_eigenvalues' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraphSpectra.simpleGraph_laplacian_eigenvalues
