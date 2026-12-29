import TopComb.AntichainCutsets.Hypergraphs
import TopComb.AntichainCutsets.SemimodularExamples

/-! # Axiom audit of the library: antichain cutsets of strongly connected posets

Source: S. Foldes, R. Woodroofe, *Antichain cutsets of strongly connected posets*,
arXiv:1109.5705. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/AntichainCutsets.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

open TopComb.AntichainCutsets

-- Theorem 1.
#check IsStronglyConnected.eq_or_disjoint

/-- info:
  'TopComb.AntichainCutsets.IsStronglyConnected.eq_or_disjoint'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntichainCutsets.IsStronglyConnected.eq_or_disjoint

-- Theorem 2.
#check IsStronglyConnected.exists_isGrading_forall_iff

/-- info:
  'TopComb.AntichainCutsets.IsStronglyConnected.exists_isGrading_forall_iff'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntichainCutsets.IsStronglyConnected.exists_isGrading_forall_iff

-- Theorem 5.
#check IsPairwiseLocallyStronglyConnected.eq_or_disjoint

/-- info:
  'TopComb.AntichainCutsets.IsPairwiseLocallyStronglyConnected.eq_or_disjoint'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntichainCutsets.IsPairwiseLocallyStronglyConnected.eq_or_disjoint

-- Theorem 6.
#check IsPairwiseLocallyStronglyConnected.isAntichainCutset_iff

/-- info:
  'TopComb.AntichainCutsets.IsPairwiseLocallyStronglyConnected.isAntichainCutset_iff'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntichainCutsets.IsPairwiseLocallyStronglyConnected.isAntichainCutset_iff

-- Theorem 2 for all gradings with values in a total order.
#check IsStronglyConnected.isAntichainCutset_iff

/-- info:
  'TopComb.AntichainCutsets.IsStronglyConnected.isAntichainCutset_iff'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntichainCutsets.IsStronglyConnected.isAntichainCutset_iff

-- Lemma 7.
#check IsStronglyConnected.ncard_sdiff_eq

/-- info:
  'TopComb.AntichainCutsets.IsStronglyConnected.ncard_sdiff_eq'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntichainCutsets.IsStronglyConnected.ncard_sdiff_eq

-- Corollary 8.
#check isGraded_Icc_of_isStronglyConnected

/-- info:
  'TopComb.AntichainCutsets.isGraded_Icc_of_isStronglyConnected'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntichainCutsets.isGraded_Icc_of_isStronglyConnected

-- Lemma 9.
#check exists_isGrading_of_isGraded_Icc

/-- info:
  'TopComb.AntichainCutsets.exists_isGrading_of_isGraded_Icc'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntichainCutsets.exists_isGrading_of_isGraded_Icc

-- Corollary 10, strongly connected posets.
#check IsStronglyConnected.exists_isGrading

/-- info:
  'TopComb.AntichainCutsets.IsStronglyConnected.exists_isGrading'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntichainCutsets.IsStronglyConnected.exists_isGrading

-- Corollary 10, pairwise-locally strongly connected posets.
#check IsPairwiseLocallyStronglyConnected.exists_isGrading

/-- info:
  'TopComb.AntichainCutsets.IsPairwiseLocallyStronglyConnected.exists_isGrading'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntichainCutsets.IsPairwiseLocallyStronglyConnected.exists_isGrading

-- Lemma 11.
#check isStronglyConnected_of_isConnectedPoset

/-- info:
  'TopComb.AntichainCutsets.isStronglyConnected_of_isConnectedPoset'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntichainCutsets.isStronglyConnected_of_isConnectedPoset

-- Proposition 3, semimodular lattices.
#check exists_isGrading_forall_iff_of_isUpperModularLattice

/-- info:
  'TopComb.AntichainCutsets.exists_isGrading_forall_iff_of_isUpperModularLattice'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntichainCutsets.exists_isGrading_forall_iff_of_isUpperModularLattice

-- Lemma 15.
#check isStronglyConnected_of_isELLabeling

/-- info:
  'TopComb.AntichainCutsets.isStronglyConnected_of_isELLabeling'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntichainCutsets.isStronglyConnected_of_isELLabeling

-- Proposition 3, graded EL-shellable posets.
#check isAntichainCutset_iff_of_isELLabeling

/-- info:
  'TopComb.AntichainCutsets.isAntichainCutset_iff_of_isELLabeling'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntichainCutsets.isAntichainCutset_iff_of_isELLabeling

-- Corollary 16.
#check isAntichainCutset_iff_of_isELLabeling_lattice

/-- info:
  'TopComb.AntichainCutsets.isAntichainCutset_iff_of_isELLabeling_lattice'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntichainCutsets.isAntichainCutset_iff_of_isELLabeling_lattice

-- Proposition 3, supersolvable lattices.
#check IsSupersolvableLattice.exists_isGrading_forall_iff

/-- info:
  'TopComb.AntichainCutsets.IsSupersolvableLattice.exists_isGrading_forall_iff'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntichainCutsets.IsSupersolvableLattice.exists_isGrading_forall_iff

-- Proposition 3, graded shellable posets.
#check isAntichainCutset_iff_of_isShellableFamily

/-- info:
  'TopComb.AntichainCutsets.isAntichainCutset_iff_of_isShellableFamily'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntichainCutsets.isAntichainCutset_iff_of_isShellableFamily

-- Proposition 3 and Corollary 18, Cohen–Macaulay posets.
#check exists_isGrading_forall_iff_of_isCohenMacaulay

/-- info:
  'TopComb.AntichainCutsets.exists_isGrading_forall_iff_of_isCohenMacaulay'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntichainCutsets.exists_isGrading_forall_iff_of_isCohenMacaulay

-- Corollary 18, pairwise-locally Cohen–Macaulay posets.
#check exists_isGrading_forall_iff_of_isCohenMacaulay_Icc

/-- info:
  'TopComb.AntichainCutsets.exists_isGrading_forall_iff_of_isCohenMacaulay_Icc'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntichainCutsets.exists_isGrading_forall_iff_of_isCohenMacaulay_Icc

-- Proposition 3, Bruhat orders.
#check BruhatPoset.isAntichainCutset_iff

/-- info:
  'TopComb.AntichainCutsets.BruhatPoset.isAntichainCutset_iff'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntichainCutsets.BruhatPoset.isAntichainCutset_iff

-- Theorem 22.
#check eq_or_disjoint_of_isExchangeConnected

/-- info:
  'TopComb.AntichainCutsets.eq_or_disjoint_of_isExchangeConnected'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntichainCutsets.eq_or_disjoint_of_isExchangeConnected

-- Corollary 23, shellable complexes.
#check eq_or_disjoint_of_isShellableFamily

/-- info:
  'TopComb.AntichainCutsets.eq_or_disjoint_of_isShellableFamily'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntichainCutsets.eq_or_disjoint_of_isShellableFamily

-- Corollary 23, Cohen–Macaulay complexes.
#check eq_or_disjoint_of_isCohenMacaulay

/-- info:
  'TopComb.AntichainCutsets.eq_or_disjoint_of_isCohenMacaulay'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntichainCutsets.eq_or_disjoint_of_isCohenMacaulay

-- Theorem 24.
#check isHypergraphExactTransversal_iff_of_coloring

/-- info:
  'TopComb.AntichainCutsets.isHypergraphExactTransversal_iff_of_coloring'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntichainCutsets.isHypergraphExactTransversal_iff_of_coloring

-- Boolean lattices.
#check isAntichainCutset_finset_iff

/-- info:
  'TopComb.AntichainCutsets.isAntichainCutset_finset_iff'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntichainCutsets.isAntichainCutset_finset_iff

-- Subspace lattices.
#check isAntichainCutset_submodule_iff

/-- info:
  'TopComb.AntichainCutsets.isAntichainCutset_submodule_iff'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntichainCutsets.isAntichainCutset_submodule_iff

-- Lattices of flats.
#check isAntichainCutset_flats_iff

/-- info:
  'TopComb.AntichainCutsets.isAntichainCutset_flats_iff'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntichainCutsets.isAntichainCutset_flats_iff
