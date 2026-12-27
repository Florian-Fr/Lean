import TopComb.AbstractConvexity.BoxTverberg
import TopComb.AbstractConvexity.Breadth
import TopComb.AbstractConvexity.StrongColorful
import TopComb.AbstractConvexity.TverbergCounterexampleRadon

/-! # Axiom audit of the library: Strong invariants and Tverberg numbers in convexity spaces

Source: M. Cho, A. F. Holmsen, A. Jung, H. Liu, *Strong invariants and Tverberg numbers in
convexity spaces*, arXiv:2607.29403. Each result is checked to depend on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env
lean -DwarningAsError=true Audit/StrongInvariants.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Theorem 3.4: ten equivalent conditions.
#check TopComb.AbstractConvexity.strongInvariants_tfae

/-- info: 'TopComb.AbstractConvexity.strongInvariants_tfae' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.strongInvariants_tfae

-- Theorem 1.1.
#check TopComb.AbstractConvexity.strongInvariants_eq

/-- info: 'TopComb.AbstractConvexity.strongInvariants_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.strongInvariants_eq

-- Theorem 3.7.
#check TopComb.AbstractConvexity.VCDimLE.partitionBound

/-- info: 'TopComb.AbstractConvexity.VCDimLE.partitionBound' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.VCDimLE.partitionBound

-- Theorem 3.10.
#check TopComb.AbstractConvexity.breadth_eq_max

/-- info: 'TopComb.AbstractConvexity.breadth_eq_max' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.breadth_eq_max

-- Theorem 3.11.
#check TopComb.AbstractConvexity.helly_parameters_le

/-- info: 'TopComb.AbstractConvexity.helly_parameters_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.helly_parameters_le

-- Theorem 3.12.
#check TopComb.AbstractConvexity.helly_parameters_eq

/-- info: 'TopComb.AbstractConvexity.helly_parameters_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.helly_parameters_eq

-- Theorem 3.13.
#check TopComb.AbstractConvexity.VCDimLE.exists_transversal_iInter_hull_subset

/-- info: 'TopComb.AbstractConvexity.VCDimLE.exists_transversal_iInter_hull_subset'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.VCDimLE.exists_transversal_iInter_hull_subset

-- Theorem 3.14.
#check TopComb.AbstractConvexity.VCDimLE.exists_disjoint_transversals

/-- info: 'TopComb.AbstractConvexity.VCDimLE.exists_disjoint_transversals' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.VCDimLE.exists_disjoint_transversals

-- Theorem 3.15.
#check TopComb.AbstractConvexity.exists_transversal_iInter_hull_subset_of_hull_eq_univ

/-- info: 'TopComb.AbstractConvexity.exists_transversal_iInter_hull_subset_of_hull_eq_univ'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.exists_transversal_iInter_hull_subset_of_hull_eq_univ

-- Theorem 3.16.
#check TopComb.AbstractConvexity.exists_disjoint_transversals_of_hull_eq_univ

/-- info: 'TopComb.AbstractConvexity.exists_disjoint_transversals_of_hull_eq_univ'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.exists_disjoint_transversals_of_hull_eq_univ

-- Lemma 5.1 (1).
#check TopComb.AbstractConvexity.HellyBound.exists_centerpoint

/-- info: 'TopComb.AbstractConvexity.HellyBound.exists_centerpoint' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.HellyBound.exists_centerpoint

-- Lemma 5.2.
#check TopComb.Piercing.exists_pairwise_disjoint_epsNets

/-- info: 'TopComb.Piercing.exists_pairwise_disjoint_epsNets' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.exists_pairwise_disjoint_epsNets

-- Theorem 5.3.
#check TopComb.AbstractConvexity.IsSeparable.partitionBound

/-- info: 'TopComb.AbstractConvexity.IsSeparable.partitionBound' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.IsSeparable.partitionBound

-- Corollary 5.4.
#check TopComb.AbstractConvexity.IsSeparable.partitionBound_of_radonNumber_le

/-- info: 'TopComb.AbstractConvexity.IsSeparable.partitionBound_of_radonNumber_le'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.IsSeparable.partitionBound_of_radonNumber_le

-- The partition numbers of box convexity.
#check TopComb.AbstractConvexity.partitionNumber_boxConvexity_le

/-- info: 'TopComb.AbstractConvexity.partitionNumber_boxConvexity_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.partitionNumber_boxConvexity_le

-- Section 4: Radon number `4` and `r_t ≥ 3t - 1`.
#check TopComb.AbstractConvexity.exists_radonNumber_eq_four

/-- info: 'TopComb.AbstractConvexity.exists_radonNumber_eq_four' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.exists_radonNumber_eq_four
