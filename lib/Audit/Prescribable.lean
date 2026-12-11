import TopComb.Combinatorics.Colorful
import TopComb.Prescribable.Balanced
import TopComb.Prescribable.Exact
import TopComb.Spaces.Chessboard
import TopComb.Spaces.JoinLift

/-! # Axiom audit of the library: the basic spaces and prescribable dimensions

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/Prescribable.lean` (`scripts/verify.sh` runs every file of
`Audit/`). The file imports only the modules of the results it checks, not the root `TopComb`.

Comments cite the numbering of the paper a result first served ("Thm. 6.1", "Blueprint" for
arXiv:2612.02152, "[2609.10402, ...]"). -/

-- Lemma 2.3 (deleted-join lift), for Δ_N and for a complex K.
#check TopComb.exists_srMap_Sigma_of_Pi
#check TopComb.exists_srMap_SigmaK_of_PiK

/-- info: 'TopComb.exists_srMap_Sigma_of_Pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_srMap_Sigma_of_Pi

/-- info: 'TopComb.exists_srMap_SigmaK_of_PiK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_srMap_SigmaK_of_PiK

-- Colorful partitions with prescribed class sizes (proof of Thm 9.2), unconditional.
#check TopComb.exists_colorful

/-- info: 'TopComb.exists_colorful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_colorful

-- Purity of the chessboard complex.
#check TopComb.isPure_sigmaCx

/-- info: 'TopComb.isPure_sigmaCx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isPure_sigmaCx

-- Exact dimensions (Prescribable/Exact.lean; first used for arXiv:1702.05466): monotonicity in N,
-- padding, equivalence with the ≤-forms, the point-set form, continuous ⇒ affine, and the
-- restriction of 𝔖_r-maps along face inclusions of deleted joins.
#check TopComb.TopPrescribableAt.mono
#check TopComb.AffPrescribableAt.mono
#check TopComb.TopPrescribableEqAt.mono
#check TopComb.AffPrescribableEqAt.mono
#check TopComb.exists_pad
#check TopComb.topPrescribableEq_iff
#check TopComb.affPrescribableEq_iff
#check TopComb.affPrescribableEq_iff_points
#check TopComb.TopPrescribableEq.affPrescribableEq
#check TopComb.IsSrMap.comp_pushJ

/-- info: 'TopComb.TopPrescribableAt.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.TopPrescribableAt.mono

/-- info: 'TopComb.AffPrescribableAt.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.AffPrescribableAt.mono

/-- info: 'TopComb.TopPrescribableEqAt.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.TopPrescribableEqAt.mono

/-- info: 'TopComb.AffPrescribableEqAt.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.AffPrescribableEqAt.mono

/-- info: 'TopComb.exists_pad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_pad

/-- info: 'TopComb.topPrescribableEq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.topPrescribableEq_iff

/-- info: 'TopComb.affPrescribableEq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.affPrescribableEq_iff

/-- info: 'TopComb.affPrescribableEq_iff_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.affPrescribableEq_iff_points

/-- info: 'TopComb.TopPrescribableEq.affPrescribableEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.TopPrescribableEq.affPrescribableEq

/-- info: 'TopComb.IsSrMap.comp_pushJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsSrMap.comp_pushJ

-- The chessboard complex of a balanced tuple depends only on its sum (Prescribable/Balanced.lean).
#check TopComb.SigmaSet_eq_lower_of_balanced

/-- info: 'TopComb.SigmaSet_eq_lower_of_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SigmaSet_eq_lower_of_balanced
