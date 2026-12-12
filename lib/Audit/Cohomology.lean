import TopComb.Cohomology.DeRham.SingularComparison
import TopComb.Cohomology.DeRham.Theorem
import TopComb.Cohomology.Steenrod.Squares
import TopComb.Homotopy.Truncated
import TopComb.Cohomology.LieGroups.SpinHeight

/-! # Axiom audit of the library: cohomology and truncated types

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/Cohomology.lean` (`scripts/verify.sh` runs every file of
`Audit/`). The file imports only the modules of the results it checks, not the root `TopComb`.

Comments cite the numbering of the paper a result first served ("Thm. 6.1", "Blueprint" for
arXiv:2612.02152, "[2609.10402, ...]"). -/

-- [2609.10402, Lemma 20]: precomposition with an (r+1)-connected map is a bijection on homotopy
-- classes into an r-truncated target (Homotopy/Truncated.lean).
#check TopComb.Truncated.precomposition

/-- info: 'TopComb.Truncated.precomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Truncated.precomposition

-- Steenrod squares as cup-(q-i) squares: naturality, Sq^q x = x ⌣ x, Sq^i = 0 above the degree,
-- independence of the higher diagonals (Cohomology/Steenrod/Squares.lean).
#check TopComb.Geometry.CupOne.sq_natural
#check TopComb.Geometry.CupOne.sq_self
#check TopComb.Geometry.CupOne.sq_eq_zero_of_lt
#check TopComb.Geometry.CupOne.sq_eq_cupIWith

/-- info: 'TopComb.Geometry.CupOne.sq_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Geometry.CupOne.sq_natural

/-- info: 'TopComb.Geometry.CupOne.sq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Geometry.CupOne.sq_self

/-- info: 'TopComb.Geometry.CupOne.sq_eq_zero_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Geometry.CupOne.sq_eq_zero_of_lt

/-- info: 'TopComb.Geometry.CupOne.sq_eq_cupIWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Geometry.CupOne.sq_eq_cupIWith

-- De Rham's theorem for smooth singular cochains (Cohomology/DeRham/Theorem.lean).
#check TopComb.Geometry.DeRham.quasiIso_deRhamIntegration
#check TopComb.Geometry.DeRham.integration_bijective

/-- info: 'TopComb.Geometry.DeRham.quasiIso_deRhamIntegration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Geometry.DeRham.quasiIso_deRhamIntegration

/-- info: 'TopComb.Geometry.DeRham.integration_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Geometry.DeRham.integration_bijective

-- Integration takes wedge products to cup products (Cohomology/DeRham/SingularComparison.lean).
#check TopComb.Geometry.deRhamToSingular_wedge

/-- info: 'TopComb.Geometry.deRhamToSingular_wedge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Geometry.deRhamToSingular_wedge

-- The Spin class is the class of the Spin cover (Cohomology/LieGroups/SpinHeight.lean).
#check TopComb.Geometry.spinClass_eq

/-- info: 'TopComb.Geometry.spinClass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.spinClass_eq
