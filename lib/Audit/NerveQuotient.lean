import TopComb.AcyclicCat.NerveQuotient
import TopComb.AcyclicCat.QuotientBooleanLattice
import TopComb.AcyclicCat.QuotientLevels

/-! # Axiom audit of the library: group actions on posets and the nerve of the quotient

Source: E. Babson and D. N. Kozlov, *Group actions on posets*, arXiv:math/0310055. Each result is
checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular
on no `sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/NerveQuotient.lean`. The file
imports only the modules of the results it checks, not the root `TopComb`. -/

-- Definition 2.2: the quotient is the colimit.
#check TopComb.AcyclicCat.isColimitQuotientCocone

/-- info: 'TopComb.AcyclicCat.isColimitQuotientCocone' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isColimitQuotientCocone

-- Section 2.2: the relation on the morphisms.
#check TopComb.AcyclicCat.orbitHomRel_iff_transGen

/-- info: 'TopComb.AcyclicCat.orbitHomRel_iff_transGen' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.orbitHomRel_iff_transGen

-- Proposition 3.1.
#check TopComb.AcyclicCat.quotientNerveMap_surjective

/-- info: 'TopComb.AcyclicCat.quotientNerveMap_surjective' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientNerveMap_surjective

-- The canonical map on vertices.
#check TopComb.AcyclicCat.quotientNerveMap_bijective_zero

/-- info: 'TopComb.AcyclicCat.quotientNerveMap_bijective_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientNerveMap_bijective_zero

-- Proposition 3.3.
#check TopComb.AcyclicCat.conditionR_iff_injective_of_le_one

/-- info: 'TopComb.AcyclicCat.conditionR_iff_injective_of_le_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.conditionR_iff_injective_of_le_one

-- Condition `(C_{t+1})` implies Condition `(C_t)`.
#check TopComb.AcyclicCat.ConditionC1At.of_succ

/-- info: 'TopComb.AcyclicCat.ConditionC1At.of_succ' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.ConditionC1At.of_succ

-- Theorem 3.4 for a fixed `t`.
#check TopComb.AcyclicCat.conditionC1At_iff_injective

/-- info: 'TopComb.AcyclicCat.conditionC1At_iff_injective' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.conditionC1At_iff_injective

-- Theorem 3.4 for all `t`.
#check TopComb.AcyclicCat.isIso_quotientNerveMap_iff_conditionC1

/-- info: 'TopComb.AcyclicCat.isIso_quotientNerveMap_iff_conditionC1' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isIso_quotientNerveMap_iff_conditionC1

-- Theorem 3.4 for the realizations.
#check TopComb.AcyclicCat.quotientNerveHomeomorph

/-- info: 'TopComb.AcyclicCat.quotientNerveHomeomorph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientNerveHomeomorph

-- Example 3.5.
#check TopComb.AcyclicCat.conditionC1At_evenAction_iff

/-- info: 'TopComb.AcyclicCat.conditionC1At_evenAction_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.conditionC1At_evenAction_iff

-- Proposition 3.6.
#check TopComb.AcyclicCat.ConditionSt.conditionC1

/-- info: 'TopComb.AcyclicCat.ConditionSt.conditionC1' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.ConditionSt.conditionC1

-- Example 3.7: Condition (S) for the Boolean lattice.
#check TopComb.AcyclicCat.isStFamily_permFinset_orderDual

/-- info: 'TopComb.AcyclicCat.isStFamily_permFinset_orderDual' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isStFamily_permFinset_orderDual

-- Proposition 3.8 1), Condition (C).
#check TopComb.AcyclicCat.ConditionC1.of_injective

/-- info: 'TopComb.AcyclicCat.ConditionC1.of_injective' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.ConditionC1.of_injective

-- Proposition 3.8 1), Condition (S).
#check TopComb.AcyclicCat.ConditionSt.of_injective

/-- info: 'TopComb.AcyclicCat.ConditionSt.of_injective' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.ConditionSt.of_injective

-- Proposition 3.8 2).
#check TopComb.AcyclicCat.conditionSt_underAction

/-- info: 'TopComb.AcyclicCat.conditionSt_underAction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.conditionSt_underAction

-- Proposition 3.8 3).
#check TopComb.AcyclicCat.StrongConditionSt.subgroup

/-- info: 'TopComb.AcyclicCat.StrongConditionSt.subgroup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.StrongConditionSt.subgroup

-- After Definition 3.10: actions on finite loopfree categories.
#check TopComb.AcyclicCat.HasAntichainOrbits.of_finite_objects

/-- info: 'TopComb.AcyclicCat.HasAntichainOrbits.of_finite_objects' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.HasAntichainOrbits.of_finite_objects

-- Proposition 3.11 for the simplicial sets.
#check TopComb.AcyclicCat.range_nerveMap_fixedInclusion

/-- info: 'TopComb.AcyclicCat.range_nerveMap_fixedInclusion' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.range_nerveMap_fixedInclusion

-- Proposition 3.11 for the realizations.
#check TopComb.AcyclicCat.range_toTop_nerveMap_fixedInclusion

/-- info: 'TopComb.AcyclicCat.range_toTop_nerveMap_fixedInclusion' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.range_toTop_nerveMap_fixedInclusion

-- Proposition 3.12.
#check TopComb.AcyclicCat.isAcyclicCat_quotientCat_iff

/-- info: 'TopComb.AcyclicCat.isAcyclicCat_quotientCat_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isAcyclicCat_quotientCat_iff

-- Condition (SR) and orbits of objects.
#check TopComb.AcyclicCat.ConditionSR.hasAntichainOrbits

/-- info: 'TopComb.AcyclicCat.ConditionSR.hasAntichainOrbits' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.ConditionSR.hasAntichainOrbits

-- Proposition 3.13.
#check TopComb.AcyclicCat.conditionSR_iff_isAcyclicCat

/-- info: 'TopComb.AcyclicCat.conditionSR_iff_isAcyclicCat' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.conditionSR_iff_isAcyclicCat

-- Condition (SRP).
#check TopComb.AcyclicCat.conditionSR_orderAction_iff

/-- info: 'TopComb.AcyclicCat.conditionSR_orderAction_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.conditionSR_orderAction_iff

-- Proposition 3.14, Condition (S).
#check TopComb.AcyclicCat.conditionSt_dual_bdAction

/-- info: 'TopComb.AcyclicCat.conditionSt_dual_bdAction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.conditionSt_dual_bdAction

-- Proposition 3.14, the isomorphism.
#check TopComb.AcyclicCat.isIso_quotientNerveMap_dual_bdAction

/-- info: 'TopComb.AcyclicCat.isIso_quotientNerveMap_dual_bdAction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isIso_quotientNerveMap_dual_bdAction

-- Proposition 3.14, the strong Condition (S) for the other direction.
#check TopComb.AcyclicCat.strongConditionSt_simplexPosetAction

/-- info: 'TopComb.AcyclicCat.strongConditionSt_simplexPosetAction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.strongConditionSt_simplexPosetAction

-- Proposition 3.14, the quotient is a partially ordered set.
#check TopComb.AcyclicCat.isThin_quotientCat_bdAction

/-- info: 'TopComb.AcyclicCat.isThin_quotientCat_bdAction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isThin_quotientCat_bdAction

-- The transfer.
#check TopComb.quotientTransfer

/-- info: 'TopComb.quotientTransfer' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientTransfer

-- The transfer and the projection.
#check TopComb.quotientTransfer_comp_orbitsπ

/-- info: 'TopComb.quotientTransfer_comp_orbitsπ' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientTransfer_comp_orbitsπ

-- The projection and the transfer.
#check TopComb.orbitsπ_comp_quotientTransfer

/-- info: 'TopComb.orbitsπ_comp_quotientTransfer' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitsπ_comp_quotientTransfer

-- The representation on the homology.
#check TopComb.ssetHomologyRep

/-- info: 'TopComb.ssetHomologyRep' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ssetHomologyRep

-- The homology of the quotient of a simplicial set.
#check TopComb.quotientHomologyEquiv

/-- info: 'TopComb.quotientHomologyEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientHomologyEquiv

-- Betti numbers of the quotient of a simplicial set.
#check TopComb.finrank_homology_orbitSSet

/-- info: 'TopComb.finrank_homology_orbitSSet' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_homology_orbitSSet

-- Finite-dimensional homology.
#check TopComb.finite_homology

/-- info: 'TopComb.finite_homology' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_homology

-- Proposition 4.1.
#check TopComb.AcyclicCat.finrank_homology_nerve_quotientCat

/-- info: 'TopComb.AcyclicCat.finrank_homology_nerve_quotientCat' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.finrank_homology_nerve_quotientCat

-- Proposition 4.1 for the invariant part of the homology.
#check TopComb.AcyclicCat.nonempty_homology_nerve_quotientCat_equiv

/-- info: 'TopComb.AcyclicCat.nonempty_homology_nerve_quotientCat_equiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nonempty_homology_nerve_quotientCat_equiv

-- The Euler characteristic of the quotient of a simplicial set.
#check TopComb.card_mul_trispEulerChar_orbitSSet

/-- info: 'TopComb.card_mul_trispEulerChar_orbitSSet' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_mul_trispEulerChar_orbitSSet

-- Proposition 4.2.
#check TopComb.AcyclicCat.card_mul_trispEulerChar_orbitSSet_nerve

/-- info: 'TopComb.AcyclicCat.card_mul_trispEulerChar_orbitSSet_nerve' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.card_mul_trispEulerChar_orbitSSet_nerve

-- Definition 4.3.
#check TopComb.AcyclicCat.nerveMoebius

/-- info: 'TopComb.AcyclicCat.nerveMoebius' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveMoebius

-- After Definition 4.3: the Möbius function by recursion.
#check TopComb.AcyclicCat.nerveMoebius_deletion

/-- info: 'TopComb.AcyclicCat.nerveMoebius_deletion' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveMoebius_deletion

-- Proposition 4.4.
#check TopComb.AcyclicCat.card_mul_nerveMoebius_quotientCat

/-- info: 'TopComb.AcyclicCat.card_mul_nerveMoebius_quotientCat' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.card_mul_nerveMoebius_quotientCat
