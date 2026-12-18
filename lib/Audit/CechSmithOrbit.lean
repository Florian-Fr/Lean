module

import TopComb.Cech.SmithTau
import TopComb.Cech.SmithOrbit

/-!
# Axiom audit for the Smith sequences, the isomorphism (7.6) and the ladder (7.8) in Čech cohomology

`Cech/SmithTau.lean` and `Cech/SmithOrbit.lean`: the sequences (3.8) and (7.5), the isomorphism
(7.6), the cohomology sequence of the triple `(X*, A* ∪ X^G, A*)` and the ladder (7.8) of Bredon,
*Introduction to Compact Transformation Groups*, Section III.7 (p. 143). Every guarded axiom list
is contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.Smith.injective_homologyMap_f_zero

/--
info: 'TopComb.Smith.injective_homologyMap_f_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.injective_homologyMap_f_zero

#check @TopComb.Smith.injective_smithCohomologyProjection_zero

/--
info: 'TopComb.Smith.injective_smithCohomologyProjection_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.injective_smithCohomologyProjection_zero

#check @TopComb.Smith.injective_smithTauCohomology_zero

/--
info: 'TopComb.Smith.injective_smithTauCohomology_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.injective_smithTauCohomology_zero

#check @TopComb.Cech.injective_colimMap

/--
info: 'TopComb.Cech.injective_colimMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_colimMap

#check @TopComb.Cech.smithTauDiagram

/--
info: 'TopComb.Cech.smithTauDiagram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithTauDiagram

#check @TopComb.Cech.smithSigmaInclusionDiagram

/--
info: 'TopComb.Cech.smithSigmaInclusionDiagram' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithSigmaInclusionDiagram

#check @TopComb.Cech.smithCohomologyTau

/--
info: 'TopComb.Cech.smithCohomologyTau' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologyTau

#check @TopComb.Cech.smithCohomologySigmaInclusion

/--
info: 'TopComb.Cech.smithCohomologySigmaInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologySigmaInclusion

#check @TopComb.Cech.smithTauConnectingDiagram

/--
info: 'TopComb.Cech.smithTauConnectingDiagram' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithTauConnectingDiagram

#check @TopComb.Cech.smithCohomologyTauConnecting

/--
info: 'TopComb.Cech.smithCohomologyTauConnecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologyTauConnecting

#check @TopComb.Cech.exact_smithCohomologyTau_sigmaInclusion

/--
info: 'TopComb.Cech.exact_smithCohomologyTau_sigmaInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_smithCohomologyTau_sigmaInclusion

#check @TopComb.Cech.exact_smithCohomologySigmaInclusion_tauConnecting

/--
info: 'TopComb.Cech.exact_smithCohomologySigmaInclusion_tauConnecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_smithCohomologySigmaInclusion_tauConnecting

#check @TopComb.Cech.exact_smithCohomologyTauConnecting_tau

/--
info: 'TopComb.Cech.exact_smithCohomologyTauConnecting_tau' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_smithCohomologyTauConnecting_tau

#check @TopComb.Cech.injective_smithCohomologyTau_zero

/--
info: 'TopComb.Cech.injective_smithCohomologyTau_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_smithCohomologyTau_zero

#check @TopComb.Cech.injective_smithCohomologyProjection_zero

/--
info: 'TopComb.Cech.injective_smithCohomologyProjection_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_smithCohomologyProjection_zero

#check @TopComb.exact_iso_conj

/--
info: 'TopComb.exact_iso_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_iso_conj

#check @TopComb.Smith.one_le_prime_sub_one

/--
info: 'TopComb.Smith.one_le_prime_sub_one' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.one_le_prime_sub_one

#check @TopComb.Smith.smithQuotientShortComplexMap

/--
info: 'TopComb.Smith.smithQuotientShortComplexMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithQuotientShortComplexMap

#check @TopComb.Smith.smithCohomologySigmaIso_inv_comp_projection

/--
info: 'TopComb.Smith.smithCohomologySigmaIso_inv_comp_projection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithCohomologySigmaIso_inv_comp_projection

#check @TopComb.Smith.cohomologyMap_zero

/--
info: 'TopComb.Smith.cohomologyMap_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyMap_zero

#check @TopComb.Smith.smithCohomologyInclusion_quotient

/--
info: 'TopComb.Smith.smithCohomologyInclusion_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithCohomologyInclusion_quotient

#check @TopComb.Smith.smithCohomologyConnecting_zero_fixed

/--
info: 'TopComb.Smith.smithCohomologyConnecting_zero_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithCohomologyConnecting_zero_fixed

#check @TopComb.Cech.GCovering.subnerve_rel_le

/--
info: 'TopComb.Cech.GCovering.subnerve_rel_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.subnerve_rel_le

#check @TopComb.Cech.regularFunctor

/--
info: 'TopComb.Cech.regularFunctor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.regularFunctor

#check @TopComb.Cech.isDirectedOrder_regular

/--
info: 'TopComb.Cech.isDirectedOrder_regular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isDirectedOrder_regular

#check @TopComb.Cech.nonempty_regular

/--
info: 'TopComb.Cech.nonempty_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_regular

#check @TopComb.Cech.isFiltered_regular

/--
info: 'TopComb.Cech.isFiltered_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isFiltered_regular

#check @TopComb.Cech.smithSigmaOrbitNatIso

/--
info: 'TopComb.Cech.smithSigmaOrbitNatIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithSigmaOrbitNatIso

#check @TopComb.Cech.smithSigmaOrbitCohomologyIso

/--
info: 'TopComb.Cech.smithSigmaOrbitCohomologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithSigmaOrbitCohomologyIso

#check @TopComb.Cech.toSmithCohomology_smithSigmaOrbitCohomologyIso_hom

/--
info: 'TopComb.Cech.toSmithCohomology_smithSigmaOrbitCohomologyIso_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toSmithCohomology_smithSigmaOrbitCohomologyIso_hom

#check @TopComb.Cech.orbitTripleProjectionDiagram

/--
info: 'TopComb.Cech.orbitTripleProjectionDiagram' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitTripleProjectionDiagram

#check @TopComb.Cech.orbitTripleRestrictionDiagram

/--
info: 'TopComb.Cech.orbitTripleRestrictionDiagram' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitTripleRestrictionDiagram

#check @TopComb.Cech.orbitTripleConnectingDiagram

/--
info: 'TopComb.Cech.orbitTripleConnectingDiagram' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitTripleConnectingDiagram

#check @TopComb.Cech.orbitProjectionDiagram

/--
info: 'TopComb.Cech.orbitProjectionDiagram' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitProjectionDiagram

#check @TopComb.Cech.orbitProjectionCohomology

/--
info: 'TopComb.Cech.orbitProjectionCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitProjectionCohomology

#check @TopComb.Cech.ι_orbitProjectionCohomology

/--
info: 'TopComb.Cech.ι_orbitProjectionCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_orbitProjectionCohomology

#check @TopComb.Cech.ι_orbitProjectionCohomology_assoc

/--
info: 'TopComb.Cech.ι_orbitProjectionCohomology_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_orbitProjectionCohomology_assoc

#check @TopComb.Cech.ι_orbitFixedCohomologyIsoRegular_hom

/--
info: 'TopComb.Cech.ι_orbitFixedCohomologyIsoRegular_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_orbitFixedCohomologyIsoRegular_hom

#check @TopComb.Cech.ι_orbitFixedCohomologyIsoRegular_hom_assoc

/--
info: 'TopComb.Cech.ι_orbitFixedCohomologyIsoRegular_hom_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_orbitFixedCohomologyIsoRegular_hom_assoc

#check @TopComb.Cech.fixedPointsCohomologyIsoRegular

/--
info: 'TopComb.Cech.fixedPointsCohomologyIsoRegular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPointsCohomologyIsoRegular

#check @TopComb.Cech.ι_fixedPointsCohomologyIsoRegular_hom

/--
info: 'TopComb.Cech.ι_fixedPointsCohomologyIsoRegular_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_fixedPointsCohomologyIsoRegular_hom

#check @TopComb.Cech.ι_fixedPointsCohomologyIsoRegular_hom_assoc

/--
info: 'TopComb.Cech.ι_fixedPointsCohomologyIsoRegular_hom_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_fixedPointsCohomologyIsoRegular_hom_assoc

#check @TopComb.Cech.orbitTripleProjection

/--
info: 'TopComb.Cech.orbitTripleProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitTripleProjection

#check @TopComb.Cech.orbitTripleRestriction

/--
info: 'TopComb.Cech.orbitTripleRestriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitTripleRestriction

#check @TopComb.Cech.orbitTripleConnecting

/--
info: 'TopComb.Cech.orbitTripleConnecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitTripleConnecting

#check @TopComb.Cech.ι_orbitTripleProjection

/--
info: 'TopComb.Cech.ι_orbitTripleProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_orbitTripleProjection

#check @TopComb.Cech.ι_orbitTripleProjection_assoc

/--
info: 'TopComb.Cech.ι_orbitTripleProjection_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_orbitTripleProjection_assoc

#check @TopComb.Cech.ι_orbitTripleRestriction

/--
info: 'TopComb.Cech.ι_orbitTripleRestriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_orbitTripleRestriction

#check @TopComb.Cech.ι_orbitTripleRestriction_assoc

/--
info: 'TopComb.Cech.ι_orbitTripleRestriction_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_orbitTripleRestriction_assoc

#check @TopComb.Cech.ι_orbitTripleConnecting

/--
info: 'TopComb.Cech.ι_orbitTripleConnecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_orbitTripleConnecting

#check @TopComb.Cech.ι_orbitTripleConnecting_assoc

/--
info: 'TopComb.Cech.ι_orbitTripleConnecting_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_orbitTripleConnecting_assoc

#check @TopComb.Cech.exact_orbitTripleProjection_restriction

/--
info: 'TopComb.Cech.exact_orbitTripleProjection_restriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_orbitTripleProjection_restriction

#check @TopComb.Cech.exact_orbitTripleRestriction_connecting

/--
info: 'TopComb.Cech.exact_orbitTripleRestriction_connecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_orbitTripleRestriction_connecting

#check @TopComb.Cech.exact_orbitTripleConnecting_projection

/--
info: 'TopComb.Cech.exact_orbitTripleConnecting_projection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_orbitTripleConnecting_projection

#check @TopComb.Cech.injective_orbitTripleProjection_zero

/--
info: 'TopComb.Cech.injective_orbitTripleProjection_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_orbitTripleProjection_zero

#check @TopComb.Cech.toSmithCohomology_smithCohomologyProjection

/--
info: 'TopComb.Cech.toSmithCohomology_smithCohomologyProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toSmithCohomology_smithCohomologyProjection

#check @TopComb.Cech.toSmithCohomology_smithCohomologyProjection_assoc

/--
info: 'TopComb.Cech.toSmithCohomology_smithCohomologyProjection_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toSmithCohomology_smithCohomologyProjection_assoc

#check @TopComb.Cech.smithFixedInr

/--
info: 'TopComb.Cech.smithFixedInr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithFixedInr

#check @TopComb.Cech.ι_smithSigmaOrbitCohomologyIso_inv

/--
info: 'TopComb.Cech.ι_smithSigmaOrbitCohomologyIso_inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_smithSigmaOrbitCohomologyIso_inv

#check @TopComb.Cech.ι_smithSigmaOrbitCohomologyIso_inv_assoc

/--
info: 'TopComb.Cech.ι_smithSigmaOrbitCohomologyIso_inv_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_smithSigmaOrbitCohomologyIso_inv_assoc

#check @TopComb.Cech.orbitTripleProjection_comp_orbitProjectionCohomology

/--
info: 'TopComb.Cech.orbitTripleProjection_comp_orbitProjectionCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitTripleProjection_comp_orbitProjectionCohomology

#check @TopComb.Cech.orbitTripleRestriction_comp_smithFixedInr

/--
info: 'TopComb.Cech.orbitTripleRestriction_comp_smithFixedInr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitTripleRestriction_comp_smithFixedInr

#check @TopComb.Cech.orbitTripleConnecting_comp_smithSigmaOrbitCohomologyIso_inv

/--
info: 'TopComb.Cech.orbitTripleConnecting_comp_smithSigmaOrbitCohomologyIso_inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitTripleConnecting_comp_smithSigmaOrbitCohomologyIso_inv
