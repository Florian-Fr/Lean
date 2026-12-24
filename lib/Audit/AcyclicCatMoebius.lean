import TopComb.AcyclicCat.HallTheorem
import TopComb.AcyclicCat.Moebius
import TopComb.Trisp.EulerCharacteristic

/-! # Axiom audit: Möbius functions of acyclic categories, Möbius inversion and Hall's theorem

Prints the main results of `AcyclicCat/Moebius.lean`, `AcyclicCat/HallTheorem.lean` and
`Trisp/EulerCharacteristic.lean` and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/AcyclicCatMoebius.lean`. -/

#check TopComb.AcyclicCat.IncidenceAlg.mul_apply_finsum
/--
info: 'TopComb.AcyclicCat.IncidenceAlg.mul_apply_finsum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.IncidenceAlg.mul_apply_finsum

#check TopComb.AcyclicCat.IncidenceAlg.convolution_assoc
/--
info: 'TopComb.AcyclicCat.IncidenceAlg.convolution_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.IncidenceAlg.convolution_assoc

#check TopComb.AcyclicCat.moebius_mul_zeta
/--
info: 'TopComb.AcyclicCat.moebius_mul_zeta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.moebius_mul_zeta

#check TopComb.AcyclicCat.zeta_mul_moebius
/--
info: 'TopComb.AcyclicCat.zeta_mul_moebius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.zeta_mul_moebius

#check TopComb.AcyclicCat.mul_zeta_eq_one_iff
/--
info: 'TopComb.AcyclicCat.mul_zeta_eq_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.mul_zeta_eq_one_iff

#check TopComb.AcyclicCat.zeta_mul_eq_one_iff
/--
info: 'TopComb.AcyclicCat.zeta_mul_eq_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.zeta_mul_eq_one_iff

#check TopComb.AcyclicCat.moebius_eq_neg_sum
/--
info: 'TopComb.AcyclicCat.moebius_eq_neg_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.moebius_eq_neg_sum

#check TopComb.AcyclicCat.moebius_eq_neg_sum'
/--
info: 'TopComb.AcyclicCat.moebius_eq_neg_sum'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.moebius_eq_neg_sum'

#check TopComb.AcyclicCat.moebius_eq_intCast
/--
info: 'TopComb.AcyclicCat.moebius_eq_intCast' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.moebius_eq_intCast

#check TopComb.AcyclicCat.moebius_prod
/--
info: 'TopComb.AcyclicCat.moebius_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.moebius_prod

#check TopComb.AcyclicCat.incidenceAlgEquiv
/--
info: 'TopComb.AcyclicCat.incidenceAlgEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.incidenceAlgEquiv

#check TopComb.AcyclicCat.moebius_eq_mu
/--
info: 'TopComb.AcyclicCat.moebius_eq_mu' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.moebius_eq_mu

#check TopComb.AcyclicCat.IncidenceAlg.toEnd
/--
info: 'TopComb.AcyclicCat.IncidenceAlg.toEnd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.IncidenceAlg.toEnd

#check TopComb.AcyclicCat.moebius_inversion
/--
info: 'TopComb.AcyclicCat.moebius_inversion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.moebius_inversion

#check TopComb.AcyclicCat.eq_moebius_iff_of_isTerminal
/--
info: 'TopComb.AcyclicCat.eq_moebius_iff_of_isTerminal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.eq_moebius_iff_of_isTerminal

#check TopComb.AcyclicCat.precompEquiv
/--
info: 'TopComb.AcyclicCat.precompEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.precompEquiv

#check TopComb.AcyclicCat.finsum_moebius_mul
/--
info: 'TopComb.AcyclicCat.finsum_moebius_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.finsum_moebius_mul

#check TopComb.AcyclicCat.moebius_eq_finsum_chains
/--
info: 'TopComb.AcyclicCat.moebius_eq_finsum_chains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.moebius_eq_finsum_chains

#check TopComb.AcyclicCat.moebius_eq_reducedTrispEulerChar
/--
info: 'TopComb.AcyclicCat.moebius_eq_reducedTrispEulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.moebius_eq_reducedTrispEulerChar

#check TopComb.AcyclicCat.moebius_factorisation
/--
info: 'TopComb.AcyclicCat.moebius_factorisation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.moebius_factorisation

#check TopComb.AcyclicCat.moebius_eq_reducedTrispEulerChar_interval
/--
info: 'TopComb.AcyclicCat.moebius_eq_reducedTrispEulerChar_interval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.moebius_eq_reducedTrispEulerChar_interval

#check TopComb.AcyclicCat.nerveIsoOfEquivalence
/--
info: 'TopComb.AcyclicCat.nerveIsoOfEquivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveIsoOfEquivalence

#check TopComb.AcyclicCat.mu_eq_reducedEulerChar
/--
info: 'TopComb.AcyclicCat.mu_eq_reducedEulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.mu_eq_reducedEulerChar

#check TopComb.AcyclicCat.mu_bot_top_eq_reducedEulerChar
/--
info: 'TopComb.AcyclicCat.mu_bot_top_eq_reducedEulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.mu_bot_top_eq_reducedEulerChar

#check TopComb.trispEulerChar_eq_of_iso
/--
info: 'TopComb.trispEulerChar_eq_of_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trispEulerChar_eq_of_iso

#check TopComb.trispEulerChar_nerve
/--
info: 'TopComb.trispEulerChar_nerve' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trispEulerChar_nerve

#check TopComb.reducedTrispEulerChar_nerve
/--
info: 'TopComb.reducedTrispEulerChar_nerve' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedTrispEulerChar_nerve
