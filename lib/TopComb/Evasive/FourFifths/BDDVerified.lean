module

public import TopComb.Evasive.FourFifths.BDDVerifiedRanges
public import TopComb.Evasive.FourFifths.BDDEndpointCore

@[expose] public section

namespace TopComb.Evasive.FourFifths.BDDSemantics
open TopComb.Evasive.FourFifths.Certificate
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem exists_satisfying_assignment (w : Base)
    (ho : ∀ i∈ones,w i=true) (hz : ∀ i∈zeros,w i=false)
    (ha : ∀ a∈arcs,w a.1=true→w a.2=true)
    (he : ∀ e∈equations,eqValue w e=0)
    (hc : ∀ c∈clauses,(∃ i∈c.1,w i=true) ∨ ∃ i∈c.2,w i=false) :
    ∃ a : Nat→Bool, ∀ i<38048, ClauseSat a (fastDb i) :=
  exists_satisfying_assignment_of_checks allN allC w ho hz ha he hc

/--
info: 'TopComb.Evasive.FourFifths.BDDSemantics.exists_satisfying_assignment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_satisfying_assignment

end TopComb.Evasive.FourFifths.BDDSemantics

