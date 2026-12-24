import TopComb.Combinatorics.MatchingConnectivity

/-!
# Axiom audit for matching complexes of complete uniform hypergraphs

Theorem 4.1 of Björner, Lovász, Vrećica and Živaljević (1994).
-/

#check TopComb.MatchingConnectivity.mem_matchingPre
#check TopComb.MatchingConnectivity.connected_induce_powersetCard
#check TopComb.MatchingConnectivity.commonNbhd_eq
#check TopComb.MatchingConnectivity.isConnBelow_matchingPre
#check TopComb.MatchingConnectivity.connGE_matchingPre
#check TopComb.MatchingConnectivity.connGE_completeUniform

/--
info: 'TopComb.MatchingConnectivity.mem_matchingPre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatchingConnectivity.mem_matchingPre

/--
info: 'TopComb.MatchingConnectivity.connected_induce_powersetCard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatchingConnectivity.connected_induce_powersetCard

/--
info: 'TopComb.MatchingConnectivity.commonNbhd_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatchingConnectivity.commonNbhd_eq

/--
info: 'TopComb.MatchingConnectivity.isConnBelow_matchingPre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatchingConnectivity.isConnBelow_matchingPre

/--
info: 'TopComb.MatchingConnectivity.connGE_matchingPre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatchingConnectivity.connGE_matchingPre

/--
info: 'TopComb.MatchingConnectivity.connGE_completeUniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatchingConnectivity.connGE_completeUniform
