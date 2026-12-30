import TopComb.GraphDiagrams.Theorems

/-! # Metric graph distance diagrams and their finite CW models -/

#check TopComb.GraphDiagrams.finite_graph
/-- info: 'TopComb.GraphDiagrams.finite_graph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDiagrams.finite_graph

#check TopComb.GraphDiagrams.Next.unique
/-- info: 'TopComb.GraphDiagrams.Next.unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDiagrams.Next.unique

#check TopComb.GraphDiagrams.exists_next
/-- info: 'TopComb.GraphDiagrams.exists_next' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDiagrams.exists_next

#check TopComb.GraphDiagrams.sublevel_segment
/-- info: 'TopComb.GraphDiagrams.sublevel_segment' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDiagrams.sublevel_segment

#check TopComb.GraphDiagrams.sublevel_subdivision
/-- info: 'TopComb.GraphDiagrams.sublevel_subdivision' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDiagrams.sublevel_subdivision

#check TopComb.GraphDiagrams.Subdivision.finite_verts
/-- info: 'TopComb.GraphDiagrams.Subdivision.finite_verts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDiagrams.Subdivision.finite_verts

#check TopComb.GraphDiagrams.Subdivision.Piece.eq_of_same
/-- info: 'TopComb.GraphDiagrams.Subdivision.Piece.eq_of_same' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDiagrams.Subdivision.Piece.eq_of_same

#check TopComb.GraphDiagrams.Subdivision.cover
/-- info: 'TopComb.GraphDiagrams.Subdivision.cover' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDiagrams.Subdivision.cover

#check TopComb.GraphDiagrams.Subdivision.injective
/-- info: 'TopComb.GraphDiagrams.Subdivision.injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDiagrams.Subdivision.injective

#check TopComb.GraphDiagrams.Subdivision.onto
/-- info: 'TopComb.GraphDiagrams.Subdivision.onto' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDiagrams.Subdivision.onto

#check TopComb.GraphDiagrams.Subdivision.finiteCW
/-- info: 'TopComb.GraphDiagrams.Subdivision.finiteCW' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDiagrams.Subdivision.finiteCW

#check TopComb.GraphDiagrams.finite_parameters
/-- info: 'TopComb.GraphDiagrams.finite_parameters' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDiagrams.finite_parameters

#check TopComb.GraphDiagrams.lower_cw
/-- info: 'TopComb.GraphDiagrams.lower_cw' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDiagrams.lower_cw

#check TopComb.GraphDiagrams.upper_cw
/-- info: 'TopComb.GraphDiagrams.upper_cw' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDiagrams.upper_cw

#check TopComb.GraphDiagrams.band_cw
/-- info: 'TopComb.GraphDiagrams.band_cw' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDiagrams.band_cw

#check TopComb.GraphDiagrams.pair_finite
/-- info: 'TopComb.GraphDiagrams.pair_finite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDiagrams.pair_finite

#check TopComb.GraphDiagrams.extended_finite
/-- info: 'TopComb.GraphDiagrams.extended_finite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDiagrams.extended_finite

#check TopComb.GraphDiagrams.Network.bound
/-- info: 'TopComb.GraphDiagrams.Network.bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDiagrams.Network.bound

#check TopComb.GraphDiagrams.Network.sweep_finite
/-- info: 'TopComb.GraphDiagrams.Network.sweep_finite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDiagrams.Network.sweep_finite

#check TopComb.GraphDiagrams.Network.sweep_distance
/-- info: 'TopComb.GraphDiagrams.Network.sweep_distance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDiagrams.Network.sweep_distance

#check TopComb.GraphDiagrams.Network.radial_finite
/-- info: 'TopComb.GraphDiagrams.Network.radial_finite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDiagrams.Network.radial_finite

#check TopComb.GraphDiagrams.Network.basepoints
/-- info: 'TopComb.GraphDiagrams.Network.basepoints' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDiagrams.Network.basepoints

#check TopComb.GraphDiagrams.Network.local_mono
/-- info: 'TopComb.GraphDiagrams.Network.local_mono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDiagrams.Network.local_mono
