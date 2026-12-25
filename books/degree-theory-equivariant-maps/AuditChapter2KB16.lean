import KushkuleyBalanov.Chapter2.PrintedForm
import KushkuleyBalanov.Chapter2.MaximalTorusComparison

/-! The statements of Theorem 2.1 and its corollaries for locally and globally connected fixed sets,
and of Corollary 2.9 for compact Lie groups: each `#print axioms` is guarded. -/

#check @KushkuleyBalanov.ConnectedUpToDim
/-- info: 'KushkuleyBalanov.ConnectedUpToDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.ConnectedUpToDim

#check @KushkuleyBalanov.ConnectedUpToDim.of_isENR
/-- info: 'KushkuleyBalanov.ConnectedUpToDim.of_isENR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.ConnectedUpToDim.of_isENR

#check @KushkuleyBalanov.ConnectedUpToDim.exists_bound
/-- info: 'KushkuleyBalanov.ConnectedUpToDim.exists_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.ConnectedUpToDim.exists_bound

#check @KushkuleyBalanov.nonempty_fixed_stabilizer
/-- info: 'KushkuleyBalanov.nonempty_fixed_stabilizer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.nonempty_fixed_stabilizer

#check @KushkuleyBalanov.exists_bound_of_connectedUpToDim
/-- info: 'KushkuleyBalanov.exists_bound_of_connectedUpToDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_bound_of_connectedUpToDim

#check @KushkuleyBalanov.theorem_2_1_prime_connected
/-- info: 'KushkuleyBalanov.theorem_2_1_prime_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_2_1_prime_connected

#check @KushkuleyBalanov.theorem_2_1_connected_dvd
/-- info: 'KushkuleyBalanov.theorem_2_1_connected_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_2_1_connected_dvd

#check @KushkuleyBalanov.theorem_2_1_connected
/-- info: 'KushkuleyBalanov.theorem_2_1_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_2_1_connected

#check @KushkuleyBalanov.corollary_2_2_connected
/-- info: 'KushkuleyBalanov.corollary_2_2_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_2_connected

#check @KushkuleyBalanov.corollary_2_1_connected
/-- info: 'KushkuleyBalanov.corollary_2_1_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_1_connected

#check @KushkuleyBalanov.isCoprime_degree_connected
/-- info: 'KushkuleyBalanov.isCoprime_degree_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.isCoprime_degree_connected

#check @KushkuleyBalanov.corollary_2_8_connected
/-- info: 'KushkuleyBalanov.corollary_2_8_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_8_connected

#check @KushkuleyBalanov.finite_stabilizers_subgroup
/-- info: 'KushkuleyBalanov.finite_stabilizers_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.finite_stabilizers_subgroup

#check @KushkuleyBalanov.corollary_2_9_torus
/-- info: 'KushkuleyBalanov.corollary_2_9_torus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_9_torus

#check @KushkuleyBalanov.corollary_2_9_maximalTorus
/-- info: 'KushkuleyBalanov.corollary_2_9_maximalTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_9_maximalTorus

#check @KushkuleyBalanov.corollary_2_9_lieRank
/-- info: 'KushkuleyBalanov.corollary_2_9_lieRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.corollary_2_9_lieRank

#check @KushkuleyBalanov.orthogonalSphereAction
/-- info: 'KushkuleyBalanov.orthogonalSphereAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.orthogonalSphereAction

#check @KushkuleyBalanov.exists_degree_ne_of_transitive
/-- info: 'KushkuleyBalanov.exists_degree_ne_of_transitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_degree_ne_of_transitive
