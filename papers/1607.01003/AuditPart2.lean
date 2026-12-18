import IntersectionPatterns.CyclicIntervals
import IntersectionPatterns.CyclicIntervalsTorus
import IntersectionPatterns.SchrijverCritical
import IntersectionPatterns.Spheres
import IntersectionPatterns.CyclicPolytopes
import IntersectionPatterns.StableKneser
import IntersectionPatterns.StableAverage
import IntersectionPatterns.CyclicGaps
import IntersectionPatterns.Cyclic

/-!
# Statement and axiom audit for arXiv:1607.01003: Example 4.9 and Sections 5–6

The indexed theorems use only the three foundational axioms listed in each guard. Sections 2–4
are audited in `Audit.lean`; each file imports only the modules it checks.
-/

#check IntersectionPatterns.AvgStable

#check IntersectionPatterns.maxGap

#check IntersectionPatterns.avgStableSets

#check IntersectionPatterns.avgStable_of_isStable

/--
info: 'IntersectionPatterns.avgStable_of_isStable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.avgStable_of_isStable

#check IntersectionPatterns.lemma_6_3

/--
info: 'IntersectionPatterns.lemma_6_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.lemma_6_3

#check IntersectionPatterns.lemma_6_4

/--
info: 'IntersectionPatterns.lemma_6_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.lemma_6_4

#check IntersectionPatterns.lemma_6_4_stretched

/--
info: 'IntersectionPatterns.lemma_6_4_stretched' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.lemma_6_4_stretched

#check IntersectionPatterns.theorem_6_5

/--
info: 'IntersectionPatterns.theorem_6_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.theorem_6_5

#check IntersectionPatterns.exists_avgStable_of_isColorfulTuple

/--
info: 'IntersectionPatterns.exists_avgStable_of_isColorfulTuple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.exists_avgStable_of_isColorfulTuple

#check IntersectionPatterns.exists_subset_hits

/--
info: 'IntersectionPatterns.exists_subset_hits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.exists_subset_hits

#check IntersectionPatterns.exists_erase_hits

/--
info: 'IntersectionPatterns.exists_erase_hits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.exists_erase_hits

#check IntersectionPatterns.avgStable_of_le_three

/--
info: 'IntersectionPatterns.avgStable_of_le_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.avgStable_of_le_three

#check IntersectionPatterns.Conjecture_6_1

#check IntersectionPatterns.conjecture_6_1_two

/--
info: 'IntersectionPatterns.conjecture_6_1_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.conjecture_6_1_two

#check IntersectionPatterns.conjecture_6_1_mul

/--
info: 'IntersectionPatterns.conjecture_6_1_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.conjecture_6_1_mul

#check IntersectionPatterns.conjecture_6_1_two_pow

/--
info: 'IntersectionPatterns.conjecture_6_1_two_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.conjecture_6_1_two_pow

#check IntersectionPatterns.conjecture_6_1_of_prime

/--
info: 'IntersectionPatterns.conjecture_6_1_of_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.conjecture_6_1_of_prime

#check IntersectionPatterns.isAlmostStable_of_isStable_two

/--
info: 'IntersectionPatterns.isAlmostStable_of_isStable_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.isAlmostStable_of_isStable_two

#check IntersectionPatterns.meunier_almostStable

/--
info: 'IntersectionPatterns.meunier_almostStable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.meunier_almostStable

#check IntersectionPatterns.theorem_6_2

/--
info: 'IntersectionPatterns.theorem_6_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.theorem_6_2

#check IntersectionPatterns.theorem_5_1_critical

/--
info: 'IntersectionPatterns.theorem_5_1_critical' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.theorem_5_1_critical

#check IntersectionPatterns.theorem_5_1_critical_graph

/--
info: 'IntersectionPatterns.theorem_5_1_critical_graph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.theorem_5_1_critical_graph

#check IntersectionPatterns.theorem_5_1_vertexCritical

/--
info: 'IntersectionPatterns.theorem_5_1_vertexCritical' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.theorem_5_1_vertexCritical

/-! ### Section 5: Kneser graphs of spheres -/

#check IntersectionPatterns.theorem_5_3

/--
info: 'IntersectionPatterns.theorem_5_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.theorem_5_3

#check IntersectionPatterns.theorem_5_3_cone_minNonfaces

/--
info: 'IntersectionPatterns.theorem_5_3_cone_minNonfaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.theorem_5_3_cone_minNonfaces

#check IntersectionPatterns.theorem_5_3_cone_embedding

/--
info: 'IntersectionPatterns.theorem_5_3_cone_embedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.theorem_5_3_cone_embedding

#check IntersectionPatterns.boundary_sphere

/--
info: 'IntersectionPatterns.boundary_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.boundary_sphere

#check IntersectionPatterns.theorem_5_3_polytope

/--
info: 'IntersectionPatterns.theorem_5_3_polytope' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.theorem_5_3_polytope

#check IntersectionPatterns.neighborly_simplicial

/--
info: 'IntersectionPatterns.neighborly_simplicial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.neighborly_simplicial

/-! ### Section 5: cyclic and neighborly polytopes, Theorem 5.1, Corollary 5.4 -/

#check IntersectionPatterns.cyclicPolytope_simplicial

/--
info: 'IntersectionPatterns.cyclicPolytope_simplicial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.cyclicPolytope_simplicial

#check IntersectionPatterns.cyclicPolytope_interior_nonempty

/--
info: 'IntersectionPatterns.cyclicPolytope_interior_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.cyclicPolytope_interior_nonempty

#check IntersectionPatterns.gale_evenness_criterion

/--
info: 'IntersectionPatterns.gale_evenness_criterion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.gale_evenness_criterion

#check IntersectionPatterns.cyclicPolytope_neighborly

/--
info: 'IntersectionPatterns.cyclicPolytope_neighborly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.cyclicPolytope_neighborly

#check IntersectionPatterns.cyclicPolytope_face_iff

/--
info: 'IntersectionPatterns.cyclicPolytope_face_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.cyclicPolytope_face_iff

#check IntersectionPatterns.section_5_minNonfaces

/--
info: 'IntersectionPatterns.section_5_minNonfaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.section_5_minNonfaces

#check IntersectionPatterns.section_5_stableKneser

/--
info: 'IntersectionPatterns.section_5_stableKneser' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.section_5_stableKneser

#check IntersectionPatterns.theorem_5_1_of_theorem_5_3

/--
info: 'IntersectionPatterns.theorem_5_1_of_theorem_5_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.theorem_5_1_of_theorem_5_3

#check IntersectionPatterns.theorem_5_1

/--
info: 'IntersectionPatterns.theorem_5_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.theorem_5_1

#check IntersectionPatterns.theorem_5_1_graph

/--
info: 'IntersectionPatterns.theorem_5_1_graph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.theorem_5_1_graph

#check IntersectionPatterns.corollary_5_4

/--
info: 'IntersectionPatterns.corollary_5_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.corollary_5_4

#check IntersectionPatterns.corollary_5_4_le_card

/--
info: 'IntersectionPatterns.corollary_5_4_le_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.corollary_5_4_le_card

#check IntersectionPatterns.corollary_5_4_cyclic

/--
info: 'IntersectionPatterns.corollary_5_4_cyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.corollary_5_4_cyclic

#check IntersectionPatterns.lemma_5_2

/--
info: 'IntersectionPatterns.lemma_5_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.lemma_5_2

#check IntersectionPatterns.OpenProblem_5_4

/-! ### Example 4.9: cyclic intervals -/

#check IntersectionPatterns.cycIntervals_subset_cyclicPolytope

/--
info: 'IntersectionPatterns.cycIntervals_subset_cyclicPolytope' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.cycIntervals_subset_cyclicPolytope

#check IntersectionPatterns.example_4_9_le

/--
info: 'IntersectionPatterns.example_4_9_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.example_4_9_le

#check IntersectionPatterns.example_4_9_ge

/--
info: 'IntersectionPatterns.example_4_9_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.example_4_9_ge

#check IntersectionPatterns.example_4_9

/--
info: 'IntersectionPatterns.example_4_9' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.example_4_9

#check IntersectionPatterns.example_4_9_kriz

/--
info: 'IntersectionPatterns.example_4_9_kriz' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.example_4_9_kriz

#check IntersectionPatterns.Screw.WinSupp

#check IntersectionPatterns.SolidTorus.vtxPt

#check IntersectionPatterns.SolidTorus.psi

#check IntersectionPatterns.Screw.eq_of_winSupp

/--
info: 'IntersectionPatterns.Screw.eq_of_winSupp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.Screw.eq_of_winSupp

#check IntersectionPatterns.Screw.exists_winSupp

/--
info: 'IntersectionPatterns.Screw.exists_winSupp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.Screw.exists_winSupp

#check IntersectionPatterns.SolidTorus.affineIndependent_bv

/--
info: 'IntersectionPatterns.SolidTorus.affineIndependent_bv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.SolidTorus.affineIndependent_bv

#check IntersectionPatterns.SolidTorus.nonempty_homeomorph_fib

/--
info: 'IntersectionPatterns.SolidTorus.nonempty_homeomorph_fib' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.SolidTorus.nonempty_homeomorph_fib

#check IntersectionPatterns.nonempty_homeomorph_closedBall

/--
info: 'IntersectionPatterns.nonempty_homeomorph_closedBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.nonempty_homeomorph_closedBall

#check IntersectionPatterns.exists_embedding_solidTorus

/--
info: 'IntersectionPatterns.exists_embedding_solidTorus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.exists_embedding_solidTorus

#check IntersectionPatterns.example_4_9_homeomorph

/--
info: 'IntersectionPatterns.example_4_9_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.example_4_9_homeomorph

#check IntersectionPatterns.example_4_9_embedding

/--
info: 'IntersectionPatterns.example_4_9_embedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.example_4_9_embedding

#check IntersectionPatterns.example_4_9_ge_of_odd

/--
info: 'IntersectionPatterns.example_4_9_ge_of_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.example_4_9_ge_of_odd

#check IntersectionPatterns.example_4_9_of_odd

/--
info: 'IntersectionPatterns.example_4_9_of_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IntersectionPatterns.example_4_9_of_odd
