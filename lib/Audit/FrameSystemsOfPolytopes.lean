import TopComb.Polytopes.ObjectiveOrientations

/-! # Axiom audit of the library: k-systems of simple polytopes

Source: M. Joswig, V. Kaibel, F. Körner, *On the k-systems of a simple polytope*,
arXiv:math/0012204. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/FrameSystemsOfPolytopes.lean`. The file imports only the modules of
the results it checks, not the root `TopComb`. -/

open TopComb.Polytopes

-- Section 2, the faces are a k-system.
#check isFrameSystem_kFaceVertexSets

/-- info:
  'TopComb.Polytopes.isFrameSystem_kFaceVertexSets'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isFrameSystem_kFaceVertexSets

-- Section 2, linear functions.
#check isObjectiveOrientation_of_linearMap

/-- info:
  'TopComb.Polytopes.isObjectiveOrientation_of_linearMap'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isObjectiveOrientation_of_linearMap

-- Section 2, orientations with one sink on every face.
#check exists_isObjectiveOrientation

/-- info:
  'TopComb.Polytopes.exists_isObjectiveOrientation'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.exists_isObjectiveOrientation

-- Section 2, the sum in terms of the in-degrees.
#check frameSum_eq_sum_indegreeCount

/-- info:
  'TopComb.Polytopes.frameSum_eq_sum_indegreeCount'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.frameSum_eq_sum_indegreeCount

-- Section 2, the sums and Kalai's sum.
#check sum_frameSum

/-- info:
  'TopComb.Polytopes.sum_frameSum'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.sum_frameSum

-- Theorem 1, inequality (1).
#check IsFrameSystem.ncard_le_faceCount

/-- info:
  'TopComb.Polytopes.IsFrameSystem.ncard_le_faceCount'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsFrameSystem.ncard_le_faceCount

-- Theorem 1, equality in (1).
#check IsFrameSystem.ncard_eq_faceCount_iff

/-- info:
  'TopComb.Polytopes.IsFrameSystem.ncard_eq_faceCount_iff'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsFrameSystem.ncard_eq_faceCount_iff

-- Theorem 1, inequality (2).
#check faceCount_le_frameSum

/-- info:
  'TopComb.Polytopes.faceCount_le_frameSum'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.faceCount_le_frameSum

-- Theorem 1, equality in (2).
#check faceCount_eq_frameSum_iff

/-- info:
  'TopComb.Polytopes.faceCount_eq_frameSum_iff'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.faceCount_eq_frameSum_iff

-- Theorem 1 for families of sets of vertices.
#check IsSimpleFaceSystem.eq_regularPart

/-- info:
  'TopComb.Polytopes.IsSimpleFaceSystem.eq_regularPart'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsSimpleFaceSystem.eq_regularPart

-- Corollary 2.
#check IsFrameSystem.eq_kFaceVertexSets_iff_forall_ncard_le

/-- info:
  'TopComb.Polytopes.IsFrameSystem.eq_kFaceVertexSets_iff_forall_ncard_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsFrameSystem.eq_kFaceVertexSets_iff_forall_ncard_le

-- Corollary 3, the first case.
#check IsFrameSystem.eq_kFaceVertexSets_iff_exists_frameSum_eq

/-- info:
  'TopComb.Polytopes.IsFrameSystem.eq_kFaceVertexSets_iff_exists_frameSum_eq'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsFrameSystem.eq_kFaceVertexSets_iff_exists_frameSum_eq

-- Corollary 3, the second case.
#check IsFrameSystem.ne_kFaceVertexSets_iff_exists_ncard_lt

/-- info:
  'TopComb.Polytopes.IsFrameSystem.ne_kFaceVertexSets_iff_exists_ncard_lt'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsFrameSystem.ne_kFaceVertexSets_iff_exists_ncard_lt

-- Corollary 4, the first case.
#check isObjectiveOrientation_iff_exists_isFrameSystem

/-- info:
  'TopComb.Polytopes.isObjectiveOrientation_iff_exists_isFrameSystem'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isObjectiveOrientation_iff_exists_isFrameSystem

-- Corollary 4, the second case.
#check not_isObjectiveOrientation_iff_exists_frameSum_lt

/-- info:
  'TopComb.Polytopes.not_isObjectiveOrientation_iff_exists_frameSum_lt'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.not_isObjectiveOrientation_iff_exists_frameSum_lt

-- Section 2, the minimizers.
#check isObjectiveOrientation_iff_forall_frameSum_two_le

/-- info:
  'TopComb.Polytopes.isObjectiveOrientation_iff_forall_frameSum_two_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isObjectiveOrientation_iff_forall_frameSum_two_le

-- Theorem 5.
#check isObjectiveOrientation_of_twoFaces

/-- info:
  'TopComb.Polytopes.isObjectiveOrientation_of_twoFaces'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isObjectiveOrientation_of_twoFaces

-- Lemma 6.
#check exists_isKFace_two_sinks_of_two_sinks

/-- info:
  'TopComb.Polytopes.exists_isKFace_two_sinks_of_two_sinks'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.exists_isKFace_two_sinks_of_two_sinks

-- Lemma 6 for faces.
#check exists_isKFace_two_sinks

/-- info:
  'TopComb.Polytopes.exists_isKFace_two_sinks'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.exists_isKFace_two_sinks

-- Lemma 6 for graphs.
#check IsAcyclicOrientation.exists_two_sinks

/-- info:
  'TopComb.Polytopes.IsAcyclicOrientation.exists_two_sinks'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsAcyclicOrientation.exists_two_sinks
