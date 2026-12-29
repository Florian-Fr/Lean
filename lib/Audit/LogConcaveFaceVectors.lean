import TopComb.Polytopes.LogConcaveFaceVectors

/-! # Axiom audit of the library: log-concave f-vectors of cyclic polytopes

Source: L. Major, *Unimodality of f-vectors of cyclic polytopes*, arXiv:1106.4597. Each result is
checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular
on no `sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/LogConcaveFaceVectors.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`. -/

-- The theorem: the f-vectors of cyclic polytopes are log-concave.
#check TopComb.Polytopes.isLogConcaveUpTo_fVector_cyclicPolytope

/-- info: 'TopComb.Polytopes.isLogConcaveUpTo_fVector_cyclicPolytope' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isLogConcaveUpTo_fVector_cyclicPolytope

-- The f-vectors of cyclic polytopes are unimodal.
#check TopComb.Polytopes.isUnimodalUpTo_fVector_cyclicPolytope

/-- info: 'TopComb.Polytopes.isUnimodalUpTo_fVector_cyclicPolytope' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isUnimodalUpTo_fVector_cyclicPolytope

-- The f-vector with the entry `f_d = 1` at the end is unimodal.
#check TopComb.Polytopes.isUnimodalUpTo_succ_fVector_cyclicPolytope

/-- info: 'TopComb.Polytopes.isUnimodalUpTo_succ_fVector_cyclicPolytope' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isUnimodalUpTo_succ_fVector_cyclicPolytope

-- The f-vector that belongs to a log-concave h-vector is log-concave.
#check TopComb.FaceNumbers.isLogConcaveUpTo_binomialTransform

/-- info: 'TopComb.FaceNumbers.isLogConcaveUpTo_binomialTransform' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.isLogConcaveUpTo_binomialTransform

-- Simplicial complexes with log-concave h-vectors.
#check TopComb.FaceNumbers.isLogConcaveUpTo_augFaceCount

/-- info: 'TopComb.FaceNumbers.isLogConcaveUpTo_augFaceCount' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.isLogConcaveUpTo_augFaceCount

-- Simplicial complexes with log-concave h-vectors have unimodal f-vectors.
#check TopComb.FaceNumbers.isUnimodalUpTo_augFaceCount

/-- info: 'TopComb.FaceNumbers.isUnimodalUpTo_augFaceCount' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.isUnimodalUpTo_augFaceCount

-- The h-vectors of cyclic polytopes are log-concave.
#check TopComb.FaceNumbers.cyclicHNumber_mul_succ_le

/-- info: 'TopComb.FaceNumbers.cyclicHNumber_mul_succ_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceNumbers.cyclicHNumber_mul_succ_le
