import TopComb.MissingFaces.FlagSpheres
import TopComb.MissingFaces.SymmetricPolynomials

/-! # Axiom audit of the library: face numbers of complexes without large missing faces

These are the results of E. Nevo, *Remarks on missing faces and generalized lower bounds on face
numbers* (arXiv:0810.5487). Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/MissingFaces.lean`. The file imports only the modules of the results
it checks, not the root `TopComb`. -/

-- Theorem 1.1(a), (b), (c) and the inequality of Conjecture 1.2
#check TopComb.MissingFaces.MissingFaceClass.faceNumber_boundarySphere_le

/-- info: 'TopComb.MissingFaces.MissingFaceClass.faceNumber_boundarySphere_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MissingFaces.MissingFaceClass.faceNumber_boundarySphere_le

-- Theorem 1.1(b), the number of vertices
#check TopComb.MissingFaces.MissingFaceClass.le_faceNumber_zero

/-- info: 'TopComb.MissingFaces.MissingFaceClass.le_faceNumber_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MissingFaces.MissingFaceClass.le_faceNumber_zero

-- Theorem 1.1(d) and the case of equality of Conjecture 1.2
#check TopComb.MissingFaces.MissingFaceClass.faceNumber_eq_iff

/-- info: 'TopComb.MissingFaces.MissingFaceClass.faceNumber_eq_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MissingFaces.MissingFaceClass.faceNumber_eq_iff

-- The sphere `S(i, d)` is in the class `C(i, d)`
#check TopComb.MissingFaces.missingFaceClass_boundarySphere

/-- info: 'TopComb.MissingFaces.missingFaceClass_boundarySphere' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MissingFaces.missingFaceClass_boundarySphere

-- The bound and the case of equality for the face polynomials
#check TopComb.MissingFaces.IsCycleComplex.le_facePoly_and_isBoundaryJoin

/-- info: 'TopComb.MissingFaces.IsCycleComplex.le_facePoly_and_isBoundaryJoin' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MissingFaces.IsCycleComplex.le_facePoly_and_isBoundaryJoin

-- The face polynomials of joins of boundaries of simplices
#check TopComb.MissingFaces.facePoly_boundaryJoin

/-- info: 'TopComb.MissingFaces.facePoly_boundaryJoin' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MissingFaces.facePoly_boundaryJoin

-- The top homology and the missing faces of joins of boundaries of simplices
#check TopComb.MissingFaces.isCycleComplex_boundaryJoin

/-- info: 'TopComb.MissingFaces.isCycleComplex_boundaryJoin' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MissingFaces.isCycleComplex_boundaryJoin

-- The expansion that defines the generalized `g`-vector
#check TopComb.MissingFaces.IsSymmetric.sum_gVector

/-- info: 'TopComb.MissingFaces.IsSymmetric.sum_gVector' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MissingFaces.IsSymmetric.sum_gVector

-- The uniqueness of this expansion
#check TopComb.MissingFaces.gVector_sum

/-- info: 'TopComb.MissingFaces.gVector_sum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MissingFaces.gVector_sum

-- Proposition 1.6
#check TopComb.MissingFaces.IsSymmetric.gVector_succ_nonneg

/-- info: 'TopComb.MissingFaces.IsSymmetric.gVector_succ_nonneg' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MissingFaces.IsSymmetric.gVector_succ_nonneg

-- Proposition 4.1
#check TopComb.MissingFaces.IsSymmetric.gVector_mul_nonneg

/-- info: 'TopComb.MissingFaces.IsSymmetric.gVector_mul_nonneg' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MissingFaces.IsSymmetric.gVector_mul_nonneg

-- The face numbers of `S(1, d, n)`
#check TopComb.MissingFaces.faceNumber_flagSphere

/-- info: 'TopComb.MissingFaces.faceNumber_flagSphere' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MissingFaces.faceNumber_flagSphere

-- Two points form a homology sphere of dimension zero
#check TopComb.MissingFaces.isHomologySphere_pair

/-- info: 'TopComb.MissingFaces.isHomologySphere_pair' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MissingFaces.isHomologySphere_pair

-- Proposition 3.2
#check TopComb.MissingFaces.faceNumber_flagSphere_le_of_edges

/-- info: 'TopComb.MissingFaces.faceNumber_flagSphere_le_of_edges' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MissingFaces.faceNumber_flagSphere_le_of_edges
