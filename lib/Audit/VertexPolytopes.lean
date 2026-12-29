import TopComb.VCDimension.VertexPolytopes

/-! # Axiom audit of the library: The VC dimension of polytopes with few vertices

Source: A. Kupavskii, *The VC-dimension of k-vertex d-polytopes*, arXiv:2004.04841. Each result is
checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/VertexPolytopes.lean`. The file imports only the modules of the results it checks, not the
root `TopComb`. -/

open TopComb

-- The upper bound, for `k ≥ 2`
#check VCDimension.card_le_of_isShattered_vertexPolytopes

/-- info:
  'TopComb.VCDimension.card_le_of_isShattered_vertexPolytopes'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VCDimension.card_le_of_isShattered_vertexPolytopes

-- The upper bound in terms of `VCDimLE`
#check VCDimension.vcDimLE_vertexPolytopes

/-- info:
  'TopComb.VCDimension.vcDimLE_vertexPolytopes'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VCDimension.vcDimLE_vertexPolytopes

-- The case `k = 1`
#check VCDimension.not_vcDimLE_zero_vertexPolytopes_one

/-- info:
  'TopComb.VCDimension.not_vcDimLE_zero_vertexPolytopes_one'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VCDimension.not_vcDimLE_zero_vertexPolytopes_one

-- The cases `k = 2` and `d = 1`
#check VCDimension.card_le_two_of_isShattered

/-- info:
  'TopComb.VCDimension.card_le_two_of_isShattered'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VCDimension.card_le_two_of_isShattered

-- Claim 1 for affinely independent points
#check VCDimension.mem_convexHull_iff_sign_det

/-- info:
  'TopComb.VCDimension.mem_convexHull_iff_sign_det'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VCDimension.mem_convexHull_iff_sign_det

-- Claim 1 for arbitrary points
#check VCDimension.exists_det_eq_zero_notMem_convexHull

/-- info:
  'TopComb.VCDimension.exists_det_eq_zero_notMem_convexHull'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VCDimension.exists_det_eq_zero_notMem_convexHull

-- The convex hull of `k` points described by signs
#check VCDimension.mem_convexHull_range_iff_exists_det

/-- info:
  'TopComb.VCDimension.mem_convexHull_range_iff_exists_det'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VCDimension.mem_convexHull_range_iff_exists_det

-- The number of sign patterns
#check RealAlg.ncard_signPatterns_le

/-- info:
  'TopComb.RealAlg.ncard_signPatterns_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealAlg.ncard_signPatterns_le
