import TopComb.Convex.VolumeHelly

/-! # Axiom audit of the library: Helly's theorem with volumes

Source: M. Naszódi, *Proof of a conjecture of Bárány, Katchalski and Pach*, arXiv:1503.07491. Each
result is checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/VolumeHelly.lean`. The file imports only the modules of the results it checks, not the root
`TopComb`. -/

open TopComb

-- Theorem 1.1
#check exists_subfamily_volume_sInter_le

/-- info:
  'TopComb.exists_subfamily_volume_sInter_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_subfamily_volume_sInter_le

-- Theorem 1.1 for indexed families, with a sharper bound
#check exists_card_le_volume_biInter_le

/-- info:
  'TopComb.exists_card_le_volume_biInter_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_card_le_volume_biInter_le

-- The number `2d` is optimal
#check volume_iInter_cubeHalfSpace_eq_top

/-- info:
  'TopComb.volume_iInter_cubeHalfSpace_eq_top'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.volume_iInter_cubeHalfSpace_eq_top

-- The cube has positive and finite volume
#check volume_iInter_cubeHalfSpace_pos_and_lt_top

/-- info:
  'TopComb.volume_iInter_cubeHalfSpace_pos_and_lt_top'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.volume_iInter_cubeHalfSpace_pos_and_lt_top

-- Lemma 1.3, uniqueness of the ellipsoid of largest volume
#check existsUnique_isMaxInscribedEllipsoid

/-- info:
  'TopComb.existsUnique_isMaxInscribedEllipsoid'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_isMaxInscribedEllipsoid

-- Lemma 1.3, contact points
#check isMaxInscribedEllipsoid_closedBall_iff

/-- info:
  'TopComb.isMaxInscribedEllipsoid_closedBall_iff'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMaxInscribedEllipsoid_closedBall_iff

-- Lemma 1.4
#check IsContactDecomposition.exists_orthonormalBasis_mem_span

/-- info:
  'TopComb.IsContactDecomposition.exists_orthonormalBasis_mem_span'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsContactDecomposition.exists_orthonormalBasis_mem_span

-- Claim 3.1
#check IsContactDecomposition.exists_trace_div_le_inner

/-- info:
  'TopComb.IsContactDecomposition.exists_trace_div_le_inner'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsContactDecomposition.exists_trace_div_le_inner

-- The choice of the contact points
#check IsContactDecomposition.exists_card_le_volume_polar_le

/-- info:
  'TopComb.IsContactDecomposition.exists_card_le_volume_polar_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsContactDecomposition.exists_card_le_volume_polar_le

-- Finite volume and boundedness
#check isBounded_of_volume_ne_top

/-- info:
  'TopComb.isBounded_of_volume_ne_top'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isBounded_of_volume_ne_top
