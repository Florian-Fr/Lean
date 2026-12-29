import TopComb.SphereOfInfluence.Degrees

/-! # Axiom audit of the library: degrees in sphere-of-influence graphs

Source: M. Naszódi, J. Pach, K. Swanepoel, *Sphere-of-influence graphs in normed spaces*,
arXiv:1605.01872. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/SphereOfInfluence.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Definition 1: the radius is the smallest number with the defining property.
#check TopComb.SphereOfInfluence.isLeast_kthRadius

/-- info: 'TopComb.SphereOfInfluence.isLeast_kthRadius' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereOfInfluence.isLeast_kthRadius

-- Definition 1: adjacency in terms of the norm.
#check TopComb.SphereOfInfluence.sphereOfInfluenceGraph_adj_iff_norm

/-- info: 'TopComb.SphereOfInfluence.sphereOfInfluenceGraph_adj_iff_norm' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereOfInfluence.sphereOfInfluenceGraph_adj_iff_norm

-- Definition 2: the maximum is attained.
#check TopComb.SphereOfInfluence.isGreatest_centeredPackingNumber

/-- info: 'TopComb.SphereOfInfluence.isGreatest_centeredPackingNumber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereOfInfluence.isGreatest_centeredPackingNumber

-- After Definition 2: the volume bound.
#check TopComb.SphereOfInfluence.centeredPackingNumber_le_five_pow

/-- info: 'TopComb.SphereOfInfluence.centeredPackingNumber_le_five_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereOfInfluence.centeredPackingNumber_le_five_pow

-- Theorem 3: two vertices of small degree.
#check TopComb.SphereOfInfluence.exists_two_degree_lt

/-- info: 'TopComb.SphereOfInfluence.exists_two_degree_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereOfInfluence.exists_two_degree_lt

-- Theorem 3 for families in which every point occurs at most `k` times.
#check TopComb.SphereOfInfluence.exists_two_degree_lt_of_multiplicity_le

/-- info: 'TopComb.SphereOfInfluence.exists_two_degree_lt_of_multiplicity_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereOfInfluence.exists_two_degree_lt_of_multiplicity_le

-- Abstract: a vertex of degree less than `5 ^ d k`.
#check TopComb.SphereOfInfluence.exists_degree_lt_five_pow_mul

/-- info: 'TopComb.SphereOfInfluence.exists_degree_lt_five_pow_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereOfInfluence.exists_degree_lt_five_pow_mul

-- The theorem of Füredi and Loeb, the case `k = 1`.
#check TopComb.SphereOfInfluence.exists_degree_lt_centeredPackingNumber

/-- info: 'TopComb.SphereOfInfluence.exists_degree_lt_centeredPackingNumber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereOfInfluence.exists_degree_lt_centeredPackingNumber

-- Corollary 4: the number of edges.
#check TopComb.SphereOfInfluence.card_edgeFinset_le

/-- info: 'TopComb.SphereOfInfluence.card_edgeFinset_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereOfInfluence.card_edgeFinset_le

-- Corollary 4 for families in which every point occurs at most `k` times.
#check TopComb.SphereOfInfluence.card_edgeFinset_le_of_multiplicity_le

/-- info: 'TopComb.SphereOfInfluence.card_edgeFinset_le_of_multiplicity_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereOfInfluence.card_edgeFinset_le_of_multiplicity_le

-- Constant families have complete graphs.
#check TopComb.SphereOfInfluence.sphereOfInfluenceGraph_const

/-- info: 'TopComb.SphereOfInfluence.sphereOfInfluenceGraph_const' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereOfInfluence.sphereOfInfluenceGraph_const

-- Lemma 5: the chromatic number of the auxiliary graph.
#check TopComb.SphereOfInfluence.chromaticNumber_centerInBallGraph_le

/-- info: 'TopComb.SphereOfInfluence.chromaticNumber_centerInBallGraph_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereOfInfluence.chromaticNumber_centerInBallGraph_le

-- Lemma 6: the bow-and-arrow inequality.
#check TopComb.SphereOfInfluence.le_norm_inv_norm_smul_sub_inv_norm_smul

/-- info: 'TopComb.SphereOfInfluence.le_norm_inv_norm_smul_sub_inv_norm_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereOfInfluence.le_norm_inv_norm_smul_sub_inv_norm_smul

-- Lemma 7: the radial projection.
#check TopComb.SphereOfInfluence.one_le_norm_radialProjection_sub

/-- info: 'TopComb.SphereOfInfluence.one_le_norm_radialProjection_sub' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereOfInfluence.one_le_norm_radialProjection_sub
