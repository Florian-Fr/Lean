import TopComb.Configuration.DesignMatrix
import TopComb.Configuration.CollinearTriples
import TopComb.Configuration.SylvesterGallai
import TopComb.Configuration.FreimanDimension
import TopComb.Configuration.Flats

/-! # Axiom audit: design matrices and configurations with collinear triples

Prints main results and checks that each of them depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/DesignMatrixConfigurations.lean`.

Source: Z. Dvir, S. Saraf and A. Wigderson, *Improved rank bounds for design matrices and a new
proof of Kelly's theorem*, Forum of Mathematics, Sigma 2 (2014), e4, arXiv:1211.0330. -/

#check TopComb.Configuration.card_sq_le_rank_mul
#check TopComb.Configuration.IsDesign.div_le_rank
#check TopComb.Configuration.IsDesign.sub_le_rank
#check TopComb.Configuration.IsDesign.div_le_rank'
#check TopComb.Configuration.IsDesign.div_le_rank_of_columns
#check TopComb.Configuration.IsDesign.sub_le_rank_of_columns
#check TopComb.Configuration.IsDesign.sub_le_rank_of_columns'
#check TopComb.Configuration.IsDesign.le_rank_of_card_le
#check TopComb.Configuration.IsDesign.isMonotonicallyRigid
#check TopComb.Configuration.isMonotonicallyRigid_projectivePlane
#check TopComb.Configuration.finrank_span_mul_le
#check TopComb.Configuration.finrank_vectorSpan_add_one_mul_le
#check TopComb.Configuration.finrank_vectorSpan_add_one_lt
#check TopComb.Configuration.coplanar_of_forall_exists_collinear
#check TopComb.Configuration.exists_ordinary_line
#check TopComb.Configuration.exists_subset_finrank_vectorSpan_lt
#check TopComb.Configuration.finrank_span_le_of_ordinaryObstruction
#check TopComb.Configuration.finrank_span_le_of_elementaryObstruction
#check TopComb.Configuration.finrank_vectorSpan_le_of_ordinary
#check TopComb.Configuration.finrank_vectorSpan_le_of_elementary
#check TopComb.Configuration.finrank_span_le_of_triples
#check TopComb.Configuration.finrank_vectorSpan_lt_of_collinear
#check TopComb.Configuration.finrank_vectorSpan_lt_of_directions

/-- info: 'TopComb.Configuration.card_sq_le_rank_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Configuration.card_sq_le_rank_mul

/-- info: 'TopComb.Configuration.IsDesign.div_le_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Configuration.IsDesign.div_le_rank

/-- info: 'TopComb.Configuration.IsDesign.sub_le_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Configuration.IsDesign.sub_le_rank

/-- info: 'TopComb.Configuration.IsDesign.div_le_rank'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Configuration.IsDesign.div_le_rank'

/-- info: 'TopComb.Configuration.IsDesign.div_le_rank_of_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Configuration.IsDesign.div_le_rank_of_columns

/-- info: 'TopComb.Configuration.IsDesign.sub_le_rank_of_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Configuration.IsDesign.sub_le_rank_of_columns

/-- info: 'TopComb.Configuration.IsDesign.sub_le_rank_of_columns'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Configuration.IsDesign.sub_le_rank_of_columns'

/-- info: 'TopComb.Configuration.IsDesign.le_rank_of_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Configuration.IsDesign.le_rank_of_card_le

/-- info: 'TopComb.Configuration.IsDesign.isMonotonicallyRigid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Configuration.IsDesign.isMonotonicallyRigid

/-- info: 'TopComb.Configuration.isMonotonicallyRigid_projectivePlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Configuration.isMonotonicallyRigid_projectivePlane

/-- info: 'TopComb.Configuration.finrank_span_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Configuration.finrank_span_mul_le

/-- info: 'TopComb.Configuration.finrank_vectorSpan_add_one_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Configuration.finrank_vectorSpan_add_one_mul_le

/-- info: 'TopComb.Configuration.finrank_vectorSpan_add_one_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Configuration.finrank_vectorSpan_add_one_lt

/-- info: 'TopComb.Configuration.coplanar_of_forall_exists_collinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Configuration.coplanar_of_forall_exists_collinear

/-- info: 'TopComb.Configuration.exists_ordinary_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Configuration.exists_ordinary_line

/-- info: 'TopComb.Configuration.exists_subset_finrank_vectorSpan_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Configuration.exists_subset_finrank_vectorSpan_lt

/-- info: 'TopComb.Configuration.finrank_span_le_of_ordinaryObstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Configuration.finrank_span_le_of_ordinaryObstruction

/-- info: 'TopComb.Configuration.finrank_span_le_of_elementaryObstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Configuration.finrank_span_le_of_elementaryObstruction

/-- info: 'TopComb.Configuration.finrank_vectorSpan_le_of_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Configuration.finrank_vectorSpan_le_of_ordinary

/-- info: 'TopComb.Configuration.finrank_vectorSpan_le_of_elementary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Configuration.finrank_vectorSpan_le_of_elementary

/-- info: 'TopComb.Configuration.finrank_span_le_of_triples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Configuration.finrank_span_le_of_triples

/-- info: 'TopComb.Configuration.finrank_vectorSpan_lt_of_collinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Configuration.finrank_vectorSpan_lt_of_collinear

/-- info: 'TopComb.Configuration.finrank_vectorSpan_lt_of_directions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Configuration.finrank_vectorSpan_lt_of_directions
