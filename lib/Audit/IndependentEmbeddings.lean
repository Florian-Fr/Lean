import TopComb.Embedding.IndependentEmbeddings

/-! # Axiom audit of the library: embeddings with affinely independent points

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/IndependentEmbeddings.lean`. -/

#check TopComb.IsIndependentSet.affineIndependent
/-- info: 'TopComb.IsIndependentSet.affineIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsIndependentSet.affineIndependent

#check TopComb.isIndependentSet_range
/-- info: 'TopComb.isIndependentSet_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIndependentSet_range

#check TopComb.IsIndependentSet.exists_isClosedEmbedding_sdiff
/-- info: 'TopComb.IsIndependentSet.exists_isClosedEmbedding_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsIndependentSet.exists_isClosedEmbedding_sdiff

#check TopComb.affineIndependent_sum_smul
/-- info: 'TopComb.affineIndependent_sum_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.affineIndependent_sum_smul

#check TopComb.isOpen_separatedIndependent
/-- info: 'TopComb.isOpen_separatedIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_separatedIndependent

#check TopComb.dense_separatedIndependent
/-- info: 'TopComb.dense_separatedIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dense_separatedIndependent

#check TopComb.exists_independent_embedding_norm_sub_lt
/-- info: 'TopComb.exists_independent_embedding_norm_sub_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_independent_embedding_norm_sub_lt

#check TopComb.exists_independent_embedding
/-- info: 'TopComb.exists_independent_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_independent_embedding

#check TopComb.isEmbedding_monomialMap
/-- info: 'TopComb.isEmbedding_monomialMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmbedding_monomialMap

#check TopComb.linearIndependent_monomialMap
/-- info: 'TopComb.linearIndependent_monomialMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearIndependent_monomialMap

#check TopComb.exists_isEmbedding_linearIndependent
/-- info: 'TopComb.exists_isEmbedding_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isEmbedding_linearIndependent

#check TopComb.isIndependentSet_range_of_linearIndependent
/-- info: 'TopComb.isIndependentSet_range_of_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIndependentSet_range_of_linearIndependent
