import TopComb.Index.HomComplexConn

/-! # Axiom audit of the connectivity of Hom complexes between complete graphs

Prints the main results of `Index/HomComplexConn.lean` (`Hom(Kₘ, Kₙ)` as a deleted product, its
connectivity, the free action of the symmetric group and the sphere for `m = 2`) and checks that
each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
Run with `lake env lean -DwarningAsError=true Audit/HomComplexConn.lean`. -/

-- Hom(K_m, K_n) is the deleted product of the simplex.
#check TopComb.HomComplex.homSet_top_completeGraph

/-- info: 'TopComb.HomComplex.homSet_top_completeGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.homSet_top_completeGraph

-- The homeomorphism with the deleted product.
#check TopComb.HomComplex.homeomorphDP

/-- info: 'TopComb.HomComplex.homeomorphDP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.homeomorphDP

-- The exchange of two vertices is a transposition of factors.
#check TopComb.HomComplex.homeomorphDP_neg_one_smul

/-- info: 'TopComb.HomComplex.homeomorphDP_neg_one_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.homeomorphDP_neg_one_smul

-- The symmetric group acts freely on the deleted product.
#check TopComb.DeletedProduct.isFreeAction

/-- info: 'TopComb.DeletedProduct.isFreeAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DeletedProduct.isFreeAction

-- Hom(K_{m+2}, K_{m+d+2}) is (d - 1)-connected.
#check TopComb.HomComplex.HomK.connGE_complete

/-- info: 'TopComb.HomComplex.HomK.connGE_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomK.connGE_complete

-- Hom(K_{m+2}, K_{m+d+2}) is not d-connected.
#check TopComb.HomComplex.HomK.not_connGE_complete

/-- info: 'TopComb.HomComplex.HomK.not_connGE_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomK.not_connGE_complete

-- conn Hom(K_{m+2}, K_{m+d+2}) = d - 1.
#check TopComb.HomComplex.HomK.conn_complete

/-- info: 'TopComb.HomComplex.HomK.conn_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomK.conn_complete

-- conn of the r-fold deleted product of Δ_N is N - r.
#check TopComb.DeletedProduct.conn_eq

/-- info: 'TopComb.DeletedProduct.conn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DeletedProduct.conn_eq

-- The same for the deleted product X r N N.
#check TopComb.DeletedProduct.conn_X_eq

/-- info: 'TopComb.DeletedProduct.conn_X_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DeletedProduct.conn_X_eq

-- Hom(K_2, K_{d+2}) is homeomorphic to S^d.
#check TopComb.HomComplex.HomK.sphereHomeomorph

/-- info: 'TopComb.HomComplex.HomK.sphereHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomK.sphereHomeomorph

-- The exchange goes to the antipodal map.
#check TopComb.HomComplex.HomK.sphereHomeomorph_neg_one_smul

/-- info: 'TopComb.HomComplex.HomK.sphereHomeomorph_neg_one_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomK.sphereHomeomorph_neg_one_smul

-- The two-fold deleted product of Δ_{d+1} is homeomorphic to S^d.
#check TopComb.DeletedProduct.sphereHomeomorph

/-- info: 'TopComb.DeletedProduct.sphereHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DeletedProduct.sphereHomeomorph

-- The exchange of factors goes to the antipodal map.
#check TopComb.DeletedProduct.sphereHomeomorph_swap

/-- info: 'TopComb.DeletedProduct.sphereHomeomorph_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DeletedProduct.sphereHomeomorph_swap
