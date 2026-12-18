import TopComb.Index.ProductDegree
import TopComb.Index.DegreeExcision

/-! # Axiom audit for product and excision formulas for the degree -/

#check TopComb.SphereDegree.degree_prodMap_id

/--
info: 'TopComb.SphereDegree.degree_prodMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereDegree.degree_prodMap_id

#check TopComb.SphereDegree.localDegree_openEmbedding

/--
info: 'TopComb.SphereDegree.localDegree_openEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereDegree.localDegree_openEmbedding

#check TopComb.SphereDegree.degree_via_openEmbeddings

/--
info: 'TopComb.SphereDegree.degree_via_openEmbeddings' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereDegree.degree_via_openEmbeddings

#check TopComb.SphereDegree.localDegree_eq_sign_of_orientations

/--
info: 'TopComb.SphereDegree.localDegree_eq_sign_of_orientations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereDegree.localDegree_eq_sign_of_orientations
