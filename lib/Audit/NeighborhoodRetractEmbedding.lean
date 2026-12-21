module

import TopComb.TransformationGroups.NeighborhoodRetractEmbedding

/-!
# Axiom audit for equivariant embeddings of equivariant neighbourhood retracts

`TransformationGroups/NeighborhoodRetractEmbedding.lean`: a `G`-ENR is locally compact, its
embedded images are locally closed, and every equivariant embedding into an orthogonal
representation of a compact group has an equivariant neighbourhood retraction (T. tom Dieck,
*Transformation Groups*, Proposition II (8.6)). Every guarded axiom list is contained in
`[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.locallyCompactSpace_of_isOrthogonalNeighborhoodRetract

/--
info: 'TopComb.locallyCompactSpace_of_isOrthogonalNeighborhoodRetract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.locallyCompactSpace_of_isOrthogonalNeighborhoodRetract

#check @TopComb.isLocallyClosed_range_of_isOrthogonalNeighborhoodRetract

/--
info: 'TopComb.isLocallyClosed_range_of_isOrthogonalNeighborhoodRetract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyClosed_range_of_isOrthogonalNeighborhoodRetract

#check @TopComb.exists_equivariant_retraction_of_isOrthogonalNeighborhoodRetract

/--
info: 'TopComb.exists_equivariant_retraction_of_isOrthogonalNeighborhoodRetract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_retraction_of_isOrthogonalNeighborhoodRetract
