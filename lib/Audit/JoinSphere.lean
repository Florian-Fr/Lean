module

import TopComb.Covering.JoinSpine
import TopComb.Simplicial.FineSubdivision
import TopComb.Covering.JoinSphereHomeomorph

/-!
# Axiom audit of the library: join spheres and fine subdivisions

Run with `lake env lean -DwarningAsError=true Audit/JoinSphere.lean` from `lib/`.
From the formalization of Section 6 of arXiv:2309.14539: the free `ℤ/p`-action on the join
sphere `(∂Δ_{p−1})^{*d}`, equivariant maps onto its open facets, and fine equivariant
subdivisions by iterated barycentric subdivision, and the antipodal homeomorphism of the
cross-polytope boundary with the round sphere; from arXiv:2509.07247, the separation of closed sets
with empty intersection used with them.
-/

#check TopComb.JoinSphere.joinSphereCx_isFreeAction

/--
info: 'TopComb.JoinSphere.joinSphereCx_isFreeAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinSphere.joinSphereCx_isFreeAction

#check TopComb.JoinSphere.exists_support_eq_facet

/--
info: 'TopComb.JoinSphere.exists_support_eq_facet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinSphere.exists_support_eq_facet

#check TopComb.JoinSphere.exists_weights_eq_facet

/--
info: 'TopComb.JoinSphere.exists_weights_eq_facet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinSphere.exists_weights_eq_facet

#check TopComb.JoinSphere.not_exists_weights

/--
info: 'TopComb.JoinSphere.not_exists_weights' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinSphere.not_exists_weights

#check TopComb.FineSubdivision.hasFineSubdivision

/--
info: 'TopComb.FineSubdivision.hasFineSubdivision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FineSubdivision.hasFineSubdivision

#check TopComb.FineSubdivision.abs_bary_sub_bary_le

/--
info: 'TopComb.FineSubdivision.abs_bary_sub_bary_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FineSubdivision.abs_bary_sub_bary_le

#check TopComb.FineSubdivision.exists_sep_of_embedding

/--
info: 'TopComb.FineSubdivision.exists_sep_of_embedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FineSubdivision.exists_sep_of_embedding

#check TopComb.FineSubdivision.exists_sep

/--
info: 'TopComb.FineSubdivision.exists_sep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FineSubdivision.exists_sep

#check TopComb.FineSubdivision.exists_pos_forall_of_antitone

/--
info: 'TopComb.FineSubdivision.exists_pos_forall_of_antitone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FineSubdivision.exists_pos_forall_of_antitone

#check TopComb.JoinSphere.realizationHomeomorphSphere

/--
info: 'TopComb.JoinSphere.realizationHomeomorphSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinSphere.realizationHomeomorphSphere

#check TopComb.JoinSphere.realizationHomeomorphSphere_smul

/--
info: 'TopComb.JoinSphere.realizationHomeomorphSphere_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinSphere.realizationHomeomorphSphere_smul
