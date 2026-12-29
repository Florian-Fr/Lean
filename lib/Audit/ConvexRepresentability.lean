import TopComb.VanKampen.Representability

/-! # Axiom audit of the library: complexes that are not nerves of convex sets

Source: M. Tancer, *d-Representability of simplicial complexes of fixed dimension*, arXiv:1107.1170.
Each result is checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`
(in particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/ConvexRepresentability.lean`. The file imports only the modules of the results it checks, not
the root `TopComb`. -/

-- Theorem 1.1, first part.
#check TopComb.not_isRepresentable_barycentricSubdivision_skel

/-- info: 'TopComb.not_isRepresentable_barycentricSubdivision_skel' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isRepresentable_barycentricSubdivision_skel

-- Theorem 1.1, second part.
#check TopComb.not_isRepresentable_barycentricSubdivision_of_vanKampenClass_ne_zero

/-- info: 'TopComb.not_isRepresentable_barycentricSubdivision_of_vanKampenClass_ne_zero'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isRepresentable_barycentricSubdivision_of_vanKampenClass_ne_zero

-- Abstract: a complex of dimension d that is not 2d-representable.
#check TopComb.exists_dim_eq_not_isRepresentable

/-- info: 'TopComb.exists_dim_eq_not_isRepresentable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_dim_eq_not_isRepresentable

-- Lemma 3.2 and the proof of Theorem 1.1, the map.
#check TopComb.IsRepresentable.exists_continuousOn_ne

/-- info: 'TopComb.IsRepresentable.exists_continuousOn_ne' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRepresentable.exists_continuousOn_ne

-- Disjoint faces have disjoint images.
#check TopComb.Cx.exists_disjoint_images_of_isRepresentable

/-- info: 'TopComb.Cx.exists_disjoint_images_of_isRepresentable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cx.exists_disjoint_images_of_isRepresentable

-- Lemma 3.2, a map from the nerve to the union of the sets.
#check TopComb.exists_continuousOn_mem_of_convex

/-- info: 'TopComb.exists_continuousOn_mem_of_convex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_continuousOn_mem_of_convex

-- Section 1, complexes that do not embed.
#check TopComb.not_isRepresentable_barycentricSubdivision_of_not_embeds

/-- info: 'TopComb.not_isRepresentable_barycentricSubdivision_of_not_embeds' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isRepresentable_barycentricSubdivision_of_not_embeds

-- A representable complex.
#check TopComb.isRepresentable_of_forall_mem

/-- info: 'TopComb.isRepresentable_of_forall_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isRepresentable_of_forall_mem
