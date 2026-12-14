import TopComb.Convex.RadialContraction

/-! # Axiom audit of the library: radial contractions and cones in the plane

Prints the results of `TopComb/Convex/RadialContraction.lean` and checks that each of them depends
on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/RadialContraction.lean`. The file
imports only the module of the results it checks, not the root `TopComb`.

Comments cite the numbering of the paper the results first served ("[2607.18447, ...]"). -/

-- Radial contraction of an open set with convex ray sections and a convex cone
-- [2607.18447, Lemmas 4.3, 4.4].
#check TopComb.contractibleSpace_of_convex_radialCone
/-- info: 'TopComb.contractibleSpace_of_convex_radialCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_of_convex_radialCone
#check TopComb.convex_radialCone_of
/-- info: 'TopComb.convex_radialCone_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.convex_radialCone_of
#check TopComb.convex_radialCone
/-- info: 'TopComb.convex_radialCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.convex_radialCone
#check TopComb.convex_ray_preimage
/-- info: 'TopComb.convex_ray_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.convex_ray_preimage

-- Preconnected cones without opposite directions in the plane are convex [2607.18447, Lemma 4.3].
#check TopComb.convex_of_isPreconnected_of_finrank_eq_two
/-- info: 'TopComb.convex_of_isPreconnected_of_finrank_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.convex_of_isPreconnected_of_finrank_eq_two

-- Contractibility of (Y × T) ∪ (D × W) [2607.18447, Lemma 4.4].
#check TopComb.contractibleSpace_prod_union
/-- info: 'TopComb.contractibleSpace_prod_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_prod_union
