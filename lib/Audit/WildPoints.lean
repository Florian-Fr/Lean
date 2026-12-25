module

import TopComb.TransformationGroups.WildPoints.Spheres

/-! # Axiom audit of the library: knot manifolds with one wild point

Prints the statements of `TopComb/TransformationGroups/WildPoints/`: the engulfing argument for
contractible manifolds with simply connected neighbourhoods of infinity, the parts of the knot
manifolds over shells, and Theorem V.11.4 of Bredon, *Introduction to Compact Transformation
Groups*, for at most one wild point. It checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/WildPoints.lean`. -/

/-! ## `TopComb/TransformationGroups/WildPoints/CellEngulfing.lean` -/

#check TopComb.nullhomotopic_of_homeomorph
/-- info: 'TopComb.nullhomotopic_of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nullhomotopic_of_homeomorph

#check TopComb.exists_core_of_contractibleSpace
/-- info: 'TopComb.exists_core_of_contractibleSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_core_of_contractibleSpace

#check TopComb.exists_cell_engulfing_of_contractibleSpace
/-- info: 'TopComb.exists_cell_engulfing_of_contractibleSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cell_engulfing_of_contractibleSpace

#check TopComb.exists_cell_union_engulfing
/-- info: 'TopComb.exists_cell_union_engulfing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cell_union_engulfing

/-! ## `TopComb/TransformationGroups/WildPoints/EndEngulfing.lean` -/

#check TopComb.IsEndFamily
/-- info: 'TopComb.IsEndFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEndFamily

#check TopComb.IsEndFamily.mono
/-- info: 'TopComb.IsEndFamily.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEndFamily.mono

#check TopComb.IsEndFamily.mono'
/-- info: 'TopComb.IsEndFamily.mono'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEndFamily.mono'

#check TopComb.IsEndFamily.exists_subset
/-- info: 'TopComb.IsEndFamily.exists_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEndFamily.exists_subset

#check TopComb.IsEndFamily.exists_disjoint
/-- info: 'TopComb.IsEndFamily.exists_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEndFamily.exists_disjoint

#check TopComb.IsEndFamily.sigmaCompactSpace
/-- info: 'TopComb.IsEndFamily.sigmaCompactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEndFamily.sigmaCompactSpace

#check TopComb.newmanConnectivity_compl_image
/-- info: 'TopComb.newmanConnectivity_compl_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.newmanConnectivity_compl_image

#check TopComb.exists_cell_union_end
/-- info: 'TopComb.exists_cell_union_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cell_union_end

#check TopComb.nonempty_homeomorph_euclideanSpace_of_ends
/-- info: 'TopComb.nonempty_homeomorph_euclideanSpace_of_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_euclideanSpace_of_ends

/-! ## `TopComb/TransformationGroups/WildPoints/PairConnectivity.lean` -/

#check TopComb.nonempty_diskMembrane_of_homotopy
/-- info: 'TopComb.nonempty_diskMembrane_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_diskMembrane_of_homotopy

#check TopComb.exists_homeomorph_disk_cubeDisk
/-- info: 'TopComb.exists_homeomorph_disk_cubeDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_disk_cubeDisk

#check TopComb.newmanConnectivity_of_isNConnected
/-- info: 'TopComb.newmanConnectivity_of_isNConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.newmanConnectivity_of_isNConnected

#check TopComb.subsingleton_integralHomology_one
/-- info: 'TopComb.subsingleton_integralHomology_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_integralHomology_one

#check TopComb.newmanConnectivity_two_of_simplyConnected
/-- info: 'TopComb.newmanConnectivity_two_of_simplyConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.newmanConnectivity_two_of_simplyConnected

#check TopComb.nonempty_homeomorph_euclideanSpace_of_simplyConnected_ends
/-- info: 'TopComb.nonempty_homeomorph_euclideanSpace_of_simplyConnected_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_euclideanSpace_of_simplyConnected_ends

/-! ## `TopComb/TransformationGroups/WildPoints/Shells.lean` -/

#check TopComb.BoundaryCollar.exists_isLocallyEuclideanAt_of_isAmenable
/-- info: 'TopComb.BoundaryCollar.exists_isLocallyEuclideanAt_of_isAmenable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.exists_isLocallyEuclideanAt_of_isAmenable

#check TopComb.BoundaryCollar.simplyConnectedSpace_preimage
/-- info: 'TopComb.BoundaryCollar.simplyConnectedSpace_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.simplyConnectedSpace_preimage

#check TopComb.contractibleSpace_ballShell
/-- info: 'TopComb.contractibleSpace_ballShell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_ballShell

#check TopComb.isPreconnected_sphereShell
/-- info: 'TopComb.isPreconnected_sphereShell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPreconnected_sphereShell

#check TopComb.exists_isLocallyEuclideanAt_knotSpace
/-- info: 'TopComb.exists_isLocallyEuclideanAt_knotSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isLocallyEuclideanAt_knotSpace

#check TopComb.simplyConnectedSpace_knotSpace_shell
/-- info: 'TopComb.simplyConnectedSpace_knotSpace_shell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplyConnectedSpace_knotSpace_shell

/-! ## `TopComb/TransformationGroups/WildPoints/Spheres.lean` -/

#check TopComb.contractibleSpace_compl_singleton
/-- info: 'TopComb.contractibleSpace_compl_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_compl_singleton

#check TopComb.simplyConnectedSpace_preimage_val
/-- info: 'TopComb.simplyConnectedSpace_preimage_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplyConnectedSpace_preimage_val

#check TopComb.compactSpace_and_secondCountableTopology_knotSpace
/-- info: 'TopComb.compactSpace_and_secondCountableTopology_knotSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSpace_and_secondCountableTopology_knotSpace

#check TopComb.existsUnique_proj_eq_bottom
/-- info: 'TopComb.existsUnique_proj_eq_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_proj_eq_bottom

#check TopComb.nonempty_homeomorph_knotSpace_sphere_of_subsingleton_wildPoints
/-- info: 'TopComb.nonempty_homeomorph_knotSpace_sphere_of_subsingleton_wildPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_knotSpace_sphere_of_subsingleton_wildPoints
