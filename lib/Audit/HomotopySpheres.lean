module

import TopComb.TransformationGroups.HomotopySpheres.KnotManifolds
import TopComb.TransformationGroups.HomotopySpheres.Recognition
import TopComb.TransformationGroups.HomotopySpheres.Sigma

/-! # Axiom audit of the library: closed manifolds recognized as spheres

Prints the statements of `TopComb/TransformationGroups/HomotopySpheres/` on simply connected closed
manifolds with the homology of a sphere, on the spaces `Σ_k^{2n-1}` and `W_k^{2n-1}` and on the knot
manifolds (Bredon, *Introduction to Compact Transformation Groups*, Corollary V.9.3 and Theorem
V.11.4), and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/HomotopySpheres.lean`. -/

/-! ## `TopComb/TransformationGroups/HomotopySpheres/Recognition.lean` -/

#check TopComb.nonempty_homotopyEquiv_sphere_of_homology
/-- info: 'TopComb.nonempty_homotopyEquiv_sphere_of_homology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_sphere_of_homology

#check TopComb.nonempty_homotopyEquiv_sphere_of_manifold
/-- info: 'TopComb.nonempty_homotopyEquiv_sphere_of_manifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_sphere_of_manifold

#check TopComb.nonempty_homeomorph_sphere_of_homology
/-- info: 'TopComb.nonempty_homeomorph_sphere_of_homology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_sphere_of_homology

#check TopComb.homology_of_isIntCohomologySphere
/-- info: 'TopComb.homology_of_isIntCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homology_of_isIntCohomologySphere

#check TopComb.nonempty_homeomorph_sphere_of_isIntCohomologySphere
/-- info: 'TopComb.nonempty_homeomorph_sphere_of_isIntCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_sphere_of_isIntCohomologySphere

/-! ## `TopComb/TransformationGroups/HomotopySpheres/Sigma.lean` -/

#check TopComb.SigmaSpace.nonempty_homeomorph_sphere
/-- info: 'TopComb.SigmaSpace.nonempty_homeomorph_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SigmaSpace.nonempty_homeomorph_sphere

#check TopComb.nonempty_homeomorph_brieskorn_sigmaSpace
/-- info: 'TopComb.nonempty_homeomorph_brieskorn_sigmaSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_brieskorn_sigmaSpace

#check TopComb.nonempty_homeomorph_brieskorn_sphere_of_odd
/-- info: 'TopComb.nonempty_homeomorph_brieskorn_sphere_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_brieskorn_sphere_of_odd

#check TopComb.homology_brieskorn_of_even
/-- info: 'TopComb.homology_brieskorn_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homology_brieskorn_of_even

/-! ## `TopComb/TransformationGroups/HomotopySpheres/KnotManifolds.lean` -/

#check TopComb.compactSpace_and_isLocallyEuclidean_knotSpace
/-- info: 'TopComb.compactSpace_and_isLocallyEuclidean_knotSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSpace_and_isLocallyEuclidean_knotSpace

#check TopComb.simplyConnectedSpace_knotSpace
/-- info: 'TopComb.simplyConnectedSpace_knotSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplyConnectedSpace_knotSpace

#check TopComb.nonempty_homeomorph_knotSpace_sphere
/-- info: 'TopComb.nonempty_homeomorph_knotSpace_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_knotSpace_sphere
