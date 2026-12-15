module

import PaperLib.Analysis.BrouwerDegree.Borsuk
import TopComb.Index.BorsukDegree
import TopComb.Simplicial.SphereFaces

/-! # Axiom audit of the library: Borsuk's odd-degree theorem

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/BorsukDegree.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`.

Borsuk's odd-degree theorem for the Brouwer degree (vendored from google-deepmind/formal-papers
@ 7308d778), its form for the degree of odd self-maps of spheres and the zero count of odd maps
`Sᵐ → ℝᵐ`, and the bound `d + 1` on the faces of a triangulation of `Sᵈ`. -/

#check BrouwerDegree.brouwerDegree_odd_of_odd_on
/-- info: 'BrouwerDegree.brouwerDegree_odd_of_odd_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BrouwerDegree.brouwerDegree_odd_of_odd_on

#check BrouwerDegree.brouwerDegree_ne_zero_of_odd_on
/-- info: 'BrouwerDegree.brouwerDegree_ne_zero_of_odd_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BrouwerDegree.brouwerDegree_ne_zero_of_odd_on

#check TopComb.BorsukDegree.odd_sphereDegree_of_odd
/-- info: 'TopComb.BorsukDegree.odd_sphereDegree_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukDegree.odd_sphereDegree_of_odd

#check TopComb.BorsukDegree.exists_odd_singularHomologyMap_eq_smul
/-- info: 'TopComb.BorsukDegree.exists_odd_singularHomologyMap_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukDegree.exists_odd_singularHomologyMap_eq_smul

#check TopComb.BorsukDegree.odd_ncard_zeros_upper
/-- info: 'TopComb.BorsukDegree.odd_ncard_zeros_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukDegree.odd_ncard_zeros_upper

#check TopComb.BorsukDegree.exists_odd_ncard_zeros_eq_two_mul
/-- info: 'TopComb.BorsukDegree.exists_odd_ncard_zeros_eq_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukDegree.exists_odd_ncard_zeros_eq_two_mul

#check AbstractSimplicialComplex.card_le_of_injective_sphere
/-- info: 'AbstractSimplicialComplex.card_le_of_injective_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbstractSimplicialComplex.card_le_of_injective_sphere

#check TopComb.CSTriangulation.card_le
/-- info: 'TopComb.CSTriangulation.card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CSTriangulation.card_le
