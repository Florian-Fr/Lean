module

import PaperLib.Geometry.RealAlgebraic.CompactLieModel
import PaperLib.Geometry.Manifold.CompactLieSlice.SliceTheorem

/-! # Axiom audit of the library: vendored compact Lie group theorems

Prints the vendored statements on compact Lie groups used for Sections 0.5 and II.5 of Bredon's
*Introduction to Compact Transformation Groups* and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CompactLieVendor.lean`.

The theorems are vendored from google-deepmind/formal-papers @ 7308d778: a faithful orthogonal
representation of a compact Lie group, Chevalley's stabilizer theorem for closed subgroups of
`O(N)`, the separation of orbits of compact linear groups by invariant polynomials, and the
Koszul–Palais slice theorem with its orbit-space form. -/

#check PaperLib.RealAlgebraic.exists_faithful_orthogonal_embedding
/-- info: 'PaperLib.RealAlgebraic.exists_faithful_orthogonal_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PaperLib.RealAlgebraic.exists_faithful_orthogonal_embedding

#check PaperLib.RealAlgebraic.exists_polynomial_action_stabilizer_eq
/-- info: 'PaperLib.RealAlgebraic.exists_polynomial_action_stabilizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PaperLib.RealAlgebraic.exists_polynomial_action_stabilizer_eq

#check PaperLib.RealAlgebraic.isAlgebraicSet_of_isClosed_subgroup_orthogonal
/-- info: 'PaperLib.RealAlgebraic.isAlgebraicSet_of_isClosed_subgroup_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PaperLib.RealAlgebraic.isAlgebraicSet_of_isClosed_subgroup_orthogonal

#check PaperLib.RealAlgebraic.exists_polynomial_orbit_separation
/-- info: 'PaperLib.RealAlgebraic.exists_polynomial_orbit_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PaperLib.RealAlgebraic.exists_polynomial_orbit_separation

#check Manifold.exists_riemannian_slice_ball
/-- info: 'Manifold.exists_riemannian_slice_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Manifold.exists_riemannian_slice_ball

#check Manifold.exists_isOpenEmbedding_orbitRelQuotient_orbitNormalSpace
/-- info: 'Manifold.exists_isOpenEmbedding_orbitRelQuotient_orbitNormalSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Manifold.exists_isOpenEmbedding_orbitRelQuotient_orbitNormalSpace
