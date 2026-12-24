module

import TopComb.Manifold.TopologicalSurface.HalfPlane

/-! # Axiom audit of the library: topological surfaces

Prints the main statements of `TopComb.Manifold.TopologicalSurface` and checks that each depends on
no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/TopologicalSurfaces.lean`.

The main theorems: a compact connected surface with boundary is a finite polygon complex; compact
connected surfaces with `Ȟ¹(M; ℤ₂) = 0` are spheres or discs; connected second countable surfaces
with `Ȟ¹(M; ℤ₂) = 0` that are not compact and have empty or connected boundary are planes or
half-planes. -/

#check TopComb.Surface.isPushout_of_compact
/-- info: 'TopComb.Surface.isPushout_of_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.isPushout_of_compact

#check TopComb.Surface.ModelOn.handle
/-- info: 'TopComb.Surface.ModelOn.handle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.ModelOn.handle

#check TopComb.Surface.ModelOn.disc
/-- info: 'TopComb.Surface.ModelOn.disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.ModelOn.disc

#check TopComb.Surface.ModelOn.cap
/-- info: 'TopComb.Surface.ModelOn.cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.ModelOn.cap

#check TopComb.Surface.ModelOn.band
/-- info: 'TopComb.Surface.ModelOn.band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.ModelOn.band

#check TopComb.Surface.exists_disk_of_circle
/-- info: 'TopComb.Surface.exists_disk_of_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_disk_of_circle

#check TopComb.Surface.exists_quad
/-- info: 'TopComb.Surface.exists_quad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_quad

#check TopComb.Surface.ModelOn.attach_two
/-- info: 'TopComb.Surface.ModelOn.attach_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.ModelOn.attach_two

#check TopComb.Surface.ModelOn.attach_one
/-- info: 'TopComb.Surface.ModelOn.attach_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.ModelOn.attach_one

#check TopComb.Surface.ModelOn.attach_three
/-- info: 'TopComb.Surface.ModelOn.attach_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.ModelOn.attach_three

#check TopComb.Surface.ModelOn.attach_hexagon
/-- info: 'TopComb.Surface.ModelOn.attach_hexagon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.ModelOn.attach_hexagon

#check TopComb.Surface.IsArc.trans
/-- info: 'TopComb.Surface.IsArc.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.IsArc.trans

#check TopComb.Surface.ArcJoined.trans
/-- info: 'TopComb.Surface.ArcJoined.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.ArcJoined.trans

#check TopComb.Surface.exists_trim
/-- info: 'TopComb.Surface.exists_trim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_trim

#check TopComb.Surface.exists_homeomorph_circle
/-- info: 'TopComb.Surface.exists_homeomorph_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_homeomorph_circle

#check TopComb.Surface.exists_homeomorph_theta
/-- info: 'TopComb.Surface.exists_homeomorph_theta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_homeomorph_theta

#check TopComb.Surface.exists_homeomorph_arc
/-- info: 'TopComb.Surface.exists_homeomorph_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_homeomorph_arc

#check TopComb.Surface.exists_tileMap
/-- info: 'TopComb.Surface.exists_tileMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_tileMap

#check TopComb.Surface.exists_edgePath
/-- info: 'TopComb.Surface.exists_edgePath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_edgePath

#check TopComb.Surface.Region.attach
/-- info: 'TopComb.Surface.Region.attach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.Region.attach

#check TopComb.Surface.Region.addTile
/-- info: 'TopComb.Surface.Region.addTile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.Region.addTile

#check TopComb.Surface.Region.fill
/-- info: 'TopComb.Surface.Region.fill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.Region.fill

#check TopComb.Surface.Region.addBox
/-- info: 'TopComb.Surface.Region.addBox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.Region.addBox

#check TopComb.Surface.Region.exists_curves
/-- info: 'TopComb.Surface.Region.exists_curves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.Region.exists_curves

#check TopComb.Surface.Region.exists_fill
/-- info: 'TopComb.Surface.Region.exists_fill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.Region.exists_fill

#check TopComb.Surface.exists_disjoint_intervals
/-- info: 'TopComb.Surface.exists_disjoint_intervals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_disjoint_intervals

#check TopComb.Surface.IsClosedCurve.exists_arcs
/-- info: 'TopComb.Surface.IsClosedCurve.exists_arcs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.IsClosedCurve.exists_arcs

#check TopComb.Surface.eventually_exists_edgeArc
/-- info: 'TopComb.Surface.eventually_exists_edgeArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.eventually_exists_edgeArc

#check TopComb.Surface.Region.exists_box
/-- info: 'TopComb.Surface.Region.exists_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.Region.exists_box

#check TopComb.Surface.Region.exists_straighten
/-- info: 'TopComb.Surface.Region.exists_straighten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.Region.exists_straighten

#check TopComb.Surface.Region.exists_cover_disc
/-- info: 'TopComb.Surface.Region.exists_cover_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.Region.exists_cover_disc

#check TopComb.Surface.Region.hasModel
/-- info: 'TopComb.Surface.Region.hasModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.Region.hasModel

#check TopComb.Surface.exists_isClosedCurve_of_chartedSpace
/-- info: 'TopComb.Surface.exists_isClosedCurve_of_chartedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_isClosedCurve_of_chartedSpace

#check TopComb.Surface.ModelOn.annulus
/-- info: 'TopComb.Surface.ModelOn.annulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.ModelOn.annulus

#check TopComb.Surface.modelOn_collar
/-- info: 'TopComb.Surface.modelOn_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.modelOn_collar

#check TopComb.Surface.region_disc
/-- info: 'TopComb.Surface.region_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.region_disc

#check TopComb.Surface.hasModel_of_isManifoldWithBoundaryOfDim
/-- info: 'TopComb.Surface.hasModel_of_isManifoldWithBoundaryOfDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.hasModel_of_isManifoldWithBoundaryOfDim

#check TopComb.Surface.eq_of_trivialDoubleCoversOn_quot
/-- info: 'TopComb.Surface.eq_of_trivialDoubleCoversOn_quot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.eq_of_trivialDoubleCoversOn_quot

#check TopComb.Surface.Word.corner_eq
/-- info: 'TopComb.Surface.Word.corner_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.Word.corner_eq

#check TopComb.Surface.Word.exists_adjacent
/-- info: 'TopComb.Surface.Word.exists_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.Word.exists_adjacent

#check TopComb.Surface.Word.exists_foldMap
/-- info: 'TopComb.Surface.Word.exists_foldMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.Word.exists_foldMap

#check TopComb.Surface.Word.fold_homeomorph
/-- info: 'TopComb.Surface.Word.fold_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.Word.fold_homeomorph

#check TopComb.Surface.Word.nonempty_homeomorph_sphere
/-- info: 'TopComb.Surface.Word.nonempty_homeomorph_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.Word.nonempty_homeomorph_sphere

#check TopComb.Surface.Word.disk_or_sphere
/-- info: 'TopComb.Surface.Word.disk_or_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.Word.disk_or_sphere

#check TopComb.Surface.PolyComplex.exists_homeomorph_word
/-- info: 'TopComb.Surface.PolyComplex.exists_homeomorph_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.PolyComplex.exists_homeomorph_word

#check TopComb.Surface.disjoint_manifoldBoundary_range
/-- info: 'TopComb.Surface.disjoint_manifoldBoundary_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.disjoint_manifoldBoundary_range

#check TopComb.Surface.nonempty_homeomorph_sphere_of_subsingleton_cohomology_one
/-- info: 'TopComb.Surface.nonempty_homeomorph_sphere_of_subsingleton_cohomology_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.nonempty_homeomorph_sphere_of_subsingleton_cohomology_one

#check TopComb.Surface.nonempty_homeomorph_closedBall_of_subsingleton_cohomology_one
/-- info: 'TopComb.Surface.nonempty_homeomorph_closedBall_of_subsingleton_cohomology_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.nonempty_homeomorph_closedBall_of_subsingleton_cohomology_one

#check TopComb.Surface.exists_section_of_trivialDoubleCovers
/-- info: 'TopComb.Surface.exists_section_of_trivialDoubleCovers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_section_of_trivialDoubleCovers

#check TopComb.Surface.nonempty_homologicalOrientation
/-- info: 'TopComb.Surface.nonempty_homologicalOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.nonempty_homologicalOrientation

#check TopComb.Surface.subsingleton_cohomology_onePoint
/-- info: 'TopComb.Surface.subsingleton_cohomology_onePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.subsingleton_cohomology_onePoint

#check TopComb.Surface.exists_isCompact_of_trivialDoubleCovers_onePoint
/-- info: 'TopComb.Surface.exists_isCompact_of_trivialDoubleCovers_onePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_isCompact_of_trivialDoubleCovers_onePoint

#check TopComb.Surface.trivialDoubleCoversOn_of_isPreconnected_compl
/-- info: 'TopComb.Surface.trivialDoubleCoversOn_of_isPreconnected_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.trivialDoubleCoversOn_of_isPreconnected_compl

#check TopComb.Surface.exists_homeomorph_eqOn_closedBall
/-- info: 'TopComb.Surface.exists_homeomorph_eqOn_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_homeomorph_eqOn_closedBall

#check TopComb.Surface.exists_stretch
/-- info: 'TopComb.Surface.exists_stretch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_stretch

#check TopComb.Surface.exists_extend_plane
/-- info: 'TopComb.Surface.exists_extend_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_extend_plane

#check TopComb.Surface.nonempty_homeomorph_complex_of_forall_isCompact
/-- info: 'TopComb.Surface.nonempty_homeomorph_complex_of_forall_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.nonempty_homeomorph_complex_of_forall_isCompact

#check TopComb.Surface.Region.exists_halfChart
/-- info: 'TopComb.Surface.Region.exists_halfChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.Region.exists_halfChart

#check TopComb.Surface.exists_compact_neighborhood
/-- info: 'TopComb.Surface.exists_compact_neighborhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_compact_neighborhood

#check TopComb.Surface.exists_filling
/-- info: 'TopComb.Surface.exists_filling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_filling

#check TopComb.Surface.isOpenEmbedding_of_injective
/-- info: 'TopComb.Surface.isOpenEmbedding_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.isOpenEmbedding_of_injective

#check TopComb.Surface.exists_isOpenEmbedding_of_hasHalfCharts
/-- info: 'TopComb.Surface.exists_isOpenEmbedding_of_hasHalfCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_isOpenEmbedding_of_hasHalfCharts

#check TopComb.Surface.nonempty_homeomorph_complex_of_trivialDoubleCovers
/-- info: 'TopComb.Surface.nonempty_homeomorph_complex_of_trivialDoubleCovers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.nonempty_homeomorph_complex_of_trivialDoubleCovers

#check TopComb.Surface.nonempty_homeomorph_plane_of_subsingleton_cohomology_one
/-- info: 'TopComb.Surface.nonempty_homeomorph_plane_of_subsingleton_cohomology_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.nonempty_homeomorph_plane_of_subsingleton_cohomology_one

#check TopComb.Surface.exists_boundaryChart
/-- info: 'TopComb.Surface.exists_boundaryChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_boundaryChart

#check TopComb.Surface.Double.exists_doubleChart
/-- info: 'TopComb.Surface.Double.exists_doubleChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.Double.exists_doubleChart

#check TopComb.Surface.Double.trivialDoubleCoversOn
/-- info: 'TopComb.Surface.Double.trivialDoubleCoversOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.Double.trivialDoubleCoversOn

#check TopComb.Surface.isManifoldWithBoundaryOfDim_double
/-- info: 'TopComb.Surface.isManifoldWithBoundaryOfDim_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.isManifoldWithBoundaryOfDim_double

#check TopComb.Surface.nonempty_homeomorph_lowerHalf_of_side
/-- info: 'TopComb.Surface.nonempty_homeomorph_lowerHalf_of_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.nonempty_homeomorph_lowerHalf_of_side

#check TopComb.Surface.nonempty_homeomorph_manifoldBoundary
/-- info: 'TopComb.Surface.nonempty_homeomorph_manifoldBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.nonempty_homeomorph_manifoldBoundary

#check TopComb.Surface.nonempty_homeomorph_halfPlane_of_trivialDoubleCovers
/-- info: 'TopComb.Surface.nonempty_homeomorph_halfPlane_of_trivialDoubleCovers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.nonempty_homeomorph_halfPlane_of_trivialDoubleCovers

#check TopComb.Surface.nonempty_homeomorph_halfPlane_of_subsingleton_cohomology_one
/-- info: 'TopComb.Surface.nonempty_homeomorph_halfPlane_of_subsingleton_cohomology_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.nonempty_homeomorph_halfPlane_of_subsingleton_cohomology_one
