import TopComb.PLMfd.Absorb
import TopComb.PLMfd.Ball
import TopComb.PLMfd.BallAlexander
import TopComb.PLMfd.BallBoundary
import TopComb.PLMfd.BallLink
import TopComb.PLMfd.CellFrontier
import TopComb.PLMfd.Collapse
import TopComb.PLMfd.Cone
import TopComb.PLMfd.ConeGauge
import TopComb.PLMfd.Derived
import TopComb.PLMfd.DerivedNbhd
import TopComb.PLMfd.Geometric
import TopComb.PLMfd.Join
import TopComb.PLMfd.LinearSimplicial
import TopComb.PLMfd.Link
import TopComb.PLMfd.LinkInvariance
import TopComb.PLMfd.Manifold
import TopComb.PLMfd.ManifoldLink
import TopComb.PLMfd.NbhdCompare
import TopComb.PLMfd.NbhdCompareFix
import TopComb.PLMfd.PLEquiv
import TopComb.PLMfd.PLSimplicial
import TopComb.PLMfd.Polyhedron
import TopComb.PLMfd.ProductLink
import TopComb.PLMfd.RelApprox
import TopComb.PLMfd.SliceManifold
import TopComb.PLMfd.Sphere
import TopComb.PLMfd.SphereArc
import TopComb.PLMfd.SphereNotBall
import TopComb.PLMfd.SpherePathConnected

/-! # Axiom audit: PLMfd

Axiom audit of PL polyhedra, cones, joins, links, PL manifolds, balls and spheres, collapses and
derived neighbourhoods (`TopComb/PLMfd/`), from the MWPos program. For each main
result (61 here), a `#guard_msgs` check that its axioms are only `propext`, `Classical.choice` and
`Quot.sound`. Run by `scripts/verify.sh` as `lake env lean -DwarningAsError=true Audit/PLMfd.lean`. -/

-- PL foundations: polyhedra, triangulations, PL equivalences, PL balls.

#check TopComb.isCompactPolyhedron_iff_cells

/-- info: 'TopComb.isCompactPolyhedron_iff_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isCompactPolyhedron_iff_cells

#check TopComb.IsCompactPolyhedron.exists_triangulation

/-- info: 'TopComb.IsCompactPolyhedron.exists_triangulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsCompactPolyhedron.exists_triangulation

#check TopComb.Triangulates.exists_common

/-- info: 'TopComb.Triangulates.exists_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Triangulates.exists_common

#check TopComb.IsCompactPolyhedron.inter_preimage

/-- info: 'TopComb.IsCompactPolyhedron.inter_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsCompactPolyhedron.inter_preimage

#check TopComb.IsCompactPolyhedron.image

/-- info: 'TopComb.IsCompactPolyhedron.image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsCompactPolyhedron.image

#check TopComb.PLEquiv.ofInjOn

/-- info: 'TopComb.PLEquiv.ofInjOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.PLEquiv.ofInjOn

#check TopComb.isPLBall_iff_isPLBallIn

/-- info: 'TopComb.isPLBall_iff_isPLBallIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isPLBall_iff_isPLBallIn

#check TopComb.Cx.isPLOn_iff

/-- info: 'TopComb.Cx.isPLOn_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Cx.isPLOn_iff

#check TopComb.isPLBall_of_isCell

/-- info: 'TopComb.isPLBall_of_isCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isPLBall_of_isCell

#check TopComb.Triangulates.isPLBall_of_isCombinatorialBall

/-- info: 'TopComb.Triangulates.isPLBall_of_isCombinatorialBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Triangulates.isPLBall_of_isCombinatorialBall

-- PL: the derived subdivision as a simplicial complex with chain faces.

#check TopComb.isSubdivision_derived

/-- info: 'TopComb.isSubdivision_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isSubdivision_derived

#check TopComb.exists_derived

/-- info: 'TopComb.exists_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_derived

-- PL: PL spheres; cones on PL spheres and balls.

#check TopComb.Triangulates.isPLSphere_of_isCombinatorialSphere

/-- info: 'TopComb.Triangulates.isPLSphere_of_isCombinatorialSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Triangulates.isPLSphere_of_isCombinatorialSphere

#check TopComb.IsPLSphere.isPLBall_coneSet

/-- info: 'TopComb.IsPLSphere.isPLBall_coneSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsPLSphere.isPLBall_coneSet

#check TopComb.IsPLBallE.isPLBall_coneSet

/-- info: 'TopComb.IsPLBallE.isPLBall_coneSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsPLBallE.isPLBall_coneSet

-- PL: derived neighbourhoods, collapses, cells, joins, boundaries of balls, cone extension, PL manifolds.

#check TopComb.derived_full

/-- info: 'TopComb.derived_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.derived_full

#check TopComb.CollapsesTo.derived

/-- info: 'TopComb.CollapsesTo.derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.CollapsesTo.derived

#check TopComb.IsConvexCell.isPLSphere_intrinsicFrontier

/-- info: 'TopComb.IsConvexCell.isPLSphere_intrinsicFrontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsConvexCell.isPLSphere_intrinsicFrontier

#check TopComb.IsConvexCell.polyCollapsible

/-- info: 'TopComb.IsConvexCell.polyCollapsible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsConvexCell.polyCollapsible

#check TopComb.IsPLSphere.join

/-- info: 'TopComb.IsPLSphere.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsPLSphere.join

#check TopComb.IsPLBallE.join

/-- info: 'TopComb.IsPLBallE.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsPLBallE.join

#check TopComb.IsPLBallE.isPLSphere_plBoundary

/-- info: 'TopComb.IsPLBallE.isPLSphere_plBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsPLBallE.isPLSphere_plBoundary

#check TopComb.PLEquiv.exists_coneExtension

/-- info: 'TopComb.PLEquiv.exists_coneExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.PLEquiv.exists_coneExtension

#check TopComb.PLEquiv.exists_coneExtension_pair

/-- info: 'TopComb.PLEquiv.exists_coneExtension_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.PLEquiv.exists_coneExtension_pair

#check TopComb.Triangulates.isPLManifold

/-- info: 'TopComb.Triangulates.isPLManifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Triangulates.isPLManifold

#check TopComb.IsPLSphere.isPLManifold

/-- info: 'TopComb.IsPLSphere.isPLManifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsPLSphere.isPLManifold

-- Sublevel neighbourhoods of compact polyhedra are well defined, preserving subpolyhedra.

#check TopComb.eventually_exists_sublevel_equiv_rel

/-- info: 'TopComb.eventually_exists_sublevel_equiv_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.eventually_exists_sublevel_equiv_rel

#check TopComb.simplicialNbhd_mem_nhdsWithin

/-- info: 'TopComb.simplicialNbhd_mem_nhdsWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.simplicialNbhd_mem_nhdsWithin

-- PL: cone neighbourhoods and their uniqueness (pair form), links in PL manifolds are spheres or balls, the boundary via ball links.

#check TopComb.IsConeNbhd.nonempty_plEquiv

/-- info: 'TopComb.IsConeNbhd.nonempty_plEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsConeNbhd.nonempty_plEquiv

#check TopComb.IsConeNbhd.exists_plEquiv_rel

/-- info: 'TopComb.IsConeNbhd.exists_plEquiv_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsConeNbhd.exists_plEquiv_rel

#check TopComb.isConeNbhd_faceLink

/-- info: 'TopComb.isConeNbhd_faceLink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isConeNbhd_faceLink

#check TopComb.IsPLManifold.vertexLink

/-- info: 'TopComb.IsPLManifold.vertexLink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsPLManifold.vertexLink

#check TopComb.IsPLManifold.faceLink

/-- info: 'TopComb.IsPLManifold.faceLink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsPLManifold.faceLink

#check TopComb.IsPLManifold.isPLBall_vertexLink_iff

/-- info: 'TopComb.IsPLManifold.isPLBall_vertexLink_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsPLManifold.isPLBall_vertexLink_iff

#check TopComb.IsPLSphere.not_isPLBall

/-- info: 'TopComb.IsPLSphere.not_isPLBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsPLSphere.not_isPLBall

#check TopComb.IsPLManifold.isPLSphere_vertexLink_iff

/-- info: 'TopComb.IsPLManifold.isPLSphere_vertexLink_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsPLManifold.isPLSphere_vertexLink_iff

-- An affine projection becomes simplicial after subdivision (RS 2.14, linear case), for Lemma CYL.

#check TopComb.exists_isSubdivision_simplicial_of_linear

/-- info: 'TopComb.exists_isSubdivision_simplicial_of_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_isSubdivision_simplicial_of_linear

#check TopComb.IsSubdivision.triangulates_subcomplexIn

/-- info: 'TopComb.IsSubdivision.triangulates_subcomplexIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsSubdivision.triangulates_subcomplexIn

-- A PL map becomes simplicial after subdividing domain and range, with given subpolyhedra as subcomplexes (RS 2.14–2.16; makes TriangulateStmt a theorem).

#check TopComb.IsCompactPolyhedron.exists_triangulation_simplicial

/-- info: 'TopComb.IsCompactPolyhedron.exists_triangulation_simplicial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsCompactPolyhedron.exists_triangulation_simplicial

#check TopComb.IsCompactPolyhedron.exists_triangulation_simplicial_of_affine

/--
info: 'TopComb.IsCompactPolyhedron.exists_triangulation_simplicial_of_affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.IsCompactPolyhedron.exists_triangulation_simplicial_of_affine

-- Relative PL approximation, and π₂(GL⁺_n) = 0 on the cube for n ≥ 3.

#check TopComb.exists_pl_approx_rel

/-- info: 'TopComb.exists_pl_approx_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_pl_approx_rel

-- Relative PL approximation relative to a polyhedron A, the complement kept in the open ball (the form of RelPLApproxStmt).

#check TopComb.exists_pl_approx_rel_ball

/-- info: 'TopComb.exists_pl_approx_rel_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_pl_approx_rel_ball

-- A5(c) in corner form: absorption of a prism model region under the corner hypothesis (absolute and pair forms).

#check TopComb.absorbModelCornerStmt

/-- info: 'TopComb.absorbModelCornerStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.absorbModelCornerStmt

#check TopComb.exists_plEquiv_absCup_of_corner

/-- info: 'TopComb.exists_plEquiv_absCup_of_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_plEquiv_absCup_of_corner

#check TopComb.exists_plEquiv_cornerAbsorb

/-- info: 'TopComb.exists_plEquiv_cornerAbsorb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_plEquiv_cornerAbsorb

#check TopComb.exists_plEquiv_section_fix

/-- info: 'TopComb.exists_plEquiv_section_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_plEquiv_section_fix

#check TopComb.PLEquiv.exists_coneExtension_of_isCompactPolyhedron

/-- info: 'TopComb.PLEquiv.exists_coneExtension_of_isCompactPolyhedron' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.PLEquiv.exists_coneExtension_of_isCompactPolyhedron

#check TopComb.isPLManifold_slice

/-- info: 'TopComb.isPLManifold_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isPLManifold_slice

#check TopComb.isPLInteriorPoint_slice_iff

/-- info: 'TopComb.isPLInteriorPoint_slice_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isPLInteriorPoint_slice_iff

#check TopComb.prodJoin_link

/-- info: 'TopComb.prodJoin_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.prodJoin_link

-- Links in PL manifolds, pair form: cone neighbourhoods at boundary and interior points of a codimension-0 ball; links in PL balls.

#check TopComb.IsPLManifold.exists_isConeNbhd_of_mem_plBoundary

/-- info: 'TopComb.IsPLManifold.exists_isConeNbhd_of_mem_plBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsPLManifold.exists_isConeNbhd_of_mem_plBoundary

#check TopComb.IsPLManifold.exists_isConeNbhd_of_notMem_plBoundary

/-- info: 'TopComb.IsPLManifold.exists_isConeNbhd_of_notMem_plBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsPLManifold.exists_isConeNbhd_of_notMem_plBoundary

#check TopComb.IsPLBallE.isPLSphere_iff_isPLBall_of_isConeNbhd

/-- info: 'TopComb.IsPLBallE.isPLSphere_iff_isPLBall_of_isConeNbhd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsPLBallE.isPLSphere_iff_isPLBall_of_isConeNbhd

#check TopComb.IsPLInteriorPoint.isPLSphere_of_isConeNbhd

/-- info: 'TopComb.IsPLInteriorPoint.isPLSphere_of_isConeNbhd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsPLInteriorPoint.isPLSphere_of_isConeNbhd

#check TopComb.eventually_exists_sublevel_equiv_fix_agree

/-- info: 'TopComb.eventually_exists_sublevel_equiv_fix_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.eventually_exists_sublevel_equiv_fix_agree

#check TopComb.eventually_exists_sublevel_plEquiv_fix

/-- info: 'TopComb.eventually_exists_sublevel_plEquiv_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.eventually_exists_sublevel_plEquiv_fix

-- Lemma (C): a PL sphere minus a codimension-2 set is PL path-connected.

#check TopComb.IsPLSphere.joinedPL_diff

/-- info: 'TopComb.IsPLSphere.joinedPL_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsPLSphere.joinedPL_diff

#check TopComb.SpherePath.joinedPL_frontier

/-- info: 'TopComb.SpherePath.joinedPL_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SpherePath.joinedPL_frontier

-- Lemma (C′): injective PL arcs in a PL sphere minus a codim-2 set.

#check TopComb.IsPLSphere.joinedArc_diff

/-- info: 'TopComb.IsPLSphere.joinedArc_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsPLSphere.joinedArc_diff

-- Alexander's trick rel boundary; cube × ball.

#check TopComb.exists_plEquiv_rel_plBoundary

/-- info: 'TopComb.exists_plEquiv_rel_plBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_plEquiv_rel_plBoundary

#check TopComb.IsPLBallE.unitCube_prod

/-- info: 'TopComb.IsPLBallE.unitCube_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsPLBallE.unitCube_prod
