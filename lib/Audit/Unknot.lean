import TopComb.Unknot.Annulus
import TopComb.Unknot.BallCollapse
import TopComb.Unknot.BallComplement
import TopComb.Unknot.Base
import TopComb.Unknot.BaseStep
import TopComb.Unknot.BlisterProof
import TopComb.Unknot.CollarPush
import TopComb.Unknot.Cells
import TopComb.Unknot.CollapseImage
import TopComb.Unknot.CollapseToPoint
import TopComb.Unknot.ColumnPair
import TopComb.Unknot.ConeBall
import TopComb.Unknot.ConeBoundary
import TopComb.Unknot.ConeSetCollapse
import TopComb.Unknot.ConeSkeleton
import TopComb.Unknot.ConeStdBridge
import TopComb.Unknot.ConeTrick
import TopComb.Unknot.CornerC2
import TopComb.Unknot.CubeBridge
import TopComb.Unknot.CubeChart
import TopComb.Unknot.CubeForms
import TopComb.Unknot.CylCollapse
import TopComb.Unknot.Dominate
import TopComb.Unknot.Expansion
import TopComb.Unknot.ExpansionInv
import TopComb.Unknot.FrontierFn
import TopComb.Unknot.GaugeChart
import TopComb.Unknot.Glue
import TopComb.Unknot.Lemma19
import TopComb.Unknot.Lemma20
import TopComb.Unknot.Lemma20Contact
import TopComb.Unknot.Lemma22
import TopComb.Unknot.Lemma23
import TopComb.Unknot.Lemma23Raise
import TopComb.Unknot.Lemma23Stage
import TopComb.Unknot.Lemma23Start
import TopComb.Unknot.LinkBoundary
import TopComb.Unknot.LinkPair
import TopComb.Unknot.LinkPairUse
import TopComb.Unknot.LocatedRefine
import TopComb.Unknot.NbhdFn
import TopComb.Unknot.NonverticalSimplex
import TopComb.Unknot.PairCollarProof
import TopComb.Unknot.PairNbhdChain
import TopComb.Unknot.PairNbhdCharts
import TopComb.Unknot.PairNbhdCollar
import TopComb.Unknot.PairNbhdInterior
import TopComb.Unknot.PairNbhdLocal
import TopComb.Unknot.PairNbhdStep
import TopComb.Unknot.PointCollapse
import TopComb.Unknot.PrismComplex
import TopComb.Unknot.RegionCollapse
import TopComb.Unknot.RelExtension
import TopComb.Unknot.S0Pair
import TopComb.Unknot.SigmaRegion
import TopComb.Unknot.SigmaStep
import TopComb.Unknot.SimplexCollapse
import TopComb.Unknot.SimplexDir
import TopComb.Unknot.SimplicialStep
import TopComb.Unknot.Standard
import TopComb.Unknot.SublevelBall
import TopComb.Unknot.SunnyChain
import TopComb.Unknot.SunnySequence
import TopComb.Unknot.Transport
import TopComb.Unknot.UnknotInduction
import TopComb.Unknot.VertexMove
import TopComb.Unknot.VerticalCollapse
import TopComb.Unknot.VerticalGP
import TopComb.Unknot.Wedge
import TopComb.Unknot.WedgeLemma
import TopComb.Unknot.ZeemanStep
import TopComb.Unknot.FaceGlue

/-! # Axiom audit: Unknot

Axiom audit of Zeeman's unknotting of ball pairs in codimension `≥ 3`, collars and Lemma 23
(`TopComb/Unknot/`), from the MWPos program. It imports only the modules it checks.
For each main result (130 here), a `#guard_msgs` check that its axioms are only `propext`,
`Classical.choice` and `Quot.sound`. Run by `scripts/verify.sh` as `lake env lean
-DwarningAsError=true Audit/Unknot.lean`. -/

-- The canonical derived neighbourhood function is a neighbourhood function. PL: a PL sphere is not a PL ball; vertex links are spheres exactly off the boundary.

#check TopComb.isNbhdFn_derivedNbhdFn

/-- info: 'TopComb.isNbhdFn_derivedNbhdFn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isNbhdFn_derivedNbhdFn

-- Unknotting: standard pairs; A4 cone pairs, A5(a) gluing, E1 (S_n from P_n), E2: ZeemanU1Stmt from P_p for all p.

#check TopComb.IsStdSpherePair.isStdBallPair_coneSet

/-- info: 'TopComb.IsStdSpherePair.isStdBallPair_coneSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsStdSpherePair.isStdBallPair_coneSet

#check TopComb.IsStdBallPair.isStdSpherePair_union

/-- info: 'TopComb.IsStdBallPair.isStdSpherePair_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsStdBallPair.isStdSpherePair_union

#check TopComb.unknotSphereStmt_of

/-- info: 'TopComb.unknotSphereStmt_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.unknotSphereStmt_of

#check TopComb.exists_cubeUnknot

/-- info: 'TopComb.exists_cubeUnknot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_cubeUnknot

-- Unknotting: polyhedral collapses by model prisms (Zeeman Ch. IV), prismwise and vertical collapses, Zeeman's wedge.

#check TopComb.collapses_iUnion_cells

/-- info: 'TopComb.collapses_iUnion_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.collapses_iUnion_cells

#check TopComb.isCollapseCell_simplex

/-- info: 'TopComb.isCollapseCell_simplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isCollapseCell_simplex

#check TopComb.collapses_prismComplex

/-- info: 'TopComb.collapses_prismComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.collapses_prismComplex

#check TopComb.exists_enum_cell

/-- info: 'TopComb.exists_enum_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_enum_cell

#check TopComb.exists_prism_image_cell

/-- info: 'TopComb.exists_prism_image_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_prism_image_cell

#check TopComb.exists_sweep_under

/-- info: 'TopComb.exists_sweep_under' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_sweep_under

#check TopComb.collapses_under

/-- info: 'TopComb.collapses_under' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.collapses_under

#check TopComb.collapses_convexHull_point

/-- info: 'TopComb.collapses_convexHull_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.collapses_convexHull_point

#check TopComb.mem_wedge_iff

/-- info: 'TopComb.mem_wedge_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.mem_wedge_iff

-- Unknotting: P_0, S_0, A5(b), the relative cube form E3.

#check TopComb.unknotBallStmt_zero

/-- info: 'TopComb.unknotBallStmt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.unknotBallStmt_zero

#check TopComb.IsStdBallPair.exists_face

/-- info: 'TopComb.IsStdBallPair.exists_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsStdBallPair.exists_face

#check TopComb.exists_cubeUnknot_rel

/-- info: 'TopComb.exists_cubeUnknot_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_cubeUnknot_rel

-- Unknotting: Zeeman's Lemma 20 in column form along a linear sunny collapse sequence; collapses_column is unconditional (the wedge condition is proved, wedgeCond_of_cell). Domination of PL functions.

#check TopComb.collapses_shadowAbove

/-- info: 'TopComb.collapses_shadowAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.collapses_shadowAbove

#check TopComb.collapses_sunnySeq

/-- info: 'TopComb.collapses_sunnySeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.collapses_sunnySeq

#check TopComb.collapses_column

/-- info: 'TopComb.collapses_column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.collapses_column

#check TopComb.exists_le_mul_of_isPLOn

/-- info: 'TopComb.exists_le_mul_of_isPLOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_le_mul_of_isPLOn

-- The δ-lemma (Zeeman's wedge), and Lemma 20 from the wedge condition.

#check TopComb.wedgeCond_of_cell

/-- info: 'TopComb.wedgeCond_of_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.wedgeCond_of_cell

#check TopComb.collapses_column_of_wedge

/-- info: 'TopComb.collapses_column_of_wedge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.collapses_column_of_wedge

-- Vertical general position by small vertex moves (Zeeman's Lemma 22, vertex part).

#check TopComb.VerticalGP.exists_verticalGP_cube

/-- info: 'TopComb.VerticalGP.exists_verticalGP_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VerticalGP.exists_verticalGP_cube

#check TopComb.VerticalGP.exists_genPosOn_insert

/-- info: 'TopComb.VerticalGP.exists_genPosOn_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VerticalGP.exists_genPosOn_insert

-- The PL cube chart (ℓ¹ ↔ sup), standard pairs in the cube model, PL unknotting in the cube, the PL cube form of U1 for the local theorems for r ≥ 3.

#check TopComb.exists_plEquiv_crossBall_cube

/-- info: 'TopComb.exists_plEquiv_crossBall_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_plEquiv_crossBall_cube

#check TopComb.isStdBallPair_iff_cube

/-- info: 'TopComb.isStdBallPair_iff_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isStdBallPair_iff_cube

#check TopComb.exists_cubeUnknotPL

/-- info: 'TopComb.exists_cubeUnknotPL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_cubeUnknotPL

-- Unknotting, local flatness: link pairs (B2) and local flatness (B3), modulo BoundaryStmt, LinkBoundaryStmt, ConeStdBallPairStmt.

#check TopComb.exists_linkPair

/-- info: 'TopComb.exists_linkPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_linkPair

#check TopComb.locallyFlatSphereStmt_of_boundary

/-- info: 'TopComb.locallyFlatSphereStmt_of_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.locallyFlatSphereStmt_of_boundary

#check TopComb.isLocallyFlatPair_of_boundary

/-- info: 'TopComb.isLocallyFlatPair_of_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isLocallyFlatPair_of_boundary

-- Unknotting: the cube bridge (unitCube ↔ [-1,1], products), and S_n from P_{n+1} by coning (no ball-complement input).

#check TopComb.plEquivSphereProd

/-- info: 'TopComb.plEquivSphereProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.plEquivSphereProd

#check TopComb.isPLBall_closedBall_prod

/-- info: 'TopComb.isPLBall_closedBall_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isPLBall_closedBall_prod

#check TopComb.unknotSphereStmt_of_succ

/-- info: 'TopComb.unknotSphereStmt_of_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.unknotSphereStmt_of_succ

#check TopComb.plBoundary_coneSet

/-- info: 'TopComb.plBoundary_coneSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.plBoundary_coneSet

-- A PL-injective image of a cube collapses onto the image of any interior point (prism collapses); the sweep engine.

#check TopComb.collapses_image_cube

/-- info: 'TopComb.collapses_image_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.collapses_image_cube

#check TopComb.collapses_image_sweep_of_isPLOn

/-- info: 'TopComb.collapses_image_sweep_of_isPLOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.collapses_image_sweep_of_isPLOn

-- Non-vertical simplices from finite fibres; simplicial elementary collapses as prism collapses.

#check TopComb.affineIndependent_fst_of_finite_fibres

/-- info: 'TopComb.affineIndependent_fst_of_finite_fibres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.affineIndependent_fst_of_finite_fibres

#check TopComb.convexHull_inter_space_of_isFreePair

/-- info: 'TopComb.convexHull_inter_space_of_isFreePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.convexHull_inter_space_of_isFreePair

-- Unknotting, local flatness: the boundary of a PL ball/sphere via links, links at boundary points, local flatness (B3) modulo A4 for ball pairs.

#check TopComb.boundaryStmt

/-- info: 'TopComb.boundaryStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.boundaryStmt

#check TopComb.linkBoundaryStmt

/-- info: 'TopComb.linkBoundaryStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.linkBoundaryStmt

#check TopComb.locallyFlatSphereStmt

/-- info: 'TopComb.locallyFlatSphereStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.locallyFlatSphereStmt

#check TopComb.isLocallyFlatPair_of_isProperBallPair'

/-- info: 'TopComb.isLocallyFlatPair_of_isProperBallPair'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isLocallyFlatPair_of_isProperBallPair'

-- Unknotting, local flatness, n = 0 base cases: S₀ local flatness without hypothesis; S₀ from BallComplementStmt alone.

#check TopComb.locallyFlatSphereStmt_zero

/-- info: 'TopComb.locallyFlatSphereStmt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.locallyFlatSphereStmt_zero

#check TopComb.unknotSphereStmt_zero'

/-- info: 'TopComb.unknotSphereStmt_zero'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.unknotSphereStmt_zero'

-- C2 from AbsorbModelStmt for kept-contact prism collapses; C3 from C2.

#check TopComb.expansionInv_of_keptIn

/-- info: 'TopComb.expansionInv_of_keptIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.expansionInv_of_keptIn

#check TopComb.collapseNbhd_of_keptIn

/-- info: 'TopComb.collapseNbhd_of_keptIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.collapseNbhd_of_keptIn

#check TopComb.collapseNbhdStmt_of_expansionInvStmt

/-- info: 'TopComb.collapseNbhdStmt_of_expansionInvStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.collapseNbhdStmt_of_expansionInvStmt

#check TopComb.exists_isNbhdFn_frontier

/-- info: 'TopComb.exists_isNbhdFn_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_isNbhdFn_frontier

#check TopComb.prismCollapse_iff_elemCollapse

/-- info: 'TopComb.prismCollapse_iff_elemCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.prismCollapse_iff_elemCollapse

-- PL gauge charts, the half cross-polytope pair, A4 for ball pairs (ConeStdBallPairStmt); B3 without hypotheses beyond P/S in lower dimension.

#check TopComb.exists_plGaugeChart

/-- info: 'TopComb.exists_plGaugeChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_plGaugeChart

#check TopComb.exists_plEquiv_crossBall_half

/-- info: 'TopComb.exists_plEquiv_crossBall_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_plEquiv_crossBall_half

#check TopComb.IsStdBallPair.isStdBallPair_coneSet

/-- info: 'TopComb.IsStdBallPair.isStdBallPair_coneSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsStdBallPair.isStdBallPair_coneSet

#check TopComb.coneStdBallPairStmt

/-- info: 'TopComb.coneStdBallPairStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.coneStdBallPairStmt

#check TopComb.IsProperBallPair.isLocallyFlatPair_of_unknot

/-- info: 'TopComb.IsProperBallPair.isLocallyFlatPair_of_unknot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsProperBallPair.isLocallyFlatPair_of_unknot

-- Vertex-move stability (ambient PL homeomorphism of the column) and Zeeman's Lemma 22 in the form collapses_column uses.

#check TopComb.exists_lemma22

/-- info: 'TopComb.exists_lemma22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_lemma22

#check TopComb.VertexMove.exists_plEquiv_moveVertices

/-- info: 'TopComb.VertexMove.exists_plEquiv_moveVertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VertexMove.exists_plEquiv_moveVertices

#check TopComb.VertexMove.lipOn_of_closed_cover

/-- info: 'TopComb.VertexMove.lipOn_of_closed_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VertexMove.lipOn_of_closed_cover

#check TopComb.VertexMove.coord_eq_zero_of_not_mem_interior

/-- info: 'TopComb.VertexMove.coord_eq_zero_of_not_mem_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VertexMove.coord_eq_zero_of_not_mem_interior

#check TopComb.VerticalGP.isNonverticalPoly_realize

/-- info: 'TopComb.VerticalGP.isNonverticalPoly_realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VerticalGP.isNonverticalPoly_realize

#check TopComb.VerticalGP.exists_genPosOn

/-- info: 'TopComb.VerticalGP.exists_genPosOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VerticalGP.exists_genPosOn

-- C5 and Zeeman's unknotting induction from Lemma 23, C3, C4 and the ball complement; the r = 2 theorem from these four inputs.

#check TopComb.unknotBallStmt_all

#check TopComb.unknot_all

/-- info: 'TopComb.unknot_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.unknot_all

#check TopComb.unknotBallStmt_succ

/-- info: 'TopComb.unknotBallStmt_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.unknotBallStmt_succ

#check TopComb.exists_column_pair

/-- info: 'TopComb.exists_column_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_column_pair

#check TopComb.card_le_of_convexHull_subset

/-- info: 'TopComb.card_le_of_convexHull_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.card_le_of_convexHull_subset

#check TopComb.PLEquiv.exists_extend_plBoundary

/-- info: 'TopComb.PLEquiv.exists_extend_plBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.PLEquiv.exists_extend_plBoundary

#check TopComb.plBoundary_eq_frontier_of_finrank

/-- info: 'TopComb.plBoundary_eq_frontier_of_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.plBoundary_eq_frontier_of_finrank

#check TopComb.exists_mapComplex

/-- info: 'TopComb.exists_mapComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_mapComplex

-- Lemma CYL (for Lemma 23): simplicial collapse of a cylindrical complex onto its top.

#check TopComb.Cyl.collapsesTo_topSet

/-- info: 'TopComb.Cyl.collapsesTo_topSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Cyl.collapsesTo_topSet

#check TopComb.Cyl.coface_eq_insert

/-- info: 'TopComb.Cyl.coface_eq_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Cyl.coface_eq_insert

-- Column forms of the unknotting induction; for RS 3.27: sublevel comparison fixing the agreement set.

#check TopComb.collapsesNbhdColumnStmt_of

/-- info: 'TopComb.collapsesNbhdColumnStmt_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.collapsesNbhdColumnStmt_of

#check TopComb.nbhdStdColumnStmt_of

/-- info: 'TopComb.nbhdStdColumnStmt_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.nbhdStdColumnStmt_of

-- Lemma 23 infrastructure: sunny chains, the transport bridge, the stage induction, cone skeleta; C4 tools: Lemma 19, cone-neighbourhood pairs, one standard neighbourhood suffices; linear-frame genericity k = 1.

#check TopComb.collapses_column_of_sunnyChain

/-- info: 'TopComb.collapses_column_of_sunnyChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.collapses_column_of_sunnyChain

#check TopComb.sunnyChain_image_of_collapsesTo

/-- info: 'TopComb.sunnyChain_image_of_collapsesTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.sunnyChain_image_of_collapsesTo

#check TopComb.exists_sunnyChain_point

/-- info: 'TopComb.exists_sunnyChain_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_sunnyChain_point

#check TopComb.collapses_column_of_coneEmbedding

/-- info: 'TopComb.collapses_column_of_coneEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.collapses_column_of_coneEmbedding

#check TopComb.exists_subdivision_cone_skeleton

/-- info: 'TopComb.exists_subdivision_cone_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_subdivision_cone_skeleton

#check TopComb.IsStdBallPair.union_of_face

/-- info: 'TopComb.IsStdBallPair.union_of_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsStdBallPair.union_of_face

#check TopComb.IsStdBallPair.union_of_properFace

/-- info: 'TopComb.IsStdBallPair.union_of_properFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsStdBallPair.union_of_properFace

#check TopComb.IsProperBallPair.isStdBallPair_coneNbhd

/-- info: 'TopComb.IsProperBallPair.isStdBallPair_coneNbhd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsProperBallPair.isStdBallPair_coneNbhd

#check TopComb.eventually_isStdBallPair_sublevel

/-- info: 'TopComb.eventually_isStdBallPair_sublevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.eventually_isStdBallPair_sublevel

-- Located collapses, the Lemma 23 region step, junction htrG and rel-boundary extension, cone-building numerics.

#check TopComb.collapsesIn_of_elemCollapse

/-- info: 'TopComb.collapsesIn_of_elemCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.collapsesIn_of_elemCollapse

#check TopComb.Collapses.collapsesIn

/-- info: 'TopComb.Collapses.collapsesIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Collapses.collapsesIn

#check TopComb.Stage.sunnyChain_region

/-- info: 'TopComb.Stage.sunnyChain_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Stage.sunnyChain_region

#check TopComb.exists_relHomeo_of_isStdBallPair

/-- info: 'TopComb.exists_relHomeo_of_isStdBallPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_relHomeo_of_isStdBallPair

-- C2 and C3 unconditional (via the corner absorption and the staircase refinement); C3 for annotated chains in any compact polyhedron.

#check TopComb.expansionInvStmt

/-- info: 'TopComb.expansionInvStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.expansionInvStmt

#check TopComb.collapseNbhdStmt

/-- info: 'TopComb.collapseNbhdStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.collapseNbhdStmt

#check TopComb.collapseNbhd_of_chain

/-- info: 'TopComb.collapseNbhd_of_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.collapseNbhd_of_chain

#check TopComb.expansionInvStmt_of_absorb

/-- info: 'TopComb.expansionInvStmt_of_absorb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.expansionInvStmt_of_absorb

#check TopComb.collapseNbhdStmt_of_absorb

/-- info: 'TopComb.collapseNbhdStmt_of_absorb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.collapseNbhdStmt_of_absorb

-- Lemma 23, geometry of steps S3–S4: region fibres are segments, the top set is closed; no face of the top simplex is parallel to u.

#check TopComb.Stage.add_smul_mem_region

/-- info: 'TopComb.Stage.add_smul_mem_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Stage.add_smul_mem_region

#check TopComb.Stage.isClosed_topSet_region

/-- info: 'TopComb.Stage.isClosed_topSet_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Stage.isClosed_topSet_region

#check TopComb.Stage.uInterior_simplex

/-- info: 'TopComb.Stage.uInterior_simplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Stage.uInterior_simplex

-- C4: expansion invariance along chains with a preserved set; point neighbourhoods standard; C4 from ExpansionInv P D {x₀} D.

#check TopComb.expansionInv_of_reflTransGen

/-- info: 'TopComb.expansionInv_of_reflTransGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.expansionInv_of_reflTransGen

#check TopComb.IsProperBallPair.eventually_isStdBallPair_point

/-- info: 'TopComb.IsProperBallPair.eventually_isStdBallPair_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsProperBallPair.eventually_isStdBallPair_point

#check TopComb.IsProperBallPair.eventually_isStdBallPair_of_expansionInv

/--
info: 'TopComb.IsProperBallPair.eventually_isStdBallPair_of_expansionInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.IsProperBallPair.eventually_isStdBallPair_of_expansionInv

-- RS 3.27: simplicial-to-prism collapse bridge, corner prism cells, cut-down from Lemma X and the supported step; general position threading; Lemma 23 step engines; C3 in MapsPair form.

#check TopComb.collapses_of_polyCollapsible

/-- info: 'TopComb.collapses_of_polyCollapsible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.collapses_of_polyCollapsible

#check TopComb.collapseToPointStmt

/-- info: 'TopComb.collapseToPointStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.collapseToPointStmt

#check TopComb.collapseNbhd_of_chain_mapsPair

/-- info: 'TopComb.collapseNbhd_of_chain_mapsPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.collapseNbhd_of_chain_mapsPair

#check TopComb.Stage.sunnyChain_sigma

/-- info: 'TopComb.Stage.sunnyChain_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Stage.sunnyChain_sigma

#check TopComb.Stage.sunnyChain_blister

/-- info: 'TopComb.Stage.sunnyChain_blister' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Stage.sunnyChain_blister

-- C4, interior part: located pair steps through standard charts, centred charts, the boundary-step reduction.

#check TopComb.expansionInv_of_chart

/-- info: 'TopComb.expansionInv_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.expansionInv_of_chart

#check TopComb.expansionInv_of_centredCharts

/-- info: 'TopComb.expansionInv_of_centredCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.expansionInv_of_centredCharts

#check TopComb.IsProperBallPair.exists_centredChart

/-- info: 'TopComb.IsProperBallPair.exists_centredChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsProperBallPair.exists_centredChart

#check TopComb.IsProperBallPair.eventually_isStdBallPair_of_boundaryStep

/--
info: 'TopComb.IsProperBallPair.eventually_isStdBallPair_of_boundaryStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.IsProperBallPair.eventually_isStdBallPair_of_boundaryStep

#check TopComb.IsProperBallPair.eventually_isStdBallPair_of_expansionInv

/--
info: 'TopComb.IsProperBallPair.eventually_isStdBallPair_of_expansionInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.IsProperBallPair.eventually_isStdBallPair_of_expansionInv

-- RS 3.27 in a PL manifold and cut-down, unconditional.

#check TopComb.supportedC2Stmt

/-- info: 'TopComb.supportedC2Stmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.supportedC2Stmt

-- Hanging blisters.

#check TopComb.blisterStmt

/-- info: 'TopComb.blisterStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.blisterStmt

-- RS Cor. 3.13: the complement of a ball in a sphere; ball collars; the star form.

#check TopComb.UKCollar.ballComplementStmt

/-- info: 'TopComb.UKCollar.ballComplementStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.UKCollar.ballComplementStmt

#check TopComb.UKCollar.ballCollarStmt

/-- info: 'TopComb.UKCollar.ballCollarStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.UKCollar.ballCollarStmt

#check TopComb.UKCollar.starComplement_of_mem

/-- info: 'TopComb.UKCollar.starComplement_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.UKCollar.starComplement_of_mem

#check TopComb.UKCollar.starComplementStmt

/-- info: 'TopComb.UKCollar.starComplementStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.UKCollar.starComplementStmt

-- S0 with the pair clause: the located pair step for C4.

#check TopComb.s0PairStmt

/-- info: 'TopComb.s0PairStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.s0PairStmt

-- Lemma 23's start lemma and Lemma 20's contact-annotated chain.

#check TopComb.Lemma23Start.exists_coneEmbedding

/-- info: 'TopComb.Lemma23Start.exists_coneEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Lemma23Start.exists_coneEmbedding

#check TopComb.Lemma23Start.lemma23Stmt_of_stage

/-- info: 'TopComb.Lemma23Start.lemma23Stmt_of_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Lemma23Start.lemma23Stmt_of_stage

#check TopComb.L20Contact.chainC_column_base

/-- info: 'TopComb.L20Contact.chainC_column_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.L20Contact.chainC_column_base

#check TopComb.L20Contact.prismCollapseIn_chain_column

/-- info: 'TopComb.L20Contact.prismCollapseIn_chain_column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.L20Contact.prismCollapseIn_chain_column

-- Cone images collapse onto their apex (cf. Zeeman's Lemma 21).

#check TopComb.Collapses.image_of_isPLOn

/-- info: 'TopComb.Collapses.image_of_isPLOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Collapses.image_of_isPLOn

#check TopComb.collapses_coneSet

/-- info: 'TopComb.collapses_coneSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.collapses_coneSet

-- The PL annulus theorem.

#check TopComb.UKCollar.annulusStmt

/-- info: 'TopComb.UKCollar.annulusStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.UKCollar.annulusStmt

#check TopComb.UKCollar.exists_annulus_equiv

/-- info: 'TopComb.UKCollar.exists_annulus_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.UKCollar.exists_annulus_equiv

#check TopComb.Stage23.lemma23StageStmt_of_blisterFr

/-- info: 'TopComb.Stage23.lemma23StageStmt_of_blisterFr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Stage23.lemma23StageStmt_of_blisterFr

#check TopComb.Stage23.exists_above

/-- info: 'TopComb.Stage23.exists_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Stage23.exists_above

-- C4 from the pair collar: the boundary step in the external collar, transfer along pair homeomorphisms.

#check TopComb.pairNbhdStmt_of_collar

/-- info: 'TopComb.pairNbhdStmt_of_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.pairNbhdStmt_of_collar

#check TopComb.pairNbhdStmt_of_S0

/-- info: 'TopComb.pairNbhdStmt_of_S0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.pairNbhdStmt_of_S0

#check TopComb.PairCollar.expansionInv_extCollar

/-- info: 'TopComb.PairCollar.expansionInv_extCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.PairCollar.expansionInv_extCollar

#check TopComb.PairCollar.eventually_isStdBallPair_of_plEquiv

/-- info: 'TopComb.PairCollar.eventually_isStdBallPair_of_plEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.PairCollar.eventually_isStdBallPair_of_plEquiv

-- C3 from Lemma 20's annotated chain.

#check TopComb.collapsesNbhdColumnStmt

/-- info: 'TopComb.collapsesNbhdColumnStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.collapsesNbhdColumnStmt

#check TopComb.collapses_of_prismCollapseIn_chain

/-- info: 'TopComb.collapses_of_prismCollapseIn_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.collapses_of_prismCollapseIn_chain

-- The base step of Lemma 20; unknotting and r = 2 from the pair collar alone.

#check TopComb.L20Contact.baseStepStmt

/-- info: 'TopComb.L20Contact.baseStepStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.L20Contact.baseStepStmt

-- C4 and Zeeman's unknotting, unconditional; Skopenkov's Theorem 4.1 for r = 2, w > 0.

#check TopComb.UKCollar.pairCollarStmt_of

/-- info: 'TopComb.UKCollar.pairCollarStmt_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.UKCollar.pairCollarStmt_of

#check TopComb.pairNbhdStmt_all

/-- info: 'TopComb.pairNbhdStmt_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.pairNbhdStmt_all

-- Further guards (2026-12-18).

#check TopComb.UKCollar.exists_plEquiv_union_collar
/--
info: 'TopComb.UKCollar.exists_plEquiv_union_collar' depends on axioms: [propext,
  Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UKCollar.exists_plEquiv_union_collar

#check TopComb.plBoundary_halfCrossBall

/-- info: 'TopComb.plBoundary_halfCrossBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.plBoundary_halfCrossBall

#check TopComb.exists_halfChart

/-- info: 'TopComb.exists_halfChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_halfChart

#check TopComb.IsPLBallE.union_of_face

/-- info: 'TopComb.IsPLBallE.union_of_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsPLBallE.union_of_face
