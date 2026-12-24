import TopComb.Morse.HemisphereCollapse
import TopComb.Morse.Wedge

/-! # Axiom audit of discrete Morse theory for CW complexes

Prints the main results of `Morse/FreePair.lean`, `Morse/CellAttachment.lean`,
`Morse/CellPoset.lean`, `Morse/Main.lean`, `Morse/RegularComplex.lean`,
`Morse/SimplicialRealization.lean`, `Morse/ConvexFacet.lean`, `Morse/HemisphereCollapse.lean` and
`Morse/Wedge.lean` and checks that each depends on no axioms beyond `propext`, `Classical.choice`
and `Quot.sound`. Run with `lake env lean -DwarningAsError=true Audit/DiscreteMorse.lean`. -/

#check TopComb.DeformsOnto.exists_homotopyEquiv
/--
info: 'TopComb.DeformsOnto.exists_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DeformsOnto.exists_homotopyEquiv

#check TopComb.DeformsOnto.trans
/-- info: 'TopComb.DeformsOnto.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DeformsOnto.trans

#check TopComb.contractibleSpace_sphere_diff_openBall
/--
info: 'TopComb.contractibleSpace_sphere_diff_openBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_sphere_diff_openBall

#check TopComb.deformsOnto_closedBall_of_openBall
/--
info: 'TopComb.deformsOnto_closedBall_of_openBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.deformsOnto_closedBall_of_openBall

#check TopComb.deformsOnto_of_freePair
/--
info: 'TopComb.deformsOnto_of_freePair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.deformsOnto_of_freePair

#check TopComb.deformsOnto_union_openCell
/--
info: 'TopComb.deformsOnto_union_openCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.deformsOnto_union_openCell

#check TopComb.isPushout_of_isClosedMap
/--
info: 'TopComb.isPushout_of_isClosedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPushout_of_isClosedMap

#check TopComb.HasCWModel.union_openCell
/--
info: 'TopComb.HasCWModel.union_openCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasCWModel.union_openCell

#check TopComb.exists_homotopyEquiv_of_isPushout
/--
info: 'TopComb.exists_homotopyEquiv_of_isPushout' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_of_isPushout

#check TopComb.exists_homotopyEquiv_of_isPushout_of_eq
/--
info: 'TopComb.exists_homotopyEquiv_of_isPushout_of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_of_isPushout_of_eq

#check TopComb.CellPoset.subcomplexEquiv
/--
info: 'TopComb.CellPoset.subcomplexEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.subcomplexEquiv

#check TopComb.CellPoset.le_iff_closedCell_subset
/--
info: 'TopComb.CellPoset.le_iff_closedCell_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.le_iff_closedCell_subset

#check TopComb.CellPoset.isRegularPair_of_covBy
/--
info: 'TopComb.CellPoset.isRegularPair_of_covBy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.isRegularPair_of_covBy

#check TopComb.CellPoset.ElementaryCollapse.deformsOnto
/--
info: 'TopComb.CellPoset.ElementaryCollapse.deformsOnto' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.ElementaryCollapse.deformsOnto

#check TopComb.CellPoset.CollapsesTo.deformsOnto
/--
info: 'TopComb.CellPoset.CollapsesTo.deformsOnto' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.CollapsesTo.deformsOnto

#check TopComb.CellPoset.hasCWModel_of_filtration
/--
info: 'TopComb.CellPoset.hasCWModel_of_filtration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.hasCWModel_of_filtration

#check TopComb.CellPoset.exists_cwComplex_of_filtration
/--
info: 'TopComb.CellPoset.exists_cwComplex_of_filtration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.exists_cwComplex_of_filtration

#check TopComb.PosetMatching.IsAcyclic.reflTransGen_of_isInvariant
/--
info: 'TopComb.PosetMatching.IsAcyclic.reflTransGen_of_isInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.reflTransGen_of_isInvariant

#check TopComb.PosetMatching.IsAcyclic.collapsesTo_of_isInvariant
/--
info: 'TopComb.PosetMatching.IsAcyclic.collapsesTo_of_isInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.collapsesTo_of_isInvariant

#check TopComb.PosetMatching.IsAcyclic.collapsesTo
/--
info: 'TopComb.PosetMatching.IsAcyclic.collapsesTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.collapsesTo

#check TopComb.PosetMatching.IsAcyclic.hasCWModel
/--
info: 'TopComb.PosetMatching.IsAcyclic.hasCWModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.hasCWModel

#check TopComb.PosetMatching.IsAcyclic.exists_cwComplex_homotopyEquiv
/--
info: 'TopComb.PosetMatching.IsAcyclic.exists_cwComplex_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.exists_cwComplex_homotopyEquiv

#check TopComb.CellPoset.le_iff_of_isRegularCW
/--
info: 'TopComb.CellPoset.le_iff_of_isRegularCW' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.le_iff_of_isRegularCW

#check TopComb.CellPoset.isRegularPair_of_isRegularCW
/--
info: 'TopComb.CellPoset.isRegularPair_of_isRegularCW' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.isRegularPair_of_isRegularCW

#check TopComb.CellPoset.facePosetEquiv
/--
info: 'TopComb.CellPoset.facePosetEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.facePosetEquiv

#check TopComb.PosetMatching.IsAcyclic.exists_cwComplex_homotopyEquiv_of_facePoset
/--
info: 'TopComb.PosetMatching.IsAcyclic.exists_cwComplex_homotopyEquiv_of_facePoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.exists_cwComplex_homotopyEquiv_of_facePoset

#check TopComb.PosetMatching.IsAcyclic.collapsesTo_of_facePoset
/--
info: 'TopComb.PosetMatching.IsAcyclic.collapsesTo_of_facePoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.collapsesTo_of_facePoset

#check TopComb.CellPoset.faceEquiv
/--
info: 'TopComb.CellPoset.faceEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.faceEquiv

#check TopComb.CellPoset.polyFaceEquiv
/--
info: 'TopComb.CellPoset.polyFaceEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.polyFaceEquiv

#check TopComb.PosetMatching.IsAcyclic.exists_cwComplex_homotopyEquiv_poly
/--
info: 'TopComb.PosetMatching.IsAcyclic.exists_cwComplex_homotopyEquiv_poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.exists_cwComplex_homotopyEquiv_poly

#check TopComb.PosetMatching.IsAcyclic.exists_cwComplex_homotopyEquiv_realization
/--
info: 'TopComb.PosetMatching.IsAcyclic.exists_cwComplex_homotopyEquiv_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.exists_cwComplex_homotopyEquiv_realization

#check TopComb.exists_homeomorph_closedBall_of_gauge
/--
info: 'TopComb.exists_homeomorph_closedBall_of_gauge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_closedBall_of_gauge

#check TopComb.exists_homeomorph_closedBall_of_facet
/--
info: 'TopComb.exists_homeomorph_closedBall_of_facet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_closedBall_of_facet

#check TopComb.IsBallCollapse.deformsOnto
/--
info: 'TopComb.IsBallCollapse.deformsOnto' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBallCollapse.deformsOnto

#check TopComb.CellPoset.IsConvexPair.isHemispherePair
/--
info: 'TopComb.CellPoset.IsConvexPair.isHemispherePair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.IsConvexPair.isHemispherePair

#check TopComb.CellPoset.IsFreePair.isCellularCollapse
/--
info: 'TopComb.CellPoset.IsFreePair.isCellularCollapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.IsFreePair.isCellularCollapse

#check TopComb.CellPoset.isConvexPair_faceEquiv
/--
info: 'TopComb.CellPoset.isConvexPair_faceEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.isConvexPair_faceEquiv

#check TopComb.CellPoset.isCellularCollapse_of_elementaryCollapsesTo
/--
info: 'TopComb.CellPoset.isCellularCollapse_of_elementaryCollapsesTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.isCellularCollapse_of_elementaryCollapsesTo

#check TopComb.CellPoset.reflTransGen_isCellularCollapse_of_collapsesTo
/--
info: 'TopComb.CellPoset.reflTransGen_isCellularCollapse_of_collapsesTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.reflTransGen_isCellularCollapse_of_collapsesTo

#check TopComb.PosetMatching.IsAcyclic.reflTransGen_isCellularCollapse
/--
info: 'TopComb.PosetMatching.IsAcyclic.reflTransGen_isCellularCollapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.reflTransGen_isCellularCollapse

#check TopComb.PosetMatching.IsAcyclic.reflTransGen_isCellularCollapse_realization
/--
info: 'TopComb.PosetMatching.IsAcyclic.reflTransGen_isCellularCollapse_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.reflTransGen_isCellularCollapse_realization

#check TopComb.nonempty_homeomorph_sphereWedge
/--
info: 'TopComb.nonempty_homeomorph_sphereWedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_sphereWedge

#check TopComb.PosetMatching.IsAcyclic.nonempty_homotopyEquiv_sphereWedge
/--
info: 'TopComb.PosetMatching.IsAcyclic.nonempty_homotopyEquiv_sphereWedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.nonempty_homotopyEquiv_sphereWedge

#check TopComb.PosetMatching.IsAcyclic.nonempty_homotopyEquiv_sphereWedge_of_facePoset
/--
info: 'TopComb.PosetMatching.IsAcyclic.nonempty_homotopyEquiv_sphereWedge_of_facePoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.nonempty_homotopyEquiv_sphereWedge_of_facePoset

#check TopComb.PosetMatching.IsAcyclic.nonempty_homotopyEquiv_sphereWedge_poly
/--
info: 'TopComb.PosetMatching.IsAcyclic.nonempty_homotopyEquiv_sphereWedge_poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.nonempty_homotopyEquiv_sphereWedge_poly

#check TopComb.nonempty_homeomorph_sphereWedge_of_unique
/--
info: 'TopComb.nonempty_homeomorph_sphereWedge_of_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_sphereWedge_of_unique

#check TopComb.nonempty_homeomorph_sphereBouquet
/--
info: 'TopComb.nonempty_homeomorph_sphereBouquet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_sphereBouquet
