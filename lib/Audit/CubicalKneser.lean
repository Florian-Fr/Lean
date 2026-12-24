import TopComb.Kneser.NeighborhoodWedge

/-! # Axiom audit of the cubical Kneser complex

Prints the main results of `Kneser/CubicalMatching.lean`, `Kneser/CubicalSphereCount.lean`,
`Kneser/CubicalComplex.lean`, `Kneser/NeighborhoodWedge.lean`, `Morse/Involution.lean`,
`Morse/ProductCells.lean` and `Nerve/GaloisCollapse.lean` and checks that each depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/CubicalKneser.lean`. -/

#check TopComb.PosetMatching.ofInvolution
/--
info: 'TopComb.PosetMatching.ofInvolution' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.ofInvolution

#check TopComb.PosetMatching.mem_critical_ofInvolution
/--
info: 'TopComb.PosetMatching.mem_critical_ofInvolution' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.mem_critical_ofInvolution

#check TopComb.ProductComplex.cellPosetIso
/--
info: 'TopComb.ProductComplex.cellPosetIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.cellPosetIso

#check TopComb.ProductComplex.collapsesTo
/--
info: 'TopComb.ProductComplex.collapsesTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.collapsesTo

#check TopComb.ProductComplex.nonempty_homotopyEquiv_sphereBouquet
/--
info: 'TopComb.ProductComplex.nonempty_homotopyEquiv_sphereBouquet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.nonempty_homotopyEquiv_sphereBouquet

#check TopComb.ProductComplex.nonempty_homotopyEquiv_sphereBouquet_orderComplex
/--
info: 'TopComb.ProductComplex.nonempty_homotopyEquiv_sphereBouquet_orderComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.nonempty_homotopyEquiv_sphereBouquet_orderComplex

#check TopComb.Nerve.collapsesTo_map_orderComplex_of_galoisInsertion
/--
info: 'TopComb.Nerve.collapsesTo_map_orderComplex_of_galoisInsertion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.collapsesTo_map_orderComplex_of_galoisInsertion

#check TopComb.Nerve.exists_homotopyEquiv_orderComplexMap_of_galoisInsertion
/--
info: 'TopComb.Nerve.exists_homotopyEquiv_orderComplexMap_of_galoisInsertion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_homotopyEquiv_orderComplexMap_of_galoisInsertion

#check TopComb.KneserPair.involutive_flip
/--
info: 'TopComb.KneserPair.involutive_flip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserPair.involutive_flip

#check TopComb.KneserPair.matching
/--
info: 'TopComb.KneserPair.matching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserPair.matching

#check TopComb.KneserPair.isAcyclic_matching
/--
info: 'TopComb.KneserPair.isAcyclic_matching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserPair.isAcyclic_matching

#check TopComb.KneserPair.mem_critical_matching
/--
info: 'TopComb.KneserPair.mem_critical_matching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserPair.mem_critical_matching

#check TopComb.KneserPair.isCriticalPair_iff
/--
info: 'TopComb.KneserPair.isCriticalPair_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserPair.isCriticalPair_iff

#check TopComb.KneserPair.card_isCriticalPair
/--
info: 'TopComb.KneserPair.card_isCriticalPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserPair.card_isCriticalPair

#check TopComb.cubicalKneserComplex
/--
info: 'TopComb.cubicalKneserComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cubicalKneserComplex

#check TopComb.cubicalKneserIso
/-- info: 'TopComb.cubicalKneserIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cubicalKneserIso

#check TopComb.dim_add_card_add_card
/--
info: 'TopComb.dim_add_card_add_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dim_add_card_add_card

#check TopComb.isMax_iff
/-- info: 'TopComb.isMax_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMax_iff

#check TopComb.isMin_iff
/-- info: 'TopComb.isMin_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMin_iff

#check TopComb.exists_dim_eq
/-- info: 'TopComb.exists_dim_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_dim_eq

#check TopComb.vertexCell_mem_cubicalKneserComplex
/--
info: 'TopComb.vertexCell_mem_cubicalKneserComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vertexCell_mem_cubicalKneserComplex

#check TopComb.KneserPair.iccIso
/-- info: 'TopComb.KneserPair.iccIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserPair.iccIso

#check TopComb.KneserPair.sphereCount_eq_sum
/--
info: 'TopComb.KneserPair.sphereCount_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserPair.sphereCount_eq_sum

#check TopComb.cubicalKneserMatching
/--
info: 'TopComb.cubicalKneserMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cubicalKneserMatching

#check TopComb.isAcyclic_cubicalKneserMatching
/--
info: 'TopComb.isAcyclic_cubicalKneserMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAcyclic_cubicalKneserMatching

#check TopComb.mem_critical_cubicalKneserMatching
/--
info: 'TopComb.mem_critical_cubicalKneserMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_critical_cubicalKneserMatching

#check TopComb.nonempty_homotopyEquiv_sphereBouquet_cubicalKneserComplex
/--
info: 'TopComb.nonempty_homotopyEquiv_sphereBouquet_cubicalKneserComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_sphereBouquet_cubicalKneserComplex

#check TopComb.kneserFaceInsertion
/--
info: 'TopComb.kneserFaceInsertion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kneserFaceInsertion

#check TopComb.collapsesTo_kneserLayer
/--
info: 'TopComb.collapsesTo_kneserLayer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collapsesTo_kneserLayer

#check TopComb.kneserBipInsertion
/-- info: 'TopComb.kneserBipInsertion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kneserBipInsertion

#check TopComb.collapsesTo_kneserPair
/--
info: 'TopComb.collapsesTo_kneserPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collapsesTo_kneserPair

#check TopComb.nonempty_homotopyEquiv_cubicalKneserComplex
/--
info: 'TopComb.nonempty_homotopyEquiv_cubicalKneserComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_cubicalKneserComplex

#check TopComb.nonempty_homotopyEquiv_sphereBouquet_kneser
/--
info: 'TopComb.nonempty_homotopyEquiv_sphereBouquet_kneser' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_sphereBouquet_kneser

#check TopComb.nonempty_homotopyEquiv_orderComplex_layer
/--
info: 'TopComb.nonempty_homotopyEquiv_orderComplex_layer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_orderComplex_layer

#check TopComb.mem_neighborhoodPre_kneserGraph_two_mul
/--
info: 'TopComb.mem_neighborhoodPre_kneserGraph_two_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_neighborhoodPre_kneserGraph_two_mul

#check TopComb.KneserPair.sphereCount_two_mul
/--
info: 'TopComb.KneserPair.sphereCount_two_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KneserPair.sphereCount_two_mul

#check TopComb.nonempty_homotopyEquiv_sphereBouquet_kneser_two_mul
/--
info: 'TopComb.nonempty_homotopyEquiv_sphereBouquet_kneser_two_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_sphereBouquet_kneser_two_mul
