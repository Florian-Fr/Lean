import TopComb.CrossIndexG.SimplicialIndex
import TopComb.CrossIndexG.SimplicialComparison
import TopComb.CrossIndexG.SimplicialPartition
import TopComb.CrossIndexG.OrderComplexJoin
import TopComb.CrossIndexG.ExamplePGIndex
import TopComb.CrossIndexG.LargeGap

/-! # Axiom audit of arXiv:2605.12909, simplicial and topological side (part C)

Prints the main results of `TopComb/CrossIndexG/{SimplicialIndex, SimplicialComparison,
SimplicialPartition, OrderComplexJoin, ExamplePGIndex, LargeGap}.lean`
(V. Bui, H. R. Daneshpajouh, R. Karasev, *The mapping index through the lens of the cross-index*)
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
-/

-- Inequality (2.2): ind K ≤ sind K.
#check @TopComb.CrossIndexG.gIndex_le_sind

/--
info: 'TopComb.CrossIndexG.gIndex_le_sind' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.gIndex_le_sind

-- Free G-posets have free order complexes.
#check @TopComb.CrossIndexG.isFreeAction_realization_orderComplex

/--
info: 'TopComb.CrossIndexG.isFreeAction_realization_orderComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.isFreeAction_realization_orderComplex

-- Free complexes have free face posets.
#check @TopComb.CrossIndexG.eq_one_of_smul_face_eq

/--
info: 'TopComb.CrossIndexG.eq_one_of_smul_face_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.eq_one_of_smul_face_eq

-- sind ≤ n iff an equivariant simplicial map to E_n G.
#check @TopComb.CrossIndexG.sind_le_natCast_iff

/--
info: 'TopComb.CrossIndexG.sind_le_natCast_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.sind_le_natCast_iff

-- Monotonicity of sind.
#check @TopComb.CrossIndexG.sind_le_of_simplicialMap

/--
info: 'TopComb.CrossIndexG.sind_le_of_simplicialMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.sind_le_of_simplicialMap

-- Inequality (2.1): sind Δ P ≤ xind P.
#check @TopComb.CrossIndexG.sind_orderComplex_le_xind

/--
info: 'TopComb.CrossIndexG.sind_orderComplex_le_xind' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.sind_orderComplex_le_xind

-- Inequality (2.3): ind Δ P ≤ xind P.
#check @TopComb.CrossIndexG.gIndex_orderComplex_le_xind

/--
info: 'TopComb.CrossIndexG.gIndex_orderComplex_le_xind' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.gIndex_orderComplex_le_xind

-- Inequality (2.4): xind F(K) ≤ sind K.
#check @TopComb.CrossIndexG.xind_face_le_sind

/--
info: 'TopComb.CrossIndexG.xind_face_le_sind' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.xind_face_le_sind

-- ind K ≤ xind F(K).
#check @TopComb.CrossIndexG.gIndex_le_xind_face

/--
info: 'TopComb.CrossIndexG.gIndex_le_xind_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.gIndex_le_xind_face

-- Δ Q_n G ≅ E_n G.
#check @TopComb.CrossIndexG.Qn.orderComplexHomeomorph_smul

/--
info: 'TopComb.CrossIndexG.Qn.orderComplexHomeomorph_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.Qn.orderComplexHomeomorph_smul

-- ind Δ P ≤ 0 iff xind P ≤ 0.
#check @TopComb.CrossIndexG.gIndex_orderComplex_le_zero_iff

/--
info: 'TopComb.CrossIndexG.gIndex_orderComplex_le_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.gIndex_orderComplex_le_zero_iff

-- Proposition 2.4.
#check @TopComb.CrossIndexG.sind_orderComplex_le_iff_partition

/--
info: 'TopComb.CrossIndexG.sind_orderComplex_le_iff_partition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.sind_orderComplex_le_iff_partition

-- Proposition 2.4, equality form.
#check @TopComb.CrossIndexG.sind_orderComplex_eq_iff_partition

/--
info: 'TopComb.CrossIndexG.sind_orderComplex_eq_iff_partition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.sind_orderComplex_eq_iff_partition

-- Proposition 2.3: sind (K × G) = χ(K) - 1.
#check @TopComb.CrossIndexG.sind_graphTimes_eq

/--
info: 'TopComb.CrossIndexG.sind_graphTimes_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.sind_graphTimes_eq

-- Proposition 2.3: xind F(K × G) ≤ 1.
#check @TopComb.CrossIndexG.xind_face_graphTimes_le_one

/--
info: 'TopComb.CrossIndexG.xind_face_graphTimes_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.xind_face_graphTimes_le_one

-- Proposition 2.3: ind (K × G) ≤ 1.
#check @TopComb.CrossIndexG.gIndex_graphTimes_le_one

/--
info: 'TopComb.CrossIndexG.gIndex_graphTimes_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.gIndex_graphTimes_le_one

-- Proposition 2.3: unbounded gap sind K - xind F(K).
#check @TopComb.CrossIndexG.exists_sind_eq_xind_face_le_one

/--
info: 'TopComb.CrossIndexG.exists_sind_eq_xind_face_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.exists_sind_eq_xind_face_le_one

-- Δ(P * Q) ≅ Δ P * Δ Q.
#check @TopComb.CrossIndexG.orderComplexLexSumHomeomorph_smul

/--
info: 'TopComb.CrossIndexG.orderComplexLexSumHomeomorph_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.orderComplexLexSumHomeomorph_smul

-- Subadditivity of ind under joins of posets.
#check @TopComb.CrossIndexG.gIndex_orderComplex_lexSum_le

/--
info: 'TopComb.CrossIndexG.gIndex_orderComplex_lexSum_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.gIndex_orderComplex_lexSum_le

-- Connectivity of joins of posets.
#check @TopComb.CrossIndexG.isConnBelow_orderComplex_lexSum

/--
info: 'TopComb.CrossIndexG.isConnBelow_orderComplex_lexSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.isConnBelow_orderComplex_lexSum

-- Subadditivity of sind under joins of posets.
#check @TopComb.CrossIndexG.sind_orderComplex_lexSum_le

/--
info: 'TopComb.CrossIndexG.sind_orderComplex_lexSum_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.sind_orderComplex_lexSum_le

-- A G-map E_1 G → Δ P for connected Δ P.
#check @TopComb.CrossIndexG.nonempty_equivariantMap_E_one

/--
info: 'TopComb.CrossIndexG.nonempty_equivariantMap_E_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.nonempty_equivariantMap_E_one

-- xind F(Δ P_G) ≤ 1.
#check @TopComb.CrossIndexG.PG.xind_face_le_one

/--
info: 'TopComb.CrossIndexG.PG.xind_face_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.PG.xind_face_le_one

-- Lemma 3.5: ind Δ P_G = 1.
#check @TopComb.CrossIndexG.PG.gIndex_orderComplex_eq_one

/--
info: 'TopComb.CrossIndexG.PG.gIndex_orderComplex_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.PG.gIndex_orderComplex_eq_one

-- Δ P_G is connected.
#check @TopComb.CrossIndexG.PG.isConnBelow_one_orderComplex

/--
info: 'TopComb.CrossIndexG.PG.isConnBelow_one_orderComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.PG.isConnBelow_one_orderComplex

-- Proposition 3.8 (finite G, finite P).
#check @TopComb.CrossIndexG.xind_lexSum_Qn_eq_and_gIndex_eq

/--
info: 'TopComb.CrossIndexG.xind_lexSum_Qn_eq_and_gIndex_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.xind_lexSum_Qn_eq_and_gIndex_eq

-- Theorem 1.6 (finite G).
#check @TopComb.CrossIndexG.exists_xind_eq_gIndex_eq

/--
info: 'TopComb.CrossIndexG.exists_xind_eq_gIndex_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.exists_xind_eq_gIndex_eq

-- Remark 3.19: ind Δ P = 1 for the poset of Theorem 3.18.
#check @TopComb.CrossIndexG.UEx.gIndex_orderComplex_eq_one

/--
info: 'TopComb.CrossIndexG.UEx.gIndex_orderComplex_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.UEx.gIndex_orderComplex_eq_one

-- Remark 3.20: sind Δ P = 1 for the poset of Theorem 3.18.
#check @TopComb.CrossIndexG.UEx.sind_orderComplex_eq_one

/--
info: 'TopComb.CrossIndexG.UEx.sind_orderComplex_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.UEx.sind_orderComplex_eq_one

-- Remark 3.20: xind Q = 3n - 1, sind Δ Q ≤ 2n - 1.
#check @TopComb.CrossIndexG.exists_xind_eq_sind_le

/--
info: 'TopComb.CrossIndexG.exists_xind_eq_sind_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.exists_xind_eq_sind_le
