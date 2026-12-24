module

import CombinatorialAlgebraicTopology.Chapter15.Section1Diagrams
import CombinatorialAlgebraicTopology.Chapter15.Section2HomotopyColimits
import CombinatorialAlgebraicTopology.Chapter15.Section3HomotopyLemma

/-! Diagrams over trisps, homotopy colimits and the homotopy lemma, Sections 15.1 to 15.3. -/

#check CombinatorialAlgebraicTopology.definition_15_1
/--
info: 'CombinatorialAlgebraicTopology.definition_15_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_15_1

#check CombinatorialAlgebraicTopology.definition_15_1_exists
/--
info: 'CombinatorialAlgebraicTopology.definition_15_1_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_15_1_exists

#check CombinatorialAlgebraicTopology.definition_15_1_simplices
/--
info: 'CombinatorialAlgebraicTopology.definition_15_1_simplices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_15_1_simplices

#check CombinatorialAlgebraicTopology.definition_15_1_functor
/--
info: 'CombinatorialAlgebraicTopology.definition_15_1_functor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_15_1_functor

#check CombinatorialAlgebraicTopology.definition_15_3
/--
info: 'CombinatorialAlgebraicTopology.definition_15_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_15_3

#check CombinatorialAlgebraicTopology.definition_15_3_desc
/--
info: 'CombinatorialAlgebraicTopology.definition_15_3_desc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_15_3_desc

#check CombinatorialAlgebraicTopology.example_15_2_1
/--
info: 'CombinatorialAlgebraicTopology.example_15_2_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_15_2_1

#check CombinatorialAlgebraicTopology.example_15_2_2
/--
info: 'CombinatorialAlgebraicTopology.example_15_2_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_15_2_2

#check CombinatorialAlgebraicTopology.example_15_2_3
/--
info: 'CombinatorialAlgebraicTopology.example_15_2_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_15_2_3

#check CombinatorialAlgebraicTopology.example_15_2_4
/--
info: 'CombinatorialAlgebraicTopology.example_15_2_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_15_2_4

#check CombinatorialAlgebraicTopology.example_15_2_1_colimit
/--
info: 'CombinatorialAlgebraicTopology.example_15_2_1_colimit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_15_2_1_colimit

#check CombinatorialAlgebraicTopology.example_15_2_2_colimit
/--
info: 'CombinatorialAlgebraicTopology.example_15_2_2_colimit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_15_2_2_colimit

#check CombinatorialAlgebraicTopology.example_15_2_3_colimit
/--
info: 'CombinatorialAlgebraicTopology.example_15_2_3_colimit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_15_2_3_colimit

#check CombinatorialAlgebraicTopology.example_15_2_4_colimit
/--
info: 'CombinatorialAlgebraicTopology.example_15_2_4_colimit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_15_2_4_colimit

#check CombinatorialAlgebraicTopology.definition_15_4
/--
info: 'CombinatorialAlgebraicTopology.definition_15_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_15_4

#check CombinatorialAlgebraicTopology.definition_15_4_category
/--
info: 'CombinatorialAlgebraicTopology.definition_15_4_category' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_15_4_category

#check CombinatorialAlgebraicTopology.definition_15_4_poset
/--
info: 'CombinatorialAlgebraicTopology.definition_15_4_poset' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_15_4_poset

#check CombinatorialAlgebraicTopology.definition_15_5
/--
info: 'CombinatorialAlgebraicTopology.definition_15_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_15_5

#check CombinatorialAlgebraicTopology.definition_15_5_faces
/--
info: 'CombinatorialAlgebraicTopology.definition_15_5_faces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_15_5_faces

#check CombinatorialAlgebraicTopology.definition_15_5_category
/--
info: 'CombinatorialAlgebraicTopology.definition_15_5_category' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_15_5_category

#check CombinatorialAlgebraicTopology.definition_15_5_poset
/--
info: 'CombinatorialAlgebraicTopology.definition_15_5_poset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_15_5_poset

#check CombinatorialAlgebraicTopology.definition_15_6
/--
info: 'CombinatorialAlgebraicTopology.definition_15_6' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_15_6

#check CombinatorialAlgebraicTopology.definition_15_6_functor
/--
info: 'CombinatorialAlgebraicTopology.definition_15_6_functor' depends on axioms: [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_15_6_functor

#check CombinatorialAlgebraicTopology.definition_15_6_covers
/--
info: 'CombinatorialAlgebraicTopology.definition_15_6_covers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_15_6_covers

#check CombinatorialAlgebraicTopology.definition_15_6_nerve
/--
info: 'CombinatorialAlgebraicTopology.definition_15_6_nerve' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_15_6_nerve

#check CombinatorialAlgebraicTopology.definition_15_3_functor
/--
info: 'CombinatorialAlgebraicTopology.definition_15_3_functor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_15_3_functor

#check CombinatorialAlgebraicTopology.example_15_7
/--
info: 'CombinatorialAlgebraicTopology.example_15_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_15_7

#check CombinatorialAlgebraicTopology.FigureOb
/--
info: 'CombinatorialAlgebraicTopology.FigureOb' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.FigureOb

#check CombinatorialAlgebraicTopology.FigureHom
/--
info: 'CombinatorialAlgebraicTopology.FigureHom' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.FigureHom

#check CombinatorialAlgebraicTopology.figurePicture
/--
info: 'CombinatorialAlgebraicTopology.figurePicture' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.figurePicture

#check CombinatorialAlgebraicTopology.figureTriangleObj
/--
info: 'CombinatorialAlgebraicTopology.figureTriangleObj' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.figureTriangleObj

#check CombinatorialAlgebraicTopology.figureTriangle
/--
info: 'CombinatorialAlgebraicTopology.figureTriangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.figureTriangle

#check CombinatorialAlgebraicTopology.figure_15_2
/--
info: 'CombinatorialAlgebraicTopology.figure_15_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.figure_15_2

#check CombinatorialAlgebraicTopology.definition_15_8
/--
info: 'CombinatorialAlgebraicTopology.definition_15_8' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_15_8

#check CombinatorialAlgebraicTopology.definition_15_8_face
/--
info: 'CombinatorialAlgebraicTopology.definition_15_8_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_15_8_face

#check CombinatorialAlgebraicTopology.definition_15_8_face_zero
/--
info: 'CombinatorialAlgebraicTopology.definition_15_8_face_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_15_8_face_zero

#check CombinatorialAlgebraicTopology.definition_15_8_desc
/--
info: 'CombinatorialAlgebraicTopology.definition_15_8_desc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_15_8_desc

#check CombinatorialAlgebraicTopology.definition_15_10
/--
info: 'CombinatorialAlgebraicTopology.definition_15_10' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_15_10

#check CombinatorialAlgebraicTopology.display_15_1
/--
info: 'CombinatorialAlgebraicTopology.display_15_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.display_15_1

#check CombinatorialAlgebraicTopology.definition_15_10_category
/--
info: 'CombinatorialAlgebraicTopology.definition_15_10_category' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_15_10_category

#check CombinatorialAlgebraicTopology.definition_15_10_hocolim
/--
info: 'CombinatorialAlgebraicTopology.definition_15_10_hocolim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_15_10_hocolim

#check CombinatorialAlgebraicTopology.definition_15_10_baseProjection
/--
info: 'CombinatorialAlgebraicTopology.definition_15_10_baseProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_15_10_baseProjection

#check CombinatorialAlgebraicTopology.definition_15_10_fiberProjection
/--
info: 'CombinatorialAlgebraicTopology.definition_15_10_fiberProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.definition_15_10_fiberProjection

#check CombinatorialAlgebraicTopology.example_15_9_0
/--
info: 'CombinatorialAlgebraicTopology.example_15_9_0' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_15_9_0

#check CombinatorialAlgebraicTopology.example_15_11_0
/--
info: 'CombinatorialAlgebraicTopology.example_15_11_0' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_15_11_0

#check CombinatorialAlgebraicTopology.example_15_9_1
/--
info: 'CombinatorialAlgebraicTopology.example_15_9_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_15_9_1

#check CombinatorialAlgebraicTopology.example_15_11_1
/--
info: 'CombinatorialAlgebraicTopology.example_15_11_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_15_11_1

#check CombinatorialAlgebraicTopology.example_15_9_2
/--
info: 'CombinatorialAlgebraicTopology.example_15_9_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_15_9_2

#check CombinatorialAlgebraicTopology.example_15_11_2
/--
info: 'CombinatorialAlgebraicTopology.example_15_11_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_15_11_2

#check CombinatorialAlgebraicTopology.example_15_9_3
/--
info: 'CombinatorialAlgebraicTopology.example_15_9_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_15_9_3

#check CombinatorialAlgebraicTopology.example_15_11_span
/--
info: 'CombinatorialAlgebraicTopology.example_15_11_span' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_15_11_span

#check CombinatorialAlgebraicTopology.example_15_11_3
/--
info: 'CombinatorialAlgebraicTopology.example_15_11_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_15_11_3

#check CombinatorialAlgebraicTopology.example_15_9_4
/--
info: 'CombinatorialAlgebraicTopology.example_15_9_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_15_9_4

#check CombinatorialAlgebraicTopology.example_15_11_4
/--
info: 'CombinatorialAlgebraicTopology.example_15_11_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_15_11_4

#check CombinatorialAlgebraicTopology.example_15_9_5
/--
info: 'CombinatorialAlgebraicTopology.example_15_9_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_15_9_5

#check CombinatorialAlgebraicTopology.example_15_11_5
/--
info: 'CombinatorialAlgebraicTopology.example_15_11_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_15_11_5

#check CombinatorialAlgebraicTopology.example_15_9_6_universal
/--
info: 'CombinatorialAlgebraicTopology.example_15_9_6_universal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_15_9_6_universal

#check CombinatorialAlgebraicTopology.example_15_9_6
/--
info: 'CombinatorialAlgebraicTopology.example_15_9_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_15_9_6

#check CombinatorialAlgebraicTopology.example_15_9_6_bijective
/--
info: 'CombinatorialAlgebraicTopology.example_15_9_6_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_15_9_6_bijective

#check CombinatorialAlgebraicTopology.example_15_9_6_point
/--
info: 'CombinatorialAlgebraicTopology.example_15_9_6_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_15_9_6_point

#check CombinatorialAlgebraicTopology.example_15_11_6
/--
info: 'CombinatorialAlgebraicTopology.example_15_11_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.example_15_11_6

#check CombinatorialAlgebraicTopology.theorem_15_12
/--
info: 'CombinatorialAlgebraicTopology.theorem_15_12' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.theorem_15_12

#check CombinatorialAlgebraicTopology.remark_15_13
/--
info: 'CombinatorialAlgebraicTopology.remark_15_13' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CombinatorialAlgebraicTopology.remark_15_13
