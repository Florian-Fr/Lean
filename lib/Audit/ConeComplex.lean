import TopComb.CW.ConeComplex

/-! # Axiom audit of the regular CW complexes of partitions into cones

Prints the main results of `CW/ConeCell.lean` and `CW/ConeComplex.lean` (closed cells of cones are
balls; the regular CW complex of a partition into cones, the model of Proposition 3.7 of
arXiv:1509.02959) and checks that each depends on no axioms beyond `propext`, `Classical.choice`
and `Quot.sound`. Run with `lake env lean -DwarningAsError=true Audit/ConeComplex.lean`. -/

-- The chart maps the closed cube onto the closed cell (CW/ConeCell.lean).
#check @TopComb.CW.ConeCell.Chart.image_closedBall

/--
info: 'TopComb.CW.ConeCell.Chart.image_closedBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.ConeCell.Chart.image_closedBall

-- The chart maps the open cube onto the open cell (CW/ConeCell.lean).
#check @TopComb.CW.ConeCell.Chart.image_ball

/--
info: 'TopComb.CW.ConeCell.Chart.image_ball' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.ConeCell.Chart.image_ball

-- The explicit inverse of the chart (CW/ConeCell.lean).
#check @TopComb.CW.ConeCell.Chart.chartInv_chart

/--
info: 'TopComb.CW.ConeCell.Chart.chartInv_chart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.ConeCell.Chart.chartInv_chart

-- The chart is onto the closed cell (CW/ConeCell.lean).
#check @TopComb.CW.ConeCell.Chart.chart_chartInv

/--
info: 'TopComb.CW.ConeCell.Chart.chart_chartInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.ConeCell.Chart.chart_chartInv

-- The closed cell is the closure of the open cell (CW/ConeCell.lean).
#check @TopComb.CW.ConeCell.Chart.closure_cone_inter

/--
info: 'TopComb.CW.ConeCell.Chart.closure_cone_inter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.ConeCell.Chart.closure_cone_inter

-- Charts of relatively open polyhedral cones (CW/ConeCell.lean).
#check @TopComb.CW.ConeCell.exists_chart

/--
info: 'TopComb.CW.ConeCell.exists_chart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.ConeCell.exists_chart

-- A cone in the closure of another has smaller dimension (CW/ConeCell.lean).
#check @TopComb.CW.ConeCell.finrank_span_lt

/--
info: 'TopComb.CW.ConeCell.finrank_span_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.ConeCell.finrank_span_lt

-- The CW complex of a partition into cones (CW/ConeComplex.lean).
#check @TopComb.CW.ConeComplex.cw

/--
info: 'TopComb.CW.ConeComplex.cw' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.ConeComplex.cw

-- It is finite (CW/ConeComplex.lean).
#check @TopComb.CW.ConeComplex.finite

/--
info: 'TopComb.CW.ConeComplex.finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.ConeComplex.finite

-- Its open cells are the sets c ∩ T (CW/ConeComplex.lean).
#check @TopComb.CW.ConeComplex.val_image_openCell

/--
info: 'TopComb.CW.ConeComplex.val_image_openCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.ConeComplex.val_image_openCell

-- Its closed cells are their closures (CW/ConeComplex.lean).
#check @TopComb.CW.ConeComplex.val_image_closedCell

/--
info: 'TopComb.CW.ConeComplex.val_image_closedCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.ConeComplex.val_image_closedCell

-- It is regular (CW/ConeComplex.lean).
#check @TopComb.CW.ConeComplex.isEmbedding_characteristic

/--
info: 'TopComb.CW.ConeComplex.isEmbedding_characteristic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.ConeComplex.isEmbedding_characteristic

-- The open cells are exactly the sets c ∩ T, c ≠ {0} (CW/ConeComplex.lean).
#check @TopComb.CW.ConeComplex.openCells_eq

/--
info: 'TopComb.CW.ConeComplex.openCells_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.ConeComplex.openCells_eq
