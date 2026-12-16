import TopComb.CellAction.GIndex

/-! # Axiom audit of free cell `G`-complexes

Prints the main results of `CellAction/` (the cell-complex clauses of Proposition 5.3.2(v), Lemma
6.2.2, Proposition 6.2.4(ii), (v) and Theorems 6.2.5, 6.2.6 of J. Matoušek, *Using the Borsuk–Ulam
Theorem*) and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. Run with `lake env lean -DwarningAsError=true Audit/CellAction.lean`. -/

-- Open cells are permuted by cellular homeomorphisms (CellAction/PermuteCells.lean).
#check @TopComb.CellAction.exists_smul_openCell_eq

/--
info: 'TopComb.CellAction.exists_smul_openCell_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellAction.exists_smul_openCell_eq

-- A free action of a finite group fixes no open cell (CellAction/CellStabilizer.lean).
#check @TopComb.CellAction.eq_one_of_smul_openCell_eq

/--
info: 'TopComb.CellAction.eq_one_of_smul_openCell_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellAction.eq_one_of_smul_openCell_eq

-- Equivariant maps from complexes with free cell orbits (CellAction/EquivariantExtension.lean).
#check @TopComb.CellAction.nonempty_equivariantMap_of_extend

/--
info: 'TopComb.CellAction.nonempty_equivariantMap_of_extend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellAction.nonempty_equivariantMap_of_extend

-- The same into (n - 1)-connected spaces (CellAction/EquivariantExtension.lean).
#check @TopComb.CellAction.nonempty_equivariantMap_of_isConnBelow

/--
info: 'TopComb.CellAction.nonempty_equivariantMap_of_isConnBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellAction.nonempty_equivariantMap_of_isConnBelow

-- Lemma 6.2.2 for free cell G-complexes (CellAction/GIndex.lean).
#check @TopComb.CellAction.nonempty_equivariantMap_of_cellular

/--
info: 'TopComb.CellAction.nonempty_equivariantMap_of_cellular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellAction.nonempty_equivariantMap_of_cellular

-- Proposition 6.2.4(v) for free cell G-complexes (CellAction/GIndex.lean).
#check @TopComb.CellAction.gIndex_le_of_cellular

/--
info: 'TopComb.CellAction.gIndex_le_of_cellular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellAction.gIndex_le_of_cellular

-- Theorem 6.2.6, Dold's theorem, for free cell G-complexes (CellAction/GIndex.lean).
#check @TopComb.CellAction.isEmpty_equivariantMap_of_cellular

/--
info: 'TopComb.CellAction.isEmpty_equivariantMap_of_cellular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellAction.isEmpty_equivariantMap_of_cellular

-- Proposition 6.2.4(ii) for cell E_n G spaces (CellAction/GIndex.lean).
#check @TopComb.CellAction.IsCellEnG.gIndex_eq

/--
info: 'TopComb.CellAction.IsCellEnG.gIndex_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellAction.IsCellEnG.gIndex_eq

-- Lemma 6.2.2, second sentence, for cell E_n G spaces (CellAction/GIndex.lean).
#check @TopComb.CellAction.IsCellEnG.nonempty_equivariantMap

/--
info: 'TopComb.CellAction.IsCellEnG.nonempty_equivariantMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellAction.IsCellEnG.nonempty_equivariantMap

-- Theorem 6.2.5 for cell E_n G spaces as the target (CellAction/GIndex.lean).
#check @TopComb.CellAction.IsCellEnG.isEmpty_equivariantMap_of_isConnBelow

/--
info: 'TopComb.CellAction.IsCellEnG.isEmpty_equivariantMap_of_isConnBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellAction.IsCellEnG.isEmpty_equivariantMap_of_isConnBelow

-- Proposition 5.3.2(v) for free cell Z2-complexes (CellAction/GIndex.lean).
#check @TopComb.CellAction.ind_le_of_cellular

/--
info: 'TopComb.CellAction.ind_le_of_cellular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellAction.ind_le_of_cellular

-- A cellular translation carries an open cell into an open cell (CellAction/PermuteCells.lean).
#check @TopComb.CellAction.exists_smul_openCell_subset

/--
info: 'TopComb.CellAction.exists_smul_openCell_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellAction.exists_smul_openCell_subset

-- Extension over the cube into an (n - 1)-connected space (CellAction/EquivariantExtension.lean).
#check @TopComb.CellAction.exists_extension_of_isConnBelow

/--
info: 'TopComb.CellAction.exists_extension_of_isConnBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellAction.exists_extension_of_isConnBelow

-- The inductive step over the skeleta (CellAction/EquivariantExtension.lean).
#check @TopComb.CellAction.EqStage.exists_succ

/--
info: 'TopComb.CellAction.EqStage.exists_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellAction.EqStage.exists_succ

-- The sphere S^n is (n - 1)-connected (CellAction/GIndex.lean).
#check @TopComb.Examples.isConnBelow_sphere

/--
info: 'TopComb.Examples.isConnBelow_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Examples.isConnBelow_sphere
