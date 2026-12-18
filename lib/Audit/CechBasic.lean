module

import TopComb.Cech.Basic

/-!
# Axiom audit for `G`-coverings and their nerves

`Cech/Basic.lean`: `G`-coverings, nerves, the subcomplexes `K(𝒰|A)` and `K̄(𝒰|A)`, refinement,
regular coverings and finitistic spaces (Bredon, *Introduction to Compact Transformation Groups*,
Section III.6). Every guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

open TopComb.Cech in
/-- The relative chain complex of a nerve pair is available with the vertex orders of `Vertex`. -/
example {G X : Type} [Group G] [MulAction G X] [TopologicalSpace X] (𝒰 : GCovering G X)
    (A : Set X) (R : Type) [Ring R] : CategoryTheory.CategoryStruct.id
      (TopComb.Smith.relChainComplex 𝒰.nerve (𝒰.nerveRel A) R) =
      CategoryTheory.CategoryStruct.id _ := rfl

#check @TopComb.Cech.GCovering.exists_mem

/--
info: 'TopComb.Cech.GCovering.exists_mem' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.exists_mem

#check @TopComb.Cech.GCovering.punit_smul_set

/--
info: 'TopComb.Cech.GCovering.punit_smul_set' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.punit_smul_set

#check @TopComb.Cech.GCovering.ofSets

/--
info: 'TopComb.Cech.GCovering.ofSets' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.ofSets

#check @TopComb.Cech.GCovering.ofSets_sets

/--
info: 'TopComb.Cech.GCovering.ofSets_sets' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.ofSets_sets

#check @TopComb.Cech.GCovering.Vertex.val_injective

/--
info: 'TopComb.Cech.GCovering.Vertex.val_injective' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.Vertex.val_injective

#check @TopComb.Cech.GCovering.Vertex.smul_val

/--
info: 'TopComb.Cech.GCovering.Vertex.smul_val' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.Vertex.smul_val

#check @TopComb.Cech.GCovering.Vertex.smul_eq_of_inter

/--
info: 'TopComb.Cech.GCovering.Vertex.smul_eq_of_inter' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.Vertex.smul_eq_of_inter

#check @TopComb.Cech.GCovering.nerve

/--
info: 'TopComb.Cech.GCovering.nerve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.nerve

#check @TopComb.Cech.GCovering.mem_nerve

/--
info: 'TopComb.Cech.GCovering.mem_nerve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_nerve

#check @TopComb.Cech.GCovering.smul_mem_iInter_map

/--
info: 'TopComb.Cech.GCovering.smul_mem_iInter_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.smul_mem_iInter_map

#check @TopComb.Cech.GCovering.conditionA'_nerve

/--
info: 'TopComb.Cech.GCovering.conditionA'_nerve' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.conditionA'_nerve

#check @TopComb.Cech.GCovering.nerveRel

/--
info: 'TopComb.Cech.GCovering.nerveRel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.nerveRel

#check @TopComb.Cech.GCovering.nerveFull

/--
info: 'TopComb.Cech.GCovering.nerveFull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.nerveFull

#check @TopComb.Cech.GCovering.mem_nerveRel

/--
info: 'TopComb.Cech.GCovering.mem_nerveRel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_nerveRel

#check @TopComb.Cech.GCovering.mem_nerveFull

/--
info: 'TopComb.Cech.GCovering.mem_nerveFull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_nerveFull

#check @TopComb.Cech.GCovering.nerveRel_le

/--
info: 'TopComb.Cech.GCovering.nerveRel_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.nerveRel_le

#check @TopComb.Cech.GCovering.nerveRel_le_nerveFull

/--
info: 'TopComb.Cech.GCovering.nerveRel_le_nerveFull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.nerveRel_le_nerveFull

#check @TopComb.Cech.GCovering.isInvariant_nerveRel

/--
info: 'TopComb.Cech.GCovering.isInvariant_nerveRel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.isInvariant_nerveRel

#check @TopComb.Cech.GCovering.isInvariant_nerveFull

/--
info: 'TopComb.Cech.GCovering.isInvariant_nerveFull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.isInvariant_nerveFull

#check @TopComb.Cech.GCovering.Refines

/--
info: 'TopComb.Cech.GCovering.Refines' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.Refines

#check @TopComb.Cech.GCovering.Refines.refl

/--
info: 'TopComb.Cech.GCovering.Refines.refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.Refines.refl

#check @TopComb.Cech.GCovering.Refines.trans

/--
info: 'TopComb.Cech.GCovering.Refines.trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.Refines.trans

#check @TopComb.Cech.GCovering.le_iff_refines

/--
info: 'TopComb.Cech.GCovering.le_iff_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.le_iff_refines

#check @TopComb.Cech.GCovering.IsRegular

/--
info: 'TopComb.Cech.GCovering.IsRegular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsRegular

#check @TopComb.Cech.GCovering.DimLE

/--
info: 'TopComb.Cech.GCovering.DimLE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.DimLE

#check @TopComb.Cech.Finitistic

/--
info: 'TopComb.Cech.Finitistic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Finitistic
