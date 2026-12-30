import TopComb.InitialScaffold.Minimal

/-! # Axiom audit for initial scaffolds of posets -/

#check TopComb.InitialScaffold.IsScaffold.isMin_source
/-- info: 'TopComb.InitialScaffold.IsScaffold.isMin_source' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InitialScaffold.IsScaffold.isMin_source

#check TopComb.InitialScaffold.exists_scaffold
/-- info: 'TopComb.InitialScaffold.exists_scaffold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InitialScaffold.exists_scaffold

#check TopComb.InitialScaffold.Subposet.initial_iff
/-- info: 'TopComb.InitialScaffold.Subposet.initial_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InitialScaffold.Subposet.initial_iff

#check TopComb.InitialScaffold.IsScaffold.initial
/-- info: 'TopComb.InitialScaffold.IsScaffold.initial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InitialScaffold.IsScaffold.initial

#check TopComb.InitialScaffold.mem_range_of_disconnected
/-- info: 'TopComb.InitialScaffold.mem_range_of_disconnected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InitialScaffold.mem_range_of_disconnected

#check TopComb.InitialScaffold.exists_arrow_from_component
/-- info: 'TopComb.InitialScaffold.exists_arrow_from_component' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InitialScaffold.exists_arrow_from_component

#check TopComb.InitialScaffold.IsScaffold.arrowLabel_injective
/-- info: 'TopComb.InitialScaffold.IsScaffold.arrowLabel_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InitialScaffold.IsScaffold.arrowLabel_injective

#check TopComb.InitialScaffold.IsScaffold.minimalInitial
/-- info: 'TopComb.InitialScaffold.IsScaffold.minimalInitial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InitialScaffold.IsScaffold.minimalInitial

#check TopComb.InitialScaffold.IsMinimalInitial.embedding_image
/-- info: 'TopComb.InitialScaffold.IsMinimalInitial.embedding_image' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InitialScaffold.IsMinimalInitial.embedding_image
