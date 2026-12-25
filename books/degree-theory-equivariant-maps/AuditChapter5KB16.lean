import KushkuleyBalanov.Chapter5.CompactGenus
import KushkuleyBalanov.Chapter5.IrreducibleRepresentations
import KushkuleyBalanov.Chapter5.FixedSetDimensions

/-! Theorem 5.2 with a compact subset, Example 5.5 and Remark 5.11: each `#print axioms` is guarded.
-/

#check @KushkuleyBalanov.theorem_5_2_compact
/-- info: 'KushkuleyBalanov.theorem_5_2_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.theorem_5_2_compact

#check @KushkuleyBalanov.exists_isIrreducible_subrepresentation
/-- info: 'KushkuleyBalanov.exists_isIrreducible_subrepresentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.exists_isIrreducible_subrepresentation

#check @KushkuleyBalanov.example_5_5_irreducible
/-- info: 'KushkuleyBalanov.example_5_5_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.example_5_5_irreducible

#check @KushkuleyBalanov.coveringDim_fixed_map_subtype
/-- info: 'KushkuleyBalanov.coveringDim_fixed_map_subtype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.coveringDim_fixed_map_subtype

#check @KushkuleyBalanov.remark_5_11
/-- info: 'KushkuleyBalanov.remark_5_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.remark_5_11
