module

import DifferentialGeometry.Topology.Cobordism.HCobordism
import DifferentialGeometry.Topology.HighDimensional.PoincareHighDim
import TauCeti.Topology.PathComponent

/-! # Axiom audit of the library: the vendored h-cobordism theorem

Prints the statements vendored from qinz1yang/differential-geometry @ 260d78bd and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`): the smooth h-cobordism theorem for strips, in two forms, and the statements on Morse
functions from which a product structure of the strip is obtained. The theorem and the topological
Poincaré theorem are imported together.
Run with `lake env lean -DwarningAsError=true Audit/HCobordismVendor.lean`. -/

#check DifferentialGeometry.Topology.hcobordism_strip
/-- info: 'DifferentialGeometry.Topology.hcobordism_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DifferentialGeometry.Topology.hcobordism_strip

#check DifferentialGeometry.Topology.hcobordism_strip_of_homotopyEquivInclusion
/-- info: 'DifferentialGeometry.Topology.hcobordism_strip_of_homotopyEquivInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DifferentialGeometry.Topology.hcobordism_strip_of_homotopyEquivInclusion

#check DifferentialGeometry.Topology.exists_morseStrip_proof
/-- info: 'DifferentialGeometry.Topology.exists_morseStrip_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DifferentialGeometry.Topology.exists_morseStrip_proof

#check DifferentialGeometry.Topology.exists_selfIndexing
/-- info: 'DifferentialGeometry.Topology.exists_selfIndexing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DifferentialGeometry.Topology.exists_selfIndexing

#check DifferentialGeometry.Topology.exists_no_extremal_index
/-- info: 'DifferentialGeometry.Topology.exists_no_extremal_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DifferentialGeometry.Topology.exists_no_extremal_index

#check DifferentialGeometry.Topology.exists_index_in_middle
/-- info: 'DifferentialGeometry.Topology.exists_index_in_middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DifferentialGeometry.Topology.exists_index_in_middle

#check DifferentialGeometry.Topology.middle_target
/-- info: 'DifferentialGeometry.Topology.middle_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DifferentialGeometry.Topology.middle_target

#check DifferentialGeometry.Topology.Morse.no_critical_value_transport
/-- info: 'DifferentialGeometry.Topology.Morse.no_critical_value_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DifferentialGeometry.Topology.Morse.no_critical_value_transport
