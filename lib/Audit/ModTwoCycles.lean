module

import TopComb.Simplicial.ChainMapModTwo
import TopComb.Simplicial.SphereCyclesModTwo
import TopComb.Simplicial.BallCyclesModTwo
import TopComb.Simplicial.HemisphereTriangulation
import TopComb.Simplicial.DegreeModTwo
/-! # Axiom audit of the library: mod-2 cycles of triangulated spheres and balls, and the mod-2
degree of simplicial maps

Prints the main results of five modules of `TopComb/Simplicial/`: `ChainMapModTwo.lean` (the chain
map `f#` of a vertex map with coefficients `ℤ/2`, which commutes with the boundary),
`SphereCyclesModTwo.lean` (the top simplices of a finite triangulation of `Sᵈ`, `d ≥ 1`, form a
mod-2 cycle, the only nonzero top cycle), `BallCyclesModTwo.lean` (the boundary of the top chain of
a triangulated ball is the top chain of its boundary sphere), `HemisphereTriangulation.lean` and
`DegreeModTwo.lean` (Proposition 2.4.1 of J. Matoušek, *Using the Borsuk–Ulam Theorem*), and checks
that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/ModTwoCycles.lean`. The file imports only the modules
of the results it checks, not the root `TopComb`. -/

#check @TopComb.SetChain.bdFace_zmodTwo
/-- info: 'TopComb.SetChain.bdFace_zmodTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.bdFace_zmodTwo

#check @TopComb.SetChain.bd_pushTwo
/-- info: 'TopComb.SetChain.bd_pushTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.bd_pushTwo

#check @TopComb.SetChain.pushTwo_comp
/-- info: 'TopComb.SetChain.pushTwo_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.pushTwo_comp

#check @TopComb.SetChain.pushTwo_congr
/-- info: 'TopComb.SetChain.pushTwo_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.pushTwo_congr

#check @TopComb.SetChain.pushTwo_apply
/-- info: 'TopComb.SetChain.pushTwo_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.pushTwo_apply

#check @TopComb.SphereCycles.isZero_eraseFace
/-- info: 'TopComb.SphereCycles.isZero_eraseFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCycles.isZero_eraseFace

#check @TopComb.SphereCycles.retract_incl
/-- info: 'TopComb.SphereCycles.retract_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCycles.retract_incl

#check @TopComb.SphereCycles.not_isZero
/-- info: 'TopComb.SphereCycles.not_isZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCycles.not_isZero

#check @TopComb.SphereCycles.eq_zero_of_apply_eq_zero
/-- info: 'TopComb.SphereCycles.eq_zero_of_apply_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCycles.eq_zero_of_apply_eq_zero

#check @TopComb.SphereCycles.bd_topChain
/-- info: 'TopComb.SphereCycles.bd_topChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCycles.bd_topChain

#check @TopComb.SphereCycles.eq_zero_or_eq_topChain
/-- info: 'TopComb.SphereCycles.eq_zero_or_eq_topChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCycles.eq_zero_or_eq_topChain

#check @TopComb.SphereCycles.bd_faceChain
/-- info: 'TopComb.SphereCycles.bd_faceChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCycles.bd_faceChain

#check @TopComb.SphereCycles.eq_zero_or_eq_faceChain
/-- info: 'TopComb.SphereCycles.eq_zero_or_eq_faceChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereCycles.eq_zero_or_eq_faceChain

#check @TopComb.BallCycles.coneMap_injective
/-- info: 'TopComb.BallCycles.coneMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BallCycles.coneMap_injective

#check @TopComb.BallCycles.coneMap_surjective
/-- info: 'TopComb.BallCycles.coneMap_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BallCycles.coneMap_surjective

#check @TopComb.BallCycles.coneHomeomorph
/-- info: 'TopComb.BallCycles.coneHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BallCycles.coneHomeomorph

#check @TopComb.BallCycles.bd_faceChain_ball
/-- info: 'TopComb.BallCycles.bd_faceChain_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BallCycles.bd_faceChain_ball

#check @TopComb.HemisphereTriangulation.bd_faceChain_P_N
/-- info: 'TopComb.HemisphereTriangulation.bd_faceChain_P_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HemisphereTriangulation.bd_faceChain_P_N

#check @TopComb.HemisphereTriangulation.card_le_of_mem_P_of_mem_N
/-- info: 'TopComb.HemisphereTriangulation.card_le_of_mem_P_of_mem_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HemisphereTriangulation.card_le_of_mem_P_of_mem_N

#check @TopComb.HemisphereTriangulation.faceChain_boundary
/-- info: 'TopComb.HemisphereTriangulation.faceChain_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HemisphereTriangulation.faceChain_boundary

#check @TopComb.HemisphereTriangulation.exists_P_zero
/-- info: 'TopComb.HemisphereTriangulation.exists_P_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HemisphereTriangulation.exists_P_zero

#check @TopComb.HemisphereTriangulation.pushTwo_faceChain
/-- info: 'TopComb.HemisphereTriangulation.pushTwo_faceChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HemisphereTriangulation.pushTwo_faceChain

#check @TopComb.DegreeModTwo.false_of_chains
/-- info: 'TopComb.DegreeModTwo.false_of_chains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreeModTwo.false_of_chains

#check @TopComb.DegreeModTwo.pushTwo_eq_zero_or
/-- info: 'TopComb.DegreeModTwo.pushTwo_eq_zero_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreeModTwo.pushTwo_eq_zero_or

#check @TopComb.DegreeModTwo.pushTwo_eq_zero
/-- info: 'TopComb.DegreeModTwo.pushTwo_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreeModTwo.pushTwo_eq_zero

#check @TopComb.DegreeModTwo.pushTwo_eq_topChain
/-- info: 'TopComb.DegreeModTwo.pushTwo_eq_topChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreeModTwo.pushTwo_eq_topChain

#check @TopComb.DegreeModTwo.even_or_odd
/-- info: 'TopComb.DegreeModTwo.even_or_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreeModTwo.even_or_odd

#check @TopComb.DegreeModTwo.even_of_extends
/-- info: 'TopComb.DegreeModTwo.even_of_extends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreeModTwo.even_of_extends

#check @TopComb.DegreeModTwo.odd_of_antipodal
/-- info: 'TopComb.DegreeModTwo.odd_of_antipodal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreeModTwo.odd_of_antipodal

#check @TopComb.SetChain.pushTwo_eq_chainMap
/-- info: 'TopComb.SetChain.pushTwo_eq_chainMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.pushTwo_eq_chainMap

#check @TopComb.HemisphereTriangulation.bd_faceChain_hemi
/-- info: 'TopComb.HemisphereTriangulation.bd_faceChain_hemi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HemisphereTriangulation.bd_faceChain_hemi

#check @TopComb.SphereTriangulation.toCSTriangulation
/-- info: 'TopComb.SphereTriangulation.toCSTriangulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTriangulation.toCSTriangulation

#check @TopComb.SphereTriangulation.ofCSTriangulation
/-- info: 'TopComb.SphereTriangulation.ofCSTriangulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereTriangulation.ofCSTriangulation
