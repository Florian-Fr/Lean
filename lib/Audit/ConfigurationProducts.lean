module

import TopComb.ConfigurationProducts.Surjectivity

/-! # Audit of the structural map of the little cubes operad in mod-2 homology

The statements and the axioms of the theorems of `TopComb.ConfigurationProducts`.
-/

namespace TopComb.ConfigurationProducts

#check @SwapSquare.mk_eq_mk_iff
/--
info: 'TopComb.ConfigurationProducts.SwapSquare.mk_eq_mk_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SwapSquare.mk_eq_mk_iff

#check @swapSquareEquiv
/--
info: 'TopComb.ConfigurationProducts.swapSquareEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms swapSquareEquiv

#check @swapSquareEquiv_mk
/--
info: 'TopComb.ConfigurationProducts.swapSquareEquiv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms swapSquareEquiv_mk

#check @swapSquareEquiv_symm_mk
/--
info: 'TopComb.ConfigurationProducts.swapSquareEquiv_symm_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms swapSquareEquiv_symm_mk

#check @cubesProj_eq_iff
/--
info: 'TopComb.ConfigurationProducts.cubesProj_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cubesProj_eq_iff

#check @cubesProj_composePair_congr
/--
info: 'TopComb.ConfigurationProducts.cubesProj_composePair_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cubesProj_composePair_congr

#check @cubesProj_composePair_swap
/--
info: 'TopComb.ConfigurationProducts.cubesProj_composePair_swap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cubesProj_composePair_swap

#check @structureMap
/--
info: 'TopComb.ConfigurationProducts.structureMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms structureMap

#check @structureMap_mk
/--
info: 'TopComb.ConfigurationProducts.structureMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms structureMap_mk

#check @structureMap_mk_eq_comp
/--
info: 'TopComb.ConfigurationProducts.structureMap_mk_eq_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms structureMap_mk_eq_comp

#check @sphereCubes
/--
info: 'TopComb.ConfigurationProducts.sphereCubes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sphereCubes

#check @twoCubesEquivSphere_sphereCubes
/--
info: 'TopComb.ConfigurationProducts.twoCubesEquivSphere_sphereCubes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twoCubesEquivSphere_sphereCubes

#check @cubesSphereEquiv
/--
info: 'TopComb.ConfigurationProducts.cubesSphereEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cubesSphereEquiv

#check @unorderedCubesEquiv
/--
info: 'TopComb.ConfigurationProducts.unorderedCubesEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unorderedCubesEquiv

#check @unorderedCubesEquiv_proj
/--
info: 'TopComb.ConfigurationProducts.unorderedCubesEquiv_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unorderedCubesEquiv_proj

#check @cubeSquareEquiv
/--
info: 'TopComb.ConfigurationProducts.cubeSquareEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cubeSquareEquiv

#check @linePoint_injective
/--
info: 'TopComb.ConfigurationProducts.linePoint_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms linePoint_injective

#check @linePoint_ne
/--
info: 'TopComb.ConfigurationProducts.linePoint_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms linePoint_ne

#check @homotopic_doubleMap
/--
info: 'TopComb.ConfigurationProducts.homotopic_doubleMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms homotopic_doubleMap

#check @evaluation_comp_structureMap
/--
info: 'TopComb.ConfigurationProducts.evaluation_comp_structureMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms evaluation_comp_structureMap

#check @orbitSphereEpicycles_homotopic_structureMap
/--
info: 'TopComb.ConfigurationProducts.orbitSphereEpicycles_homotopic_structureMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms orbitSphereEpicycles_homotopic_structureMap

#check @pull_doubleMap_injective
/--
info: 'TopComb.ConfigurationProducts.pull_doubleMap_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pull_doubleMap_injective

#check @pull_structureMap_injective
/--
info: 'TopComb.ConfigurationProducts.pull_structureMap_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pull_structureMap_injective

#check @pushHomology_structureMap_surjective
/--
info: 'TopComb.ConfigurationProducts.pushHomology_structureMap_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pushHomology_structureMap_surjective

#check @pull_orbitSphereEpicycles_injective_of_structureMap
/--
info: 'TopComb.ConfigurationProducts.pull_orbitSphereEpicycles_injective_of_structureMap' depends on
axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pull_orbitSphereEpicycles_injective_of_structureMap

/-! The structural map `(C_2(2)/𝔖 × C_2(2)/𝔖) ×_{ℤ/2} C_2(2) → C_2(4)/𝔖` for squares is surjective
in mod-2 homology. -/

example (i : ℕ) : Function.Surjective (Height.pushHomology (structureMap (Fin 2) 1) i) :=
  pushHomology_structureMap_surjective le_rfl 1 i

end TopComb.ConfigurationProducts
