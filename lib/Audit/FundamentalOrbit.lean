module

import TopComb.TransformationGroups.FundamentalOrbitSequence
import TopComb.TransformationGroups.FundamentalOrbitUnderlying

/-! Equivariant fundamental categories, automorphism sequences, Borel spaces and universal covers. -/

#check @TopComb.FundamentalOrbit
/--
info: 'TopComb.FundamentalOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit

#check @TopComb.FundamentalOrbit.mkHom
/--
info: 'TopComb.FundamentalOrbit.mkHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.mkHom

#check @TopComb.FundamentalOrbit.data
/--
info: 'TopComb.FundamentalOrbit.data' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.data

#check @TopComb.FundamentalOrbit.mkHom_comp
/--
info: 'TopComb.FundamentalOrbit.mkHom_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.mkHom_comp

#check @TopComb.FundamentalOrbit.toDiscrete
/--
info: 'TopComb.FundamentalOrbit.toDiscrete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.toDiscrete

#check @TopComb.FundamentalOrbit.toDiscrete_map_eq
/--
info: 'TopComb.FundamentalOrbit.toDiscrete_map_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.toDiscrete_map_eq

#check @TopComb.FundamentalOrbit.toOrbit
/--
info: 'TopComb.FundamentalOrbit.toOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.toOrbit

#check @TopComb.FundamentalOrbit.overId
/--
info: 'TopComb.FundamentalOrbit.overId' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.overId

#check @TopComb.FundamentalOrbit.overId_mul
/--
info: 'TopComb.FundamentalOrbit.overId_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.overId_mul

#check @TopComb.FundamentalOrbit.overId_injective
/--
info: 'TopComb.FundamentalOrbit.overId_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.overId_injective

#check @TopComb.FundamentalOrbit.overId_range
/--
info: 'TopComb.FundamentalOrbit.overId_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.overId_range

#check @TopComb.FundamentalOrbit.isIso_of_inverse
/--
info: 'TopComb.FundamentalOrbit.isIso_of_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.isIso_of_inverse

#check @TopComb.FundamentalOrbit.isIso_iff
/--
info: 'TopComb.FundamentalOrbit.isIso_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.isIso_iff

#check @TopComb.FundamentalOrbit.ofGroupoid
/--
info: 'TopComb.FundamentalOrbit.ofGroupoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.ofGroupoid

#check @TopComb.FundamentalOrbit.ofGroupoid_range
/--
info: 'TopComb.FundamentalOrbit.ofGroupoid_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.ofGroupoid_range

#check @TopComb.FundamentalOrbit.homotopic_iff_joined
/--
info: 'TopComb.FundamentalOrbit.homotopic_iff_joined' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.homotopic_iff_joined

#check @TopComb.FundamentalOrbit.component
/--
info: 'TopComb.FundamentalOrbit.component' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.component

#check @TopComb.FundamentalOrbit.component_condition
/--
info: 'TopComb.FundamentalOrbit.component_condition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.component_condition

#check @TopComb.FundamentalOrbit.toComponent
/--
info: 'TopComb.FundamentalOrbit.toComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.toComponent

#check @TopComb.FundamentalOrbit.component_surjective
/--
info: 'TopComb.FundamentalOrbit.component_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.component_surjective

#check @TopComb.FundamentalOrbit.isIso_iff_component
/--
info: 'TopComb.FundamentalOrbit.isIso_iff_component' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.isIso_iff_component

#check @TopComb.OrbitLoops.vertex
/--
info: 'TopComb.OrbitLoops.vertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.vertex

#check @TopComb.OrbitLoops.contractible
/--
info: 'TopComb.OrbitLoops.contractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.contractible

#check @TopComb.OrbitLoops.joinPath
/--
info: 'TopComb.OrbitLoops.joinPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.joinPath

#check @TopComb.OrbitLoops.Borel
/--
info: 'TopComb.OrbitLoops.Borel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.Borel

#check @TopComb.OrbitLoops.basepoint
/--
info: 'TopComb.OrbitLoops.basepoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.basepoint

#check @TopComb.OrbitLoops.pair
/--
info: 'TopComb.OrbitLoops.pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.pair

#check @TopComb.OrbitLoops.close
/--
info: 'TopComb.OrbitLoops.close' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.close

#check @TopComb.OrbitLoops.pair_proj
/--
info: 'TopComb.OrbitLoops.pair_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.pair_proj

#check @TopComb.OrbitLoops.close_surjective
/--
info: 'TopComb.OrbitLoops.close_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.close_surjective

#check @TopComb.OrbitLoops.descend_append
/--
info: 'TopComb.OrbitLoops.descend_append' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.descend_append

#check @TopComb.OrbitLoops.close_eq
/--
info: 'TopComb.OrbitLoops.close_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.close_eq

#check @TopComb.OrbitLoops.translate
/--
info: 'TopComb.OrbitLoops.translate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.translate

#check @TopComb.OrbitLoops.descend_mul
/--
info: 'TopComb.OrbitLoops.descend_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.descend_mul

#check @TopComb.OrbitLoops.close_mul
/--
info: 'TopComb.OrbitLoops.close_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.close_mul

#check @TopComb.FundamentalOrbit.W
/--
info: 'TopComb.FundamentalOrbit.W' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.W

#check @TopComb.FundamentalOrbit.spaceAction
/--
info: 'TopComb.FundamentalOrbit.spaceAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.spaceAction

#check @TopComb.FundamentalOrbit.continuous_spaceAction
/--
info: 'TopComb.FundamentalOrbit.continuous_spaceAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.continuous_spaceAction

#check @TopComb.FundamentalOrbit.Borel
/--
info: 'TopComb.FundamentalOrbit.Borel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.Borel

#check @TopComb.FundamentalOrbit.borelPoint
/--
info: 'TopComb.FundamentalOrbit.borelPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.borelPoint

#check @TopComb.FundamentalOrbit.autLoop
/--
info: 'TopComb.FundamentalOrbit.autLoop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.autLoop

#check @TopComb.FundamentalOrbit.autLoop_eq
/--
info: 'TopComb.FundamentalOrbit.autLoop_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.autLoop_eq

#check @TopComb.FundamentalOrbit.autLoop_surjective
/--
info: 'TopComb.FundamentalOrbit.autLoop_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.autLoop_surjective

#check @TopComb.FundamentalOrbit.autLoop_mul
/--
info: 'TopComb.FundamentalOrbit.autLoop_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.autLoop_mul

#check @TopComb.FundamentalOrbit.autLoopHom
/--
info: 'TopComb.FundamentalOrbit.autLoopHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.autLoopHom

#check @TopComb.FundamentalOrbit.ker_autLoop
/--
info: 'TopComb.FundamentalOrbit.ker_autLoop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.ker_autLoop

#check @TopComb.FundamentalOrbit.borelHom
/--
info: 'TopComb.FundamentalOrbit.borelHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.borelHom

#check @TopComb.FundamentalOrbit.borelHom_apply
/--
info: 'TopComb.FundamentalOrbit.borelHom_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.borelHom_apply

#check @TopComb.FundamentalOrbit.borelEquiv
/--
info: 'TopComb.FundamentalOrbit.borelEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.borelEquiv

#check @TopComb.OrbitComponent.underlying
/--
info: 'TopComb.OrbitComponent.underlying' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitComponent.underlying

#check @TopComb.OrbitComponent.underlying_injective
/--
info: 'TopComb.OrbitComponent.underlying_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitComponent.underlying_injective

#check @TopComb.OrbitComponent.underlying_embedding
/--
info: 'TopComb.OrbitComponent.underlying_embedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitComponent.underlying_embedding

#check @TopComb.FundamentalOrbit.evaluate
/--
info: 'TopComb.FundamentalOrbit.evaluate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.evaluate

#check @TopComb.FundamentalOrbit.lift_component_path
/--
info: 'TopComb.FundamentalOrbit.lift_component_path' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.lift_component_path

#check @TopComb.FundamentalOrbit.identityComponent
/--
info: 'TopComb.FundamentalOrbit.identityComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.identityComponent

#check @TopComb.FundamentalOrbit.Components
/--
info: 'TopComb.FundamentalOrbit.Components' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.Components

#check @TopComb.FundamentalOrbit.project
/--
info: 'TopComb.FundamentalOrbit.project' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.project

#check @TopComb.FundamentalOrbit.project_eq
/--
info: 'TopComb.FundamentalOrbit.project_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.project_eq

#check @TopComb.FundamentalOrbit.componentsEquiv
/--
info: 'TopComb.FundamentalOrbit.componentsEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.componentsEquiv

#check @TopComb.FundamentalOrbit.coverPush
/--
info: 'TopComb.FundamentalOrbit.coverPush' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.coverPush

#check @TopComb.FundamentalOrbit.prepend
/--
info: 'TopComb.FundamentalOrbit.prepend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.prepend

#check @TopComb.FundamentalOrbit.Cover
/--
info: 'TopComb.FundamentalOrbit.Cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.Cover

#check @TopComb.FundamentalOrbit.coverMap
/--
info: 'TopComb.FundamentalOrbit.coverMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.coverMap

#check @TopComb.FundamentalOrbit.coverMap_apply
/--
info: 'TopComb.FundamentalOrbit.coverMap_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.coverMap_apply

#check @TopComb.FundamentalOrbit.coverMap_id
/--
info: 'TopComb.FundamentalOrbit.coverMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.coverMap_id

#check @TopComb.FundamentalOrbit.coverMap_comp
/--
info: 'TopComb.FundamentalOrbit.coverMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.coverMap_comp

#check @TopComb.FundamentalOrbit.universalCover
/--
info: 'TopComb.FundamentalOrbit.universalCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.universalCover

#check @TopComb.FundamentalOrbit.spaces
/--
info: 'TopComb.FundamentalOrbit.spaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.spaces

#check @TopComb.FundamentalOrbit.projection
/--
info: 'TopComb.FundamentalOrbit.projection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.projection

#check @TopComb.FundamentalOrbit.projection_range
/--
info: 'TopComb.FundamentalOrbit.projection_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.projection_range

#check @TopComb.FundamentalOrbit.projection_covering
/--
info: 'TopComb.FundamentalOrbit.projection_covering' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.projection_covering

#check @TopComb.FundamentalOrbit.cover_simply_connected
/--
info: 'TopComb.FundamentalOrbit.cover_simply_connected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.cover_simply_connected

#check @TopComb.FundamentalOrbit.evaluateHom
/--
info: 'TopComb.FundamentalOrbit.evaluateHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.evaluateHom

#check @TopComb.FundamentalOrbit.discreteHom_eq
/--
info: 'TopComb.FundamentalOrbit.discreteHom_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.discreteHom_eq

#check @TopComb.FundamentalOrbit.exact_evaluate
/--
info: 'TopComb.FundamentalOrbit.exact_evaluate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.exact_evaluate

#check @TopComb.FundamentalOrbit.discreteHom_ker_le
/--
info: 'TopComb.FundamentalOrbit.discreteHom_ker_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.discreteHom_ker_le

#check @TopComb.FundamentalOrbit.discreteProject
/--
info: 'TopComb.FundamentalOrbit.discreteProject' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.discreteProject

#check @TopComb.FundamentalOrbit.discreteProject_apply
/--
info: 'TopComb.FundamentalOrbit.discreteProject_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.discreteProject_apply

#check @TopComb.FundamentalOrbit.exact_discrete
/--
info: 'TopComb.FundamentalOrbit.exact_discrete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.exact_discrete

#check @TopComb.FundamentalOrbit.discreteProject_surjective
/--
info: 'TopComb.FundamentalOrbit.discreteProject_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.discreteProject_surjective

#check @TopComb.FundamentalOrbit.discrete_exact
/--
info: 'TopComb.FundamentalOrbit.discrete_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.discrete_exact

#check @TopComb.FundamentalOrbit.Space
/--
info: 'TopComb.FundamentalOrbit.Space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.Space

#check @TopComb.FundamentalOrbit.Loops
/--
info: 'TopComb.FundamentalOrbit.Loops' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.Loops

#check @TopComb.FundamentalOrbit.loopHom
/--
info: 'TopComb.FundamentalOrbit.loopHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.loopHom

#check @TopComb.FundamentalOrbit.loopHom_injective
/--
info: 'TopComb.FundamentalOrbit.loopHom_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.loopHom_injective

#check @TopComb.FundamentalOrbit.discreteHom
/--
info: 'TopComb.FundamentalOrbit.discreteHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.discreteHom

#check @TopComb.FundamentalOrbit.endAuto
/--
info: 'TopComb.FundamentalOrbit.endAuto' depends on axioms:
[Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.endAuto

#check @TopComb.FundamentalOrbit.mapAut_surjective
/--
info: 'TopComb.FundamentalOrbit.mapAut_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.mapAut_surjective

#check @TopComb.FundamentalOrbit.discreteHom_surjective
/--
info: 'TopComb.FundamentalOrbit.discreteHom_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.discreteHom_surjective

#check @TopComb.FundamentalOrbit.discreteLoopHom
/--
info: 'TopComb.FundamentalOrbit.discreteLoopHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.discreteLoopHom

#check @TopComb.FundamentalOrbit.ComponentAut
/--
info: 'TopComb.FundamentalOrbit.ComponentAut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.ComponentAut

#check @TopComb.FundamentalOrbit.componentHom
/--
info: 'TopComb.FundamentalOrbit.componentHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.componentHom

#check @TopComb.FundamentalOrbit.componentHom_surjective
/--
info: 'TopComb.FundamentalOrbit.componentHom_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.componentHom_surjective

#check @TopComb.FundamentalOrbit.exact
/--
info: 'TopComb.FundamentalOrbit.exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.exact

#check @TopComb.OrbitLoops.bundle
/--
info: 'TopComb.OrbitLoops.bundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.bundle

#check @TopComb.OrbitLoops.fibre_coordinate
/--
info: 'TopComb.OrbitLoops.fibre_coordinate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.fibre_coordinate

#check @TopComb.OrbitLoops.local_fibration
/--
info: 'TopComb.OrbitLoops.local_fibration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.local_fibration

#check @TopComb.OrbitLoops.bundle_fibration
/--
info: 'TopComb.OrbitLoops.bundle_fibration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.bundle_fibration

#check @TopComb.OrbitLoops.includeFibre
/--
info: 'TopComb.OrbitLoops.includeFibre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.includeFibre

#check @TopComb.OrbitLoops.fibreHomeomorph
/--
info: 'TopComb.OrbitLoops.fibreHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.fibreHomeomorph

#check @TopComb.FundamentalOrbit.productPath
/--
info: 'TopComb.FundamentalOrbit.productPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.productPath

#check @TopComb.FundamentalOrbit.productPath_mk
/--
info: 'TopComb.FundamentalOrbit.productPath_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.productPath_mk

#check @TopComb.FundamentalOrbit.productPath_continuous
/--
info: 'TopComb.FundamentalOrbit.productPath_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.productPath_continuous

#check @TopComb.FundamentalOrbit.inverse_endpoint
/--
info: 'TopComb.FundamentalOrbit.inverse_endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.inverse_endpoint

#check @TopComb.FundamentalOrbit.inversePath
/--
info: 'TopComb.FundamentalOrbit.inversePath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.inversePath

#check @TopComb.FundamentalOrbit.inversePath_mk
/--
info: 'TopComb.FundamentalOrbit.inversePath_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.inversePath_mk

#check @TopComb.FundamentalOrbit.inversePath_continuous
/--
info: 'TopComb.FundamentalOrbit.inversePath_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.inversePath_continuous

#check @TopComb.OrbitLoops.square
/--
info: 'TopComb.OrbitLoops.square' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.square

#check @TopComb.OrbitLoops.proj
/--
info: 'TopComb.OrbitLoops.proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.proj

#check @TopComb.OrbitLoops.proj_smul
/--
info: 'TopComb.OrbitLoops.proj_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.proj_smul

#check @TopComb.OrbitLoops.descend
/--
info: 'TopComb.OrbitLoops.descend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.descend

#check @TopComb.OrbitLoops.lift_loop
/--
info: 'TopComb.OrbitLoops.lift_loop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.lift_loop

#check @TopComb.OrbitLoops.lift_square
/--
info: 'TopComb.OrbitLoops.lift_square' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.lift_square

#check @TopComb.OrbitLoops.descend_eq
/--
info: 'TopComb.OrbitLoops.descend_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.descend_eq

#check @TopComb.FundamentalOrbit.open_of_comp_locally_injective
/--
info: 'TopComb.FundamentalOrbit.open_of_comp_locally_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.open_of_comp_locally_injective

#check @TopComb.FundamentalOrbit.open_pullback
/--
info: 'TopComb.FundamentalOrbit.open_pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.open_pullback

#check @TopComb.FundamentalOrbit.covering_pullback
/--
info: 'TopComb.FundamentalOrbit.covering_pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.covering_pullback

#check @TopComb.FundamentalOrbit.open_ofBasedPath
/--
info: 'TopComb.FundamentalOrbit.open_ofBasedPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.open_ofBasedPath

#check @TopComb.OrbitLoops.project_close
/--
info: 'TopComb.OrbitLoops.project_close' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.project_close

#check @TopComb.OrbitLoops.include_close
/--
info: 'TopComb.OrbitLoops.include_close' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitLoops.include_close

#check @TopComb.FundamentalOrbit.BaseLoops
/--
info: 'TopComb.FundamentalOrbit.BaseLoops' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.BaseLoops

#check @TopComb.FundamentalOrbit.classLoop
/--
info: 'TopComb.FundamentalOrbit.classLoop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.classLoop

#check @TopComb.FundamentalOrbit.classLoop_eq
/--
info: 'TopComb.FundamentalOrbit.classLoop_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.classLoop_eq

#check @TopComb.FundamentalOrbit.classLoop_mul
/--
info: 'TopComb.FundamentalOrbit.classLoop_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.classLoop_mul

#check @TopComb.FundamentalOrbit.classLoop_surjective
/--
info: 'TopComb.FundamentalOrbit.classLoop_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.classLoop_surjective

#check @TopComb.FundamentalOrbit.classLoopHom
/--
info: 'TopComb.FundamentalOrbit.classLoopHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.classLoopHom

#check @TopComb.FundamentalOrbit.project_surjective
/--
info: 'TopComb.FundamentalOrbit.project_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.project_surjective

#check @TopComb.FundamentalOrbit.ker_classLoop
/--
info: 'TopComb.FundamentalOrbit.ker_classLoop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.ker_classLoop

#check @TopComb.FundamentalOrbit.baseHom
/--
info: 'TopComb.FundamentalOrbit.baseHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.baseHom

#check @TopComb.FundamentalOrbit.baseHom_apply
/--
info: 'TopComb.FundamentalOrbit.baseHom_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.baseHom_apply

#check @TopComb.FundamentalOrbit.baseEquiv
/--
info: 'TopComb.FundamentalOrbit.baseEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.baseEquiv

#check @TopComb.FundamentalOrbit.compare_projection
/--
info: 'TopComb.FundamentalOrbit.compare_projection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.compare_projection

#check @TopComb.FundamentalOrbit.compare_inclusion
/--
info: 'TopComb.FundamentalOrbit.compare_inclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.compare_inclusion

#check @TopComb.FundamentalOrbit.lift
/--
info: 'TopComb.FundamentalOrbit.lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.lift

#check @TopComb.FundamentalOrbit.aut_embedding
/--
info: 'TopComb.FundamentalOrbit.aut_embedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.aut_embedding

#check @TopComb.FundamentalOrbit.continuous_componentHom
/--
info: 'TopComb.FundamentalOrbit.continuous_componentHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.continuous_componentHom

#check @TopComb.FundamentalOrbit.continuous_lift
/--
info: 'TopComb.FundamentalOrbit.continuous_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.continuous_lift

#check @TopComb.FundamentalOrbit.aut_continuous_iff
/--
info: 'TopComb.FundamentalOrbit.aut_continuous_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.aut_continuous_iff

#check @TopComb.FundamentalOrbit.lift_proj
/--
info: 'TopComb.FundamentalOrbit.lift_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.lift_proj

#check @TopComb.FundamentalOrbit.aut_pullback
/--
info: 'TopComb.FundamentalOrbit.aut_pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.aut_pullback

#check @TopComb.FundamentalOrbit.componentHom_covering
/--
info: 'TopComb.FundamentalOrbit.componentHom_covering' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.componentHom_covering

#check @TopComb.FundamentalOrbit.kernel_discrete
/--
info: 'TopComb.FundamentalOrbit.kernel_discrete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.kernel_discrete

#check @TopComb.FundamentalOrbit.Representative
/--
info: 'TopComb.FundamentalOrbit.Representative' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.Representative

#check @TopComb.FundamentalOrbit.forgetPath
/--
info: 'TopComb.FundamentalOrbit.forgetPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.forgetPath

#check @TopComb.FundamentalOrbit.continuous_forgetPath
/--
info: 'TopComb.FundamentalOrbit.continuous_forgetPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.continuous_forgetPath

#check @TopComb.FundamentalOrbit.forgetPath_surjective
/--
info: 'TopComb.FundamentalOrbit.forgetPath_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.forgetPath_surjective

#check @TopComb.FundamentalOrbit.open_forgetPath
/--
info: 'TopComb.FundamentalOrbit.open_forgetPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.open_forgetPath

#check @TopComb.FundamentalOrbit.endpoint_eq
/--
info: 'TopComb.FundamentalOrbit.endpoint_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.endpoint_eq

#check @TopComb.FundamentalOrbit.repPath
/--
info: 'TopComb.FundamentalOrbit.repPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.repPath

#check @TopComb.FundamentalOrbit.repPath_mk
/--
info: 'TopComb.FundamentalOrbit.repPath_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.repPath_mk

#check @TopComb.FundamentalOrbit.repPath_continuous
/--
info: 'TopComb.FundamentalOrbit.repPath_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.repPath_continuous

#check @TopComb.FundamentalOrbit.continuous_base
/--
info: 'TopComb.FundamentalOrbit.continuous_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.continuous_base

#check @TopComb.FundamentalOrbit.continuous_inverse_base
/--
info: 'TopComb.FundamentalOrbit.continuous_inverse_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.continuous_inverse_base

#check @TopComb.FundamentalOrbit.freeOrbit
/--
info: 'TopComb.FundamentalOrbit.freeOrbit' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.freeOrbit

#check @TopComb.FundamentalOrbit.freePoint
/--
info: 'TopComb.FundamentalOrbit.freePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.freePoint

#check @TopComb.FundamentalOrbit.ofSpace
/--
info: 'TopComb.FundamentalOrbit.ofSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FundamentalOrbit.ofSpace
