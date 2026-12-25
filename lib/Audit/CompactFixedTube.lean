module

import TopComb.TransformationGroups.CompactFixedTube.FixedChart
import TopComb.TransformationGroups.CompactFixedTube.FixedRadialTube
import TopComb.TransformationGroups.CompactFixedTube.FixedRetraction
import TopComb.TransformationGroups.CompactFixedTube.LargerIsotropy
import TopComb.TransformationGroups.CompactFixedTube.Tube

/-! # Axiom audit of the library: foliated tubes in fixed point sets for compact Lie groups

Prints the results of `TopComb.TransformationGroups.CompactFixedTube` (Kushkuley and Balanov,
*Geometric Methods in Degree Theory for Equivariant Maps*, Remark 3.3 for compact Lie groups: the
coordinates of `M^H` in a slice, the set of the points of `M^H` with a larger isotropy group, the
retraction to `M^H`, and the foliated tubes) and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CompactFixedTube.lean`. -/

-- TopComb.TransformationGroups.CompactFixedTube.FixedChart

#check TopComb.CompactFixedTube.IsLinearSliceMap
/--
info: 'TopComb.CompactFixedTube.IsLinearSliceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactFixedTube.IsLinearSliceMap

#check TopComb.CompactFixedTube.IsLinearSliceMap.mem_stabilizer_iff
/--
info: 'TopComb.CompactFixedTube.IsLinearSliceMap.mem_stabilizer_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactFixedTube.IsLinearSliceMap.mem_stabilizer_iff

#check TopComb.CompactFixedTube.exists_linearSliceMap
/--
info: 'TopComb.CompactFixedTube.exists_linearSliceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactFixedTube.exists_linearSliceMap

#check TopComb.CompactFixedTube.exists_orbit_section
/--
info: 'TopComb.CompactFixedTube.exists_orbit_section' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactFixedTube.exists_orbit_section

#check TopComb.CompactFixedTube.exists_fixedSliceCoordinates
/--
info: 'TopComb.CompactFixedTube.exists_fixedSliceCoordinates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactFixedTube.exists_fixedSliceCoordinates

-- TopComb.TransformationGroups.CompactFixedTube.LargerIsotropy

#check TopComb.CompactFixedTube.conicAt_of_smul
/--
info: 'TopComb.CompactFixedTube.conicAt_of_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactFixedTube.conicAt_of_smul

#check TopComb.CompactFixedTube.largerIsotropy

#check TopComb.CompactFixedTube.smul_mem_largerIsotropy
/--
info: 'TopComb.CompactFixedTube.smul_mem_largerIsotropy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactFixedTube.smul_mem_largerIsotropy

#check TopComb.CompactFixedTube.smul_mem_largerIsotropy_iff
/--
info: 'TopComb.CompactFixedTube.smul_mem_largerIsotropy_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactFixedTube.smul_mem_largerIsotropy_iff

#check TopComb.CompactFixedTube.isClosed_largerIsotropy
/--
info: 'TopComb.CompactFixedTube.isClosed_largerIsotropy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactFixedTube.isClosed_largerIsotropy

#check TopComb.CompactFixedTube.conicAt_largerIsotropy
/--
info: 'TopComb.CompactFixedTube.conicAt_largerIsotropy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactFixedTube.conicAt_largerIsotropy

-- TopComb.TransformationGroups.CompactFixedTube.FixedRetraction

#check TopComb.CompactFixedTube.normalizerRep
/--
info: 'TopComb.CompactFixedTube.normalizerRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactFixedTube.normalizerRep

#check TopComb.CompactFixedTube.fixedVectors
/--
info: 'TopComb.CompactFixedTube.fixedVectors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactFixedTube.fixedVectors

#check TopComb.CompactFixedTube.fixedProjection
/--
info: 'TopComb.CompactFixedTube.fixedProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactFixedTube.fixedProjection

#check TopComb.CompactFixedTube.map_mem_fixedVectors
/--
info: 'TopComb.CompactFixedTube.map_mem_fixedVectors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactFixedTube.map_mem_fixedVectors

#check TopComb.CompactFixedTube.fixedProjection_mem
/--
info: 'TopComb.CompactFixedTube.fixedProjection_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactFixedTube.fixedProjection_mem

#check TopComb.CompactFixedTube.fixedProjection_eq_self
/--
info: 'TopComb.CompactFixedTube.fixedProjection_eq_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactFixedTube.fixedProjection_eq_self

#check TopComb.CompactFixedTube.fixedProjection_map
/--
info: 'TopComb.CompactFixedTube.fixedProjection_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactFixedTube.fixedProjection_map

#check TopComb.CompactFixedTube.invariantRetraction_fixedBase
/--
info: 'TopComb.CompactFixedTube.invariantRetraction_fixedBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactFixedTube.invariantRetraction_fixedBase

-- TopComb.TransformationGroups.CompactFixedTube.FixedRadialTube

#check TopComb.CompactFixedTube.isFoliatedTube_const
/--
info: 'TopComb.CompactFixedTube.isFoliatedTube_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactFixedTube.isFoliatedTube_const

#check TopComb.CompactFixedTube.contMDiffWithinAt_flow
/--
info: 'TopComb.CompactFixedTube.contMDiffWithinAt_flow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactFixedTube.contMDiffWithinAt_flow

#check TopComb.CompactFixedTube.isFoliatedTube_of_isRadialFunction
/--
info: 'TopComb.CompactFixedTube.isFoliatedTube_of_isRadialFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactFixedTube.isFoliatedTube_of_isRadialFunction

#check TopComb.CompactFixedTube.exists_curve_of_isRadialFunction
/--
info: 'TopComb.CompactFixedTube.exists_curve_of_isRadialFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactFixedTube.exists_curve_of_isRadialFunction

-- TopComb.TransformationGroups.CompactFixedTube.Tube

#check TopComb.CompactFixedTube.exists_isFoliatedTube_fixed
/--
info: 'TopComb.CompactFixedTube.exists_isFoliatedTube_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactFixedTube.exists_isFoliatedTube_fixed
