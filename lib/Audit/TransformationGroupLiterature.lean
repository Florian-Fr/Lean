module

import TopComb.EquivariantHomotopy.TorusRep.RealRepresentationRing
import TopComb.EquivariantHomotopy.TorusRepInfinite.Classification
import TopComb.EquivariantHomotopy.TorusRepInfinite.GeneralizedSpheres
import TopComb.EquivariantRetracts.Characterization
import TopComb.EquivariantRetracts.FixedPointCriterion
import TopComb.GCW.FixedWhitehead
import TopComb.GCW.Whitehead
import TopComb.TransformationGroups.CircleDescent
import TopComb.TransformationGroups.CollaringCollar
import TopComb.TransformationGroups.CompactCollar
import TopComb.TransformationGroups.CompactSmoothEmbedding
import TopComb.TransformationGroups.ContractibleOrbits
import TopComb.TransformationGroups.FiniteStabilizers
import TopComb.TransformationGroups.HaarIntegral
import TopComb.TransformationGroups.Lashof
import TopComb.TransformationGroups.LocalOrbitTypes
import TopComb.TransformationGroups.PathLifting
import TopComb.TransformationGroups.SliceAtPoint
import TopComb.TransformationGroups.SmoothActions.FixedPointLinearization
import TopComb.TransformationGroups.TwistedClassification
import TopComb.TransformationGroups.TwistedClassifyingMaps
import TopComb.TransformationGroups.TwistedNumerableTransport

/-! # Transformation group literature · Actions and bundles -/

#check @TopComb.TorusRep.equivalent_iff_dimensions
/--
info: 'TopComb.TorusRep.equivalent_iff_dimensions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.equivalent_iff_dimensions

#check @TopComb.TorusRep.generalizedSphereEquiv
/--
info: 'TopComb.TorusRep.generalizedSphereEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.generalizedSphereEquiv

#check @TopComb.TorusRep.existsUnique_linear_lift
/--
info: 'TopComb.TorusRep.existsUnique_linear_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.existsUnique_linear_lift

#check @TopComb.isGENR_iff_all_fixedPoints
/--
info: 'TopComb.isGENR_iff_all_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGENR_iff_all_fixedPoints

#check @TopComb.isGENR_iff_fixedPoints_of_finite
/--
info: 'TopComb.isGENR_iff_fixedPoints_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGENR_iff_fixedPoints_of_finite

#check @TopComb.RelGCWComplex.bijective_mapRight_of_weak
/--
info: 'TopComb.RelGCWComplex.bijective_mapRight_of_weak' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.bijective_mapRight_of_weak

#check @TopComb.RelGCWComplex.exists_gHomotopyEquiv_of_weak
/--
info: 'TopComb.RelGCWComplex.exists_gHomotopyEquiv_of_weak' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_gHomotopyEquiv_of_weak

#check @TopComb.Lashof.existsUnique_descent_of_complex
/--
info: 'TopComb.Lashof.existsUnique_descent_of_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.existsUnique_descent_of_complex

#check @TopComb.Lashof.circleDescent
/--
info: 'TopComb.Lashof.circleDescent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.circleDescent

#check @TopComb.Lashof.circleDescent_inverse
/--
info: 'TopComb.Lashof.circleDescent_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.circleDescent_inverse

#check @TopComb.Lashof.circleDescent_natural
/--
info: 'TopComb.Lashof.circleDescent_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.circleDescent_natural

#check @TopComb.Collaring.exists_isCollar_of_compact
/--
info: 'TopComb.Collaring.exists_isCollar_of_compact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.exists_isCollar_of_compact

#check @TopComb.Collaring.exists_closedCollar_of_compact
/--
info: 'TopComb.Collaring.exists_closedCollar_of_compact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.exists_closedCollar_of_compact

#check @TopComb.exists_equivariant_smoothEmbedding
/--
info: 'TopComb.exists_equivariant_smoothEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_smoothEmbedding

#check @TopComb.isPreconnected_nonprincipal_of_contractible
/--
info: 'TopComb.isPreconnected_nonprincipal_of_contractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPreconnected_nonprincipal_of_contractible

#check @TopComb.isPreconnected_euclidean_singular_union_exceptional
/--
info: 'TopComb.isPreconnected_euclidean_singular_union_exceptional' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPreconnected_euclidean_singular_union_exceptional

#check @TopComb.finite_stabilizers_of_isFiniteType
/--
info: 'TopComb.finite_stabilizers_of_isFiniteType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_stabilizers_of_isFiniteType

#check @TopComb.finite_stabilizer_representatives
/--
info: 'TopComb.finite_stabilizer_representatives' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_stabilizer_representatives

#check @TopComb.exists_open_finite_orbitTypes
/--
info: 'TopComb.exists_open_finite_orbitTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_open_finite_orbitTypes

#check @TopComb.finite_orbitTypes_of_smooth_compact
/--
info: 'TopComb.finite_orbitTypes_of_smooth_compact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_orbitTypes_of_smooth_compact

#check @TopComb.IsSlice.inter_open
/--
info: 'TopComb.IsSlice.inter_open' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.inter_open

#check @TopComb.exists_slice_retraction
/--
info: 'TopComb.exists_slice_retraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_slice_retraction

#check @TopComb.exists_normalized_linearization
/--
info: 'TopComb.exists_normalized_linearization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_normalized_linearization

#check @TopComb.TwistedBundle.Classifies
/--
info: 'TopComb.TwistedBundle.Classifies' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.Classifies

#check @TopComb.TwistedBundle.Classifies.homotopic
/--
info: 'TopComb.TwistedBundle.Classifies.homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.Classifies.homotopic

#check @TopComb.TwistedBundle.exists_classifies_unique_up_to_homotopy
/--
info: 'TopComb.TwistedBundle.exists_classifies_unique_up_to_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.exists_classifies_unique_up_to_homotopy

/-! ## Results reused from the library -/

#check @TopComb.Collaring.exists_isTameOn_scale_of_shrink
/--
info: 'TopComb.Collaring.exists_isTameOn_scale_of_shrink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.exists_isTameOn_scale_of_shrink

#check @TopComb.Collaring.exists_isTameOn_scale
/--
info: 'TopComb.Collaring.exists_isTameOn_scale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collaring.exists_isTameOn_scale

#check @TopComb.existsUnique_haarIntegral
/--
info: 'TopComb.existsUnique_haarIntegral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_haarIntegral

#check @TopComb.eq_haarIntegral_of_isMulLeftInvariant
/--
info: 'TopComb.eq_haarIntegral_of_isMulLeftInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_haarIntegral_of_isMulLeftInvariant

#check @TopComb.Lashof.alpha_bijective_of_complex
/--
info: 'TopComb.Lashof.alpha_bijective_of_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.alpha_bijective_of_complex

#check @TopComb.Lashof.iso_of_borel_iso
/--
info: 'TopComb.Lashof.iso_of_borel_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.iso_of_borel_iso

#check @TopComb.Lashof.exists_borel_iso
/--
info: 'TopComb.Lashof.exists_borel_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.exists_borel_iso

#check @TopComb.exists_lift_path_of_mk_eq
/--
info: 'TopComb.exists_lift_path_of_mk_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lift_path_of_mk_eq

#check @TopComb.IsTwistedBundle.hasTransport_of_numerable
/--
info: 'TopComb.IsTwistedBundle.hasTransport_of_numerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.hasTransport_of_numerable

#check @TopComb.IsTwistedBundle.pullbacksIso_of_numerable
/--
info: 'TopComb.IsTwistedBundle.pullbacksIso_of_numerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTwistedBundle.pullbacksIso_of_numerable

#check @TopComb.TwistedBundle.pullbacksIso_iff
/--
info: 'TopComb.TwistedBundle.pullbacksIso_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.pullbacksIso_iff

#check @TopComb.isGENR_iff
/--
info: 'TopComb.isGENR_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGENR_iff

#check @TopComb.RelGCWComplex.exists_cellular_homotopy
/--
info: 'TopComb.RelGCWComplex.exists_cellular_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_cellular_homotopy

#check @TopComb.TorusRep.finiteSphereHom_bijective
/--
info: 'TopComb.TorusRep.finiteSphereHom_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.finiteSphereHom_bijective

#check @TopComb.TorusRep.map_finiteRepTypes_bijective
/--
info: 'TopComb.TorusRep.map_finiteRepTypes_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.map_finiteRepTypes_bijective

#check @TopComb.TorusRep.map_repTypes_bijective
/--
info: 'TopComb.TorusRep.map_repTypes_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.map_repTypes_bijective
