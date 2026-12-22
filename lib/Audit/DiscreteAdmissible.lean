module

import TopComb.TransformationGroups.DiscreteManifold

/-! Discrete fundamental categories, admissible change of groups and the index. -/

#check @TopComb.continuous_eqcomp
/--
info: 'TopComb.continuous_eqcomp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_eqcomp

#check @TopComb.eqPre
/--
info: 'TopComb.eqPre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eqPre

#check @TopComb.eqPost
/--
info: 'TopComb.eqPost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eqPost

#check @TopComb.eqcomp_interchange
/--
info: 'TopComb.eqcomp_interchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eqcomp_interchange

#check @TopComb.DiscreteFundamental
/--
info: 'TopComb.DiscreteFundamental' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental

#check @TopComb.DiscreteFundamental.Orb
/--
info: 'TopComb.DiscreteFundamental.Orb' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.Orb

#check @TopComb.DiscreteFundamental.Arrow
/--
info: 'TopComb.DiscreteFundamental.Arrow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.Arrow

#check @TopComb.DiscreteFundamental.Arrow.Rel
/--
info: 'TopComb.DiscreteFundamental.Arrow.Rel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.Arrow.Rel

#check @TopComb.DiscreteFundamental.Arrow.rel_refl
/--
info: 'TopComb.DiscreteFundamental.Arrow.rel_refl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.Arrow.rel_refl

#check @TopComb.DiscreteFundamental.Arrow.rel_symm
/--
info: 'TopComb.DiscreteFundamental.Arrow.rel_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.Arrow.rel_symm

#check @TopComb.DiscreteFundamental.Arrow.rel_trans
/--
info: 'TopComb.DiscreteFundamental.Arrow.rel_trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.Arrow.rel_trans

#check @TopComb.DiscreteFundamental.Arrow.setoid
/--
info: 'TopComb.DiscreteFundamental.Arrow.setoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.Arrow.setoid

#check @TopComb.DiscreteFundamental.Arrow.identity
/--
info: 'TopComb.DiscreteFundamental.Arrow.identity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.Arrow.identity

#check @TopComb.DiscreteFundamental.Arrow.comp
/--
info: 'TopComb.DiscreteFundamental.Arrow.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.Arrow.comp

#check @TopComb.DiscreteFundamental.Arrow.rel_comp_left
/--
info: 'TopComb.DiscreteFundamental.Arrow.rel_comp_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.Arrow.rel_comp_left

#check @TopComb.DiscreteFundamental.Arrow.rel_comp_right
/--
info: 'TopComb.DiscreteFundamental.Arrow.rel_comp_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.Arrow.rel_comp_right

#check @TopComb.DiscreteFundamental.Arrow.identity_comp
/--
info: 'TopComb.DiscreteFundamental.Arrow.identity_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.Arrow.identity_comp

#check @TopComb.DiscreteFundamental.Arrow.comp_identity
/--
info: 'TopComb.DiscreteFundamental.Arrow.comp_identity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.Arrow.comp_identity

#check @TopComb.DiscreteFundamental.Arrow.comp_assoc
/--
info: 'TopComb.DiscreteFundamental.Arrow.comp_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.Arrow.comp_assoc

#check @TopComb.DiscreteFundamental.arrow
/--
info: 'TopComb.DiscreteFundamental.arrow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.arrow

#check @TopComb.DiscreteFundamental.arrow_surjective
/--
info: 'TopComb.DiscreteFundamental.arrow_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.arrow_surjective

#check @TopComb.DiscreteFundamental.arrow_eq
/--
info: 'TopComb.DiscreteFundamental.arrow_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.arrow_eq

#check @TopComb.DiscreteFundamental.arrow_comp
/--
info: 'TopComb.DiscreteFundamental.arrow_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.arrow_comp

#check @TopComb.DiscreteFundamental.isIso_of_base_id
/--
info: 'TopComb.DiscreteFundamental.isIso_of_base_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.isIso_of_base_id

#check @TopComb.DiscreteFundamental.isIso_of_base_inverse
/--
info: 'TopComb.DiscreteFundamental.isIso_of_base_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.isIso_of_base_inverse

#check @TopComb.DiscreteFundamental.basePt
/--
info: 'TopComb.DiscreteFundamental.basePt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.basePt

#check @TopComb.DiscreteFundamental.Pieces
/--
info: 'TopComb.DiscreteFundamental.Pieces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.Pieces

#check @TopComb.DiscreteFundamental.piece
/--
info: 'TopComb.DiscreteFundamental.piece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.piece

#check @TopComb.DiscreteFundamental.piece_eq
/--
info: 'TopComb.DiscreteFundamental.piece_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.piece_eq

#check @TopComb.DiscreteFundamental.piece_smul
/--
info: 'TopComb.DiscreteFundamental.piece_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.piece_smul

#check @TopComb.DiscreteFundamental.finite_pieces
/--
info: 'TopComb.DiscreteFundamental.finite_pieces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.finite_pieces

#check @TopComb.DiscreteFundamental.piecesT2
/--
info: 'TopComb.DiscreteFundamental.piecesT2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.piecesT2

#check @TopComb.DiscreteFundamental.piece_path
/--
info: 'TopComb.DiscreteFundamental.piece_path' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.piece_path

#check @TopComb.DiscreteFundamental.component
/--
info: 'TopComb.DiscreteFundamental.component' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.component

#check @TopComb.DiscreteFundamental.component_arrow
/--
info: 'TopComb.DiscreteFundamental.component_arrow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.component_arrow

#check @TopComb.DiscreteFundamental.component_comp
/--
info: 'TopComb.DiscreteFundamental.component_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.component_comp

#check @TopComb.DiscreteSubgroup
/--
info: 'TopComb.DiscreteSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup

#check @TopComb.DiscreteSubgroup.inclusion
/--
info: 'TopComb.DiscreteSubgroup.inclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.inclusion

#check @TopComb.DiscreteSubgroup.isIso_of_underlying
/--
info: 'TopComb.DiscreteSubgroup.isIso_of_underlying' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.isIso_of_underlying

#check @TopComb.DiscreteSubgroup.isotropy
/--
info: 'TopComb.DiscreteSubgroup.isotropy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.isotropy

#check @TopComb.DiscreteSubgroup.project
/--
info: 'TopComb.DiscreteSubgroup.project' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.project

#check @TopComb.DiscreteSubgroup.project_one
/--
info: 'TopComb.DiscreteSubgroup.project_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.project_one

#check @TopComb.DiscreteSubgroup.chart
/--
info: 'TopComb.DiscreteSubgroup.chart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.chart

#check @TopComb.DiscreteSubgroup.chartArrow
/--
info: 'TopComb.DiscreteSubgroup.chartArrow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.chartArrow

#check @TopComb.DiscreteSubgroup.project_smul
/--
info: 'TopComb.DiscreteSubgroup.project_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.project_smul

#check @TopComb.DiscreteSubgroup.orbitProject
/--
info: 'TopComb.DiscreteSubgroup.orbitProject' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.orbitProject

#check @TopComb.DiscreteSubgroup.orbitProject_bijective
/--
info: 'TopComb.DiscreteSubgroup.orbitProject_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.orbitProject_bijective

#check @TopComb.DiscreteSubgroup.orbitHomeo
/--
info: 'TopComb.DiscreteSubgroup.orbitHomeo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.orbitHomeo

#check @TopComb.DiscreteSubgroup.project_injective
/--
info: 'TopComb.DiscreteSubgroup.project_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.project_injective

#check @TopComb.DiscreteSubgroup.liftPoint
/--
info: 'TopComb.DiscreteSubgroup.liftPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.liftPoint

#check @TopComb.DiscreteSubgroup.liftPoint_mem
/--
info: 'TopComb.DiscreteSubgroup.liftPoint_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.liftPoint_mem

#check @TopComb.DiscreteSubgroup.project_liftPoint
/--
info: 'TopComb.DiscreteSubgroup.project_liftPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.project_liftPoint

#check @TopComb.DiscreteSubgroup.Slice
/--
info: 'TopComb.DiscreteSubgroup.Slice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.Slice

#check @TopComb.DiscreteSubgroup.liftPoint_fixed
/--
info: 'TopComb.DiscreteSubgroup.liftPoint_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.liftPoint_fixed

#check @TopComb.DiscreteSubgroup.liftBase
/--
info: 'TopComb.DiscreteSubgroup.liftBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.liftBase

#check @TopComb.DiscreteSubgroup.liftBase_one
/--
info: 'TopComb.DiscreteSubgroup.liftBase_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.liftBase_one

#check @TopComb.DiscreteSubgroup.liftBase_mem
/--
info: 'TopComb.DiscreteSubgroup.liftBase_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.liftBase_mem

#check @TopComb.DiscreteSubgroup.project_liftBase
/--
info: 'TopComb.DiscreteSubgroup.project_liftBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.project_liftBase

#check @TopComb.DiscreteSubgroup.project_mem
/--
info: 'TopComb.DiscreteSubgroup.project_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.project_mem

#check @TopComb.DiscreteSubgroup.liftBase_unique
/--
info: 'TopComb.DiscreteSubgroup.liftBase_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.liftBase_unique

#check @TopComb.DiscreteSubgroup.liftPath
/--
info: 'TopComb.DiscreteSubgroup.liftPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.liftPath

#check @TopComb.DiscreteSubgroup.comp_chart
/--
info: 'TopComb.DiscreteSubgroup.comp_chart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.comp_chart

#check @TopComb.DiscreteSubgroup.component_chart
/--
info: 'TopComb.DiscreteSubgroup.component_chart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.component_chart

#check @TopComb.DiscreteSubgroup.chart_injective
/--
info: 'TopComb.DiscreteSubgroup.chart_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.chart_injective

#check @TopComb.DiscreteSubgroup.chart_surjective
/--
info: 'TopComb.DiscreteSubgroup.chart_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.chart_surjective

#check @TopComb.DiscreteSubgroup.basisObject
/--
info: 'TopComb.DiscreteSubgroup.basisObject' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.basisObject

#check @TopComb.DiscreteSubgroup.basisArrow
/--
info: 'TopComb.DiscreteSubgroup.basisArrow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.basisArrow

#check @TopComb.DiscreteSubgroup.component_basis
/--
info: 'TopComb.DiscreteSubgroup.component_basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.component_basis

#check @TopComb.DiscreteSubgroup.component_factor
/--
info: 'TopComb.DiscreteSubgroup.component_factor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.component_factor

#check @TopComb.DiscreteSubgroup.basis_bijective
/--
info: 'TopComb.DiscreteSubgroup.basis_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.basis_bijective

#check @TopComb.DiscreteSubgroup.inclusion_admissible
/--
info: 'TopComb.DiscreteSubgroup.inclusion_admissible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.inclusion_admissible

#check @TopComb.irreducibleIndex_of_basis
/--
info: 'TopComb.irreducibleIndex_of_basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.irreducibleIndex_of_basis

#check @TopComb.DiscreteSubgroup.Fits
/--
info: 'TopComb.DiscreteSubgroup.Fits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.Fits

#check @TopComb.DiscreteSubgroup.chart_iso
/--
info: 'TopComb.DiscreteSubgroup.chart_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.chart_iso

#check @TopComb.DiscreteSubgroup.chart_isotropy
/--
info: 'TopComb.DiscreteSubgroup.chart_isotropy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.chart_isotropy

#check @TopComb.DiscreteSubgroup.fits_of_chart_iso
/--
info: 'TopComb.DiscreteSubgroup.fits_of_chart_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.fits_of_chart_iso

#check @TopComb.DiscreteSubgroup.chart_iso_of_fits
/--
info: 'TopComb.DiscreteSubgroup.chart_iso_of_fits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.chart_iso_of_fits

#check @TopComb.DiscreteSubgroup.inclusion_index
/--
info: 'TopComb.DiscreteSubgroup.inclusion_index' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.inclusion_index

#check @TopComb.DiscreteSubgroup.fixed_eq
/--
info: 'TopComb.DiscreteSubgroup.fixed_eq' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.fixed_eq

#check @TopComb.DiscreteSubgroup.expand
/--
info: 'TopComb.DiscreteSubgroup.expand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.expand

#check @TopComb.DiscreteSubgroup.expand_one
/--
info: 'TopComb.DiscreteSubgroup.expand_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.expand_one

#check @TopComb.DiscreteSubgroup.fixed_one
/--
info: 'TopComb.DiscreteSubgroup.fixed_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.fixed_one

#check @TopComb.DiscreteSubgroup.embedOrbit
/--
info: 'TopComb.DiscreteSubgroup.embedOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.embedOrbit

#check @TopComb.DiscreteSubgroup.embedOrbit_mk
/--
info: 'TopComb.DiscreteSubgroup.embedOrbit_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.embedOrbit_mk

#check @TopComb.DiscreteSubgroup.embedOrbit_injective
/--
info: 'TopComb.DiscreteSubgroup.embedOrbit_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.embedOrbit_injective

#check @TopComb.DiscreteSubgroup.expand_embed
/--
info: 'TopComb.DiscreteSubgroup.expand_embed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.expand_embed

#check @TopComb.DiscreteSubgroup.indObj
/--
info: 'TopComb.DiscreteSubgroup.indObj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.indObj

#check @TopComb.DiscreteSubgroup.baseExpand
/--
info: 'TopComb.DiscreteSubgroup.baseExpand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.baseExpand

#check @TopComb.DiscreteSubgroup.baseExpand_embed
/--
info: 'TopComb.DiscreteSubgroup.baseExpand_embed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.baseExpand_embed

#check @TopComb.DiscreteSubgroup.baseExpand_one
/--
info: 'TopComb.DiscreteSubgroup.baseExpand_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.baseExpand_one

#check @TopComb.DiscreteSubgroup.expand_comp
/--
info: 'TopComb.DiscreteSubgroup.expand_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.expand_comp

#check @TopComb.DiscreteSubgroup.baseExpand_id
/--
info: 'TopComb.DiscreteSubgroup.baseExpand_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.baseExpand_id

#check @TopComb.DiscreteSubgroup.baseExpand_comp
/--
info: 'TopComb.DiscreteSubgroup.baseExpand_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.baseExpand_comp

#check @TopComb.DiscreteSubgroup.baseExpand_injective
/--
info: 'TopComb.DiscreteSubgroup.baseExpand_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.baseExpand_injective

#check @TopComb.DiscreteSubgroup.baseExpand_mem
/--
info: 'TopComb.DiscreteSubgroup.baseExpand_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.baseExpand_mem

#check @TopComb.DiscreteSubgroup.baseExpand_surjective
/--
info: 'TopComb.DiscreteSubgroup.baseExpand_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.baseExpand_surjective

#check @TopComb.DiscreteSubgroup.baseExpand_path
/--
info: 'TopComb.DiscreteSubgroup.baseExpand_path' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.baseExpand_path

#check @TopComb.DiscreteSubgroup.indObj_surjective
/--
info: 'TopComb.DiscreteSubgroup.indObj_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.indObj_surjective

#check @TopComb.DiscreteSubgroup.qBijection
/--
info: 'TopComb.DiscreteSubgroup.qBijection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.qBijection

#check @TopComb.DiscreteSubgroup.indArrow
/--
info: 'TopComb.DiscreteSubgroup.indArrow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.indArrow

#check @TopComb.DiscreteSubgroup.pathBijection
/--
info: 'TopComb.DiscreteSubgroup.pathBijection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.pathBijection

#check @TopComb.DiscreteSubgroup.indArrow_trans
/--
info: 'TopComb.DiscreteSubgroup.indArrow_trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.indArrow_trans

#check @TopComb.DiscreteSubgroup.indArrow_rel
/--
info: 'TopComb.DiscreteSubgroup.indArrow_rel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.indArrow_rel

#check @TopComb.DiscreteSubgroup.indArrow_id
/--
info: 'TopComb.DiscreteSubgroup.indArrow_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.indArrow_id

#check @TopComb.DiscreteSubgroup.indArrow_comp
/--
info: 'TopComb.DiscreteSubgroup.indArrow_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.indArrow_comp

#check @TopComb.DiscreteSubgroup.induced
/--
info: 'TopComb.DiscreteSubgroup.induced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSubgroup.induced

#check @TopComb.restrictionBasis_comp_equivalence
/--
info: 'TopComb.restrictionBasis_comp_equivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.restrictionBasis_comp_equivalence

#check @TopComb.KAdmissible.comp_equivalence
/--
info: 'TopComb.KAdmissible.comp_equivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KAdmissible.comp_equivalence

#check @TopComb.irreducibleIndex_comp_equivalence
/--
info: 'TopComb.irreducibleIndex_comp_equivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.irreducibleIndex_comp_equivalence

#check @TopComb.DiscreteFundamental.Matches
/--
info: 'TopComb.DiscreteFundamental.Matches' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.Matches

#check @TopComb.DiscreteFundamental.changeGroup
/--
info: 'TopComb.DiscreteFundamental.changeGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.changeGroup

#check @TopComb.DiscreteFundamental.changeGroup_admissible
/--
info: 'TopComb.DiscreteFundamental.changeGroup_admissible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.changeGroup_admissible

#check @TopComb.DiscreteFundamental.matches_iff
/--
info: 'TopComb.DiscreteFundamental.matches_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.matches_iff

#check @TopComb.DiscreteFundamental.changeGroup_index
/--
info: 'TopComb.DiscreteFundamental.changeGroup_index' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.changeGroup_index

#check @TopComb.DiscreteFundamental.openChange
/--
info: 'TopComb.DiscreteFundamental.openChange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.openChange

#check @TopComb.DiscreteFundamental.openChange_admissible
/--
info: 'TopComb.DiscreteFundamental.openChange_admissible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.openChange_admissible

#check @TopComb.DiscreteFundamental.openChange_index
/--
info: 'TopComb.DiscreteFundamental.openChange_index' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.openChange_index

#check @TopComb.DiscreteFundamental.isOpen_subgroup_of_finrank_eq
/--
info: 'TopComb.DiscreteFundamental.isOpen_subgroup_of_finrank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.isOpen_subgroup_of_finrank_eq

#check @TopComb.DiscreteFundamental.manifoldChange
/--
info: 'TopComb.DiscreteFundamental.manifoldChange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.manifoldChange

#check @TopComb.DiscreteFundamental.manifoldChange_admissible
/--
info: 'TopComb.DiscreteFundamental.manifoldChange_admissible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.manifoldChange_admissible

#check @TopComb.DiscreteFundamental.manifoldChange_index
/--
info: 'TopComb.DiscreteFundamental.manifoldChange_index' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteFundamental.manifoldChange_index
