import TopComb.EquivariantZeros.FiniteZeros
import TopComb.EquivariantZeros.ProductForm
import TopComb.EquivariantZeros.TubeZeros
import TopComb.EquivariantZeros.CylinderZeros

/-! # Zeros of equivariant maps on a cylinder: audit -/

-- TopComb.EquivariantZeros.FiniteZeros

#check TopComb.EquivariantZeros.exists_finite_zeros
/-- info: 'TopComb.EquivariantZeros.exists_finite_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.exists_finite_zeros

#check TopComb.EquivariantZeros.exists_finite_zeros_off
/-- info: 'TopComb.EquivariantZeros.exists_finite_zeros_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.exists_finite_zeros_off

-- TopComb.EquivariantZeros.ProductForm

#check TopComb.EquivariantZeros.NormalDatum
/-- info: 'TopComb.EquivariantZeros.NormalDatum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.NormalDatum

#check TopComb.EquivariantZeros.NormalDatum.ProductFormOn
/-- info: 'TopComb.EquivariantZeros.NormalDatum.ProductFormOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.NormalDatum.ProductFormOn

#check TopComb.EquivariantZeros.NormalDatum.ProductForm
/-- info: 'TopComb.EquivariantZeros.NormalDatum.ProductForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.NormalDatum.ProductForm

#check TopComb.EquivariantZeros.NormalDatum.ProductForm.on
/-- info: 'TopComb.EquivariantZeros.NormalDatum.ProductForm.on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.NormalDatum.ProductForm.on

#check TopComb.EquivariantZeros.NormalDatum.eq_zero_of_add
/-- info: 'TopComb.EquivariantZeros.NormalDatum.eq_zero_of_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.NormalDatum.eq_zero_of_add

#check TopComb.EquivariantZeros.Settled
/-- info: 'TopComb.EquivariantZeros.Settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.Settled

#check TopComb.EquivariantZeros.settled_of_ne_zero
/-- info: 'TopComb.EquivariantZeros.settled_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.settled_of_ne_zero

#check TopComb.EquivariantZeros.Settled.eventually
/-- info: 'TopComb.EquivariantZeros.Settled.eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.Settled.eventually

#check TopComb.EquivariantZeros.eventuallyEq_smul
/-- info: 'TopComb.EquivariantZeros.eventuallyEq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.eventuallyEq_smul

#check TopComb.EquivariantZeros.NormalDatum.tendsto_e
/-- info: 'TopComb.EquivariantZeros.NormalDatum.tendsto_e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.NormalDatum.tendsto_e

#check TopComb.EquivariantZeros.NormalDatum.tendsto_e_proj
/-- info: 'TopComb.EquivariantZeros.NormalDatum.tendsto_e_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.NormalDatum.tendsto_e_proj

#check TopComb.EquivariantZeros.Settled.congr
/-- info: 'TopComb.EquivariantZeros.Settled.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.Settled.congr

#check TopComb.EquivariantZeros.Settled.smul
/-- info: 'TopComb.EquivariantZeros.Settled.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.Settled.smul

#check TopComb.EquivariantZeros.exists_productForm
/-- info: 'TopComb.EquivariantZeros.exists_productForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.exists_productForm

-- TopComb.EquivariantZeros.TubeZeros

#check TopComb.EquivariantZeros.exists_finite_zeros_on_fixed
/-- info: 'TopComb.EquivariantZeros.exists_finite_zeros_on_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.exists_finite_zeros_on_fixed

#check TopComb.EquivariantZeros.dimEq_of_linearTube
/-- info: 'TopComb.EquivariantZeros.dimEq_of_linearTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.dimEq_of_linearTube

#check TopComb.EquivariantZeros.stabilizer_e_fix
/-- info: 'TopComb.EquivariantZeros.stabilizer_e_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.stabilizer_e_fix

#check TopComb.EquivariantZeros.mem_fix_of_card_le
/-- info: 'TopComb.EquivariantZeros.mem_fix_of_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.mem_fix_of_card_le

#check TopComb.EquivariantZeros.exists_settled_ball
/-- info: 'TopComb.EquivariantZeros.exists_settled_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.exists_settled_ball

-- TopComb.EquivariantZeros.CylinderZeros

#check TopComb.EquivariantZeros.exists_settled_extension
/-- info: 'TopComb.EquivariantZeros.exists_settled_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.exists_settled_extension

#check TopComb.EquivariantZeros.finite_zeros_of_settled
/-- info: 'TopComb.EquivariantZeros.finite_zeros_of_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.finite_zeros_of_settled

#check TopComb.EquivariantZeros.clamp
/-- info: 'TopComb.EquivariantZeros.clamp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.clamp

#check TopComb.EquivariantZeros.clamp_eq_of_norm_le
/-- info: 'TopComb.EquivariantZeros.clamp_eq_of_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.clamp_eq_of_norm_le

#check TopComb.EquivariantZeros.norm_clamp_le
/-- info: 'TopComb.EquivariantZeros.norm_clamp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.norm_clamp_le

#check TopComb.EquivariantZeros.Settled.clamp
/-- info: 'TopComb.EquivariantZeros.Settled.clamp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.Settled.clamp

#check TopComb.EquivariantZeros.HasProductZeros
/-- info: 'TopComb.EquivariantZeros.HasProductZeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.HasProductZeros

#check TopComb.EquivariantZeros.exists_extension_of_productFormOn
/-- info: 'TopComb.EquivariantZeros.exists_extension_of_productFormOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.exists_extension_of_productFormOn

#check TopComb.EquivariantZeros.exists_equivariant_extension_ends
/-- info: 'TopComb.EquivariantZeros.exists_equivariant_extension_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.exists_equivariant_extension_ends

#check TopComb.EquivariantZeros.exists_extension_of_homotopy
/-- info: 'TopComb.EquivariantZeros.exists_extension_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantZeros.exists_extension_of_homotopy
