module

import TopComb.MassAssignments.IotaNumbers
import TopComb.MassAssignments.IotaRelations

/-! # Axiom audit of the library: the numbers `ι_k(m₁, …, m_k)`

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/MassAssignmentsNumbers.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`.

Propositions 2.13 and 2.14 of P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass
assignments*, Doc. Math. 30 (2025), 41–104 (arXiv:2303.01085), on the largest power of the product
of the nonzero linear forms over `𝔽₂` that is not in the ideal `(x₁^{m₁}, …, x_k^{m_k})`, and normal
forms modulo monic relations `p₁(x₁), …, p_k(x_k)` over any commutative ring. -/

#check @TopComb.MassAssignments.EulerPowNotMem
#check @TopComb.MassAssignments.iota
#check @TopComb.MassAssignments.eulerForm
#check @TopComb.MassAssignments.relIdeal
#check @TopComb.MassAssignments.EulerPowNotMemRel
#check @TopComb.MassAssignments.reduce

-- `ι₃(2, 3, 5) = 1` and `ι₂(3, 5) = 2`
example : TopComb.MassAssignments.iota ![2, 3, 5] = 1 := by
  have h := TopComb.MassAssignments.iota_two_pow_mul_add_one (k := 3) (by decide) 1
  rwa [show (fun i : Fin 3 => 2 ^ (i : ℕ) * 1 + 1) = ![2, 3, 5] from by decide] at h

example : 2 ≤ TopComb.MassAssignments.iota ![3, 5] :=
  (TopComb.MassAssignments.le_iota_two_iff (by decide) (by decide)).2
    ⟨0, by decide, by decide, by norm_num, by norm_num⟩

#check TopComb.MassAssignments.eulerPowNotMem_iff_coeff
/-- info: 'TopComb.MassAssignments.eulerPowNotMem_iff_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.eulerPowNotMem_iff_coeff

#check TopComb.MassAssignments.eulerPowNotMem_const_iff
/-- info: 'TopComb.MassAssignments.eulerPowNotMem_const_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.eulerPowNotMem_const_iff

#check TopComb.MassAssignments.EulerPowNotMem.mul_add_le_sum
/-- info: 'TopComb.MassAssignments.EulerPowNotMem.mul_add_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.EulerPowNotMem.mul_add_le_sum

#check TopComb.MassAssignments.eulerPowNotMem_iff_le_iota
/-- info: 'TopComb.MassAssignments.eulerPowNotMem_iff_le_iota' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.eulerPowNotMem_iff_le_iota

#check TopComb.MassAssignments.isGreatest_iota
/-- info: 'TopComb.MassAssignments.isGreatest_iota' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.isGreatest_iota

#check TopComb.MassAssignments.eulerPowNotMem_comp_perm
/-- info: 'TopComb.MassAssignments.eulerPowNotMem_comp_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.eulerPowNotMem_comp_perm

#check TopComb.MassAssignments.iota_comp_perm
/-- info: 'TopComb.MassAssignments.iota_comp_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.iota_comp_perm

#check TopComb.MassAssignments.eulerPowNotMem_cons_iff
/-- info: 'TopComb.MassAssignments.eulerPowNotMem_cons_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.eulerPowNotMem_cons_iff

#check TopComb.MassAssignments.eulerPowNotMem_two_pow_add
/-- info: 'TopComb.MassAssignments.eulerPowNotMem_two_pow_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.eulerPowNotMem_two_pow_add

#check TopComb.MassAssignments.eulerPowNotMem_two_mul_iff
/-- info: 'TopComb.MassAssignments.eulerPowNotMem_two_mul_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.eulerPowNotMem_two_mul_iff

#check TopComb.MassAssignments.le_iota_snoc
/-- info: 'TopComb.MassAssignments.le_iota_snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.le_iota_snoc

#check TopComb.MassAssignments.le_iota_of_two_pow_mul_lt
/-- info: 'TopComb.MassAssignments.le_iota_of_two_pow_mul_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.le_iota_of_two_pow_mul_lt

#check TopComb.MassAssignments.iota_two_pow_mul_add_one
/-- info: 'TopComb.MassAssignments.iota_two_pow_mul_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.iota_two_pow_mul_add_one

#check TopComb.MassAssignments.EulerPowNotMem.append
/-- info: 'TopComb.MassAssignments.EulerPowNotMem.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.EulerPowNotMem.append

#check TopComb.MassAssignments.le_iota_append
/-- info: 'TopComb.MassAssignments.le_iota_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.le_iota_append

#check TopComb.MassAssignments.le_iota_snoc_of_two_mul_le
/-- info: 'TopComb.MassAssignments.le_iota_snoc_of_two_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.le_iota_snoc_of_two_mul_le

#check TopComb.MassAssignments.eulerPowNotMem_two_iff
/-- info: 'TopComb.MassAssignments.eulerPowNotMem_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.eulerPowNotMem_two_iff

#check TopComb.MassAssignments.le_iota_two_iff
/-- info: 'TopComb.MassAssignments.le_iota_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.le_iota_two_iff

#check TopComb.MassAssignments.le_iota_two_two_pow_add
/-- info: 'TopComb.MassAssignments.le_iota_two_two_pow_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.le_iota_two_two_pow_add

#check TopComb.MassAssignments.two_pow_add_le_iota_snoc
/-- info: 'TopComb.MassAssignments.two_pow_add_le_iota_snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.two_pow_add_le_iota_snoc

#check TopComb.MassAssignments.two_pow_add_le_iota_snoc'
/-- info: 'TopComb.MassAssignments.two_pow_add_le_iota_snoc'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.two_pow_add_le_iota_snoc'

#check TopComb.MassAssignments.two_pow_add_le_iota
/-- info: 'TopComb.MassAssignments.two_pow_add_le_iota' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.two_pow_add_le_iota

#check TopComb.MassAssignments.two_mul_le_iota_two_mul
/-- info: 'TopComb.MassAssignments.two_mul_le_iota_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.two_mul_le_iota_two_mul

#check TopComb.MassAssignments.iota_two_mul_div_two
/-- info: 'TopComb.MassAssignments.iota_two_mul_div_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.iota_two_mul_div_two

#check TopComb.MassAssignments.iota_one
/-- info: 'TopComb.MassAssignments.iota_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.iota_one

#check TopComb.MassAssignments.map_eulerForm
/-- info: 'TopComb.MassAssignments.map_eulerForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.map_eulerForm

#check TopComb.MassAssignments.eulerPowNotMemRel_X_pow_iff
/-- info: 'TopComb.MassAssignments.eulerPowNotMemRel_X_pow_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.eulerPowNotMemRel_X_pow_iff

#check TopComb.MassAssignments.EulerPowNotMemRel.of_dvd
/-- info: 'TopComb.MassAssignments.EulerPowNotMemRel.of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.EulerPowNotMemRel.of_dvd

#check TopComb.MassAssignments.EulerPowNotMemRel.of_map
/-- info: 'TopComb.MassAssignments.EulerPowNotMemRel.of_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.EulerPowNotMemRel.of_map

#check TopComb.MassAssignments.EulerPowNotMem.rel_of_map
/-- info: 'TopComb.MassAssignments.EulerPowNotMem.rel_of_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.EulerPowNotMem.rel_of_map

#check TopComb.MassAssignments.coeff_reduce
/-- info: 'TopComb.MassAssignments.coeff_reduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.coeff_reduce

#check TopComb.MassAssignments.reduce_eq_zero_iff
/-- info: 'TopComb.MassAssignments.reduce_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.reduce_eq_zero_iff

#check TopComb.MassAssignments.existsUnique_normalForm
/-- info: 'TopComb.MassAssignments.existsUnique_normalForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.existsUnique_normalForm

#check TopComb.MassAssignments.eulerPowNotMemRel_iff_coeff
/-- info: 'TopComb.MassAssignments.eulerPowNotMemRel_iff_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.eulerPowNotMemRel_iff_coeff

#check TopComb.MassAssignments.ker_eq_relIdeal
/-- info: 'TopComb.MassAssignments.ker_eq_relIdeal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.ker_eq_relIdeal

#check TopComb.MassAssignments.eulerPowNotMemRel_one_iff
/-- info: 'TopComb.MassAssignments.eulerPowNotMemRel_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.eulerPowNotMemRel_one_iff
