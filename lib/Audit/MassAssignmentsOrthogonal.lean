module

import TopComb.MassAssignments.OrthogonalPartitions

/-! # Axiom audit of the library: equipartitions by pairwise orthogonal hyperplanes

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/MassAssignmentsOrthogonal.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`.

Theorem 2.15, Proposition 2.16 and Corollaries 2.17 and 2.18 of P. V. M. Blagojević, M. C. Crabb,
*Many partitions of mass assignments*, Doc. Math. 30 (2025), 41–104 (numbers of
arXiv:2303.01085v2). -/

#check @TopComb.MassAssignments.completeSum
#check @TopComb.MassAssignments.orthRel
#check @TopComb.MassAssignments.orthIdeal
#check @TopComb.MassAssignments.orthIdeal'
#check @TopComb.MassAssignments.bundleOrthIdeal
#check @TopComb.MassAssignments.OrthLines
#check @TopComb.MassAssignments.OrthPowNotMem
#check @TopComb.MassAssignments.omega

-- `ω₂(8) = 3`, `ω₃(8) = 1`, `ω₄(8) = 0`, and four functions on the sphere of a space of dimension 9
example : TopComb.MassAssignments.omega 2 8 = 3 :=
  TopComb.MassAssignments.omega_two_pow (k := 2) (by decide) 2

example : TopComb.MassAssignments.omega 3 8 = 1 :=
  TopComb.MassAssignments.omega_two_pow (k := 3) (by decide) 1

example : TopComb.MassAssignments.omega 4 8 = 0 :=
  TopComb.MassAssignments.omega_two_pow (k := 4) (by decide) 0

example : 4 ≤ TopComb.MassAssignments.omega 2 9 :=
  TopComb.MassAssignments.two_pow_add_sub_one_le_omega (by decide) (t := 2) (r := 1) (by decide)
    (by decide)

#check TopComb.MassAssignments.orthIdeal_eq_orthIdeal'
/-- info: 'TopComb.MassAssignments.orthIdeal_eq_orthIdeal'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.orthIdeal_eq_orthIdeal'

#check TopComb.MassAssignments.eulerForm_pow_notMem_orthIdeal
/-- info: 'TopComb.MassAssignments.eulerForm_pow_notMem_orthIdeal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.eulerForm_pow_notMem_orthIdeal

#check TopComb.MassAssignments.mem_span_of_map_mem
/-- info: 'TopComb.MassAssignments.mem_span_of_map_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.mem_span_of_map_mem

#check TopComb.MassAssignments.completeIdeal_eq
/-- info: 'TopComb.MassAssignments.completeIdeal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.completeIdeal_eq

#check TopComb.MassAssignments.isGreatest_omega
/-- info: 'TopComb.MassAssignments.isGreatest_omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.isGreatest_omega

#check TopComb.MassAssignments.iota_sub_one_le_omega
/-- info: 'TopComb.MassAssignments.iota_sub_one_le_omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.iota_sub_one_le_omega

#check TopComb.MassAssignments.two_pow_add_sub_one_le_omega
/-- info: 'TopComb.MassAssignments.two_pow_add_sub_one_le_omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.two_pow_add_sub_one_le_omega

#check TopComb.MassAssignments.nzProd_eq_det
/-- info: 'TopComb.MassAssignments.nzProd_eq_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.nzProd_eq_det

#check TopComb.MassAssignments.omega_two_pow
/-- info: 'TopComb.MassAssignments.omega_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.omega_two_pow

#check TopComb.MassAssignments.OrthLines.consHomeomorph
/-- info: 'TopComb.MassAssignments.OrthLines.consHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.OrthLines.consHomeomorph

#check TopComb.MassAssignments.OrthLines.evalHom_eq_zero_iff
/-- info: 'TopComb.MassAssignments.OrthLines.evalHom_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.OrthLines.evalHom_eq_zero_iff

#check TopComb.MassAssignments.OrthLines.evalHom_surjective
/-- info: 'TopComb.MassAssignments.OrthLines.evalHom_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.OrthLines.evalHom_surjective

#check TopComb.MassAssignments.OrthLines.quotientEquiv
/-- info: 'TopComb.MassAssignments.OrthLines.quotientEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.OrthLines.quotientEquiv

#check TopComb.MassAssignments.eulerForm_pow_notMem_bundleOrthIdeal
/-- info: 'TopComb.MassAssignments.eulerForm_pow_notMem_bundleOrthIdeal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.eulerForm_pow_notMem_bundleOrthIdeal

#check TopComb.MassAssignments.OrthPowNotMem.notMem_bundleOrthIdeal
/-- info: 'TopComb.MassAssignments.OrthPowNotMem.notMem_bundleOrthIdeal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.OrthPowNotMem.notMem_bundleOrthIdeal

#check TopComb.MassAssignments.exists_orthogonal_hyperplanes_of_notMem
/-- info: 'TopComb.MassAssignments.exists_orthogonal_hyperplanes_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_orthogonal_hyperplanes_of_notMem

#check TopComb.MassAssignments.exists_orthogonal_hyperplanes_self
/-- info: 'TopComb.MassAssignments.exists_orthogonal_hyperplanes_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_orthogonal_hyperplanes_self

#check TopComb.MassAssignments.exists_orthogonal_hyperplanes_of_le_omega
/-- info: 'TopComb.MassAssignments.exists_orthogonal_hyperplanes_of_le_omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_orthogonal_hyperplanes_of_le_omega

#check TopComb.MassAssignments.exists_orthogonal_hyperplanes
/-- info: 'TopComb.MassAssignments.exists_orthogonal_hyperplanes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_orthogonal_hyperplanes

#check TopComb.MassAssignments.exists_orthonormal_sphere
/-- info: 'TopComb.MassAssignments.exists_orthonormal_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_orthonormal_sphere

#check TopComb.MassAssignments.exists_orthonormal_sphere_two_pow_add
/-- info: 'TopComb.MassAssignments.exists_orthonormal_sphere_two_pow_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_orthonormal_sphere_two_pow_add

#check TopComb.MassAssignments.exists_subspace_orthogonal_hyperplanes
/-- info: 'TopComb.MassAssignments.exists_subspace_orthogonal_hyperplanes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_subspace_orthogonal_hyperplanes
