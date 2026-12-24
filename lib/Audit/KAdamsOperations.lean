module

import TopComb.KTheory.AdamsOperations.EvenSpheres

/-! # Axiom audit of the library: Adams operations in complex K-theory

Prints the principal results on the operations `ψᵖ : K(X) → K(X)`, `p` prime, constructed by cyclic
powers, and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/KAdamsOperations.lean`. -/

#check @TopComb.KTheory.isotypic_eq_sum
/-- info: 'TopComb.KTheory.isotypic_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.isotypic_eq_sum

#check @TopComb.KTheory.exists_phase
/-- info: 'TopComb.KTheory.exists_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_phase

#check @TopComb.KTheory.IsProjFamily.exists_proj
/-- info: 'TopComb.KTheory.IsProjFamily.exists_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.IsProjFamily.exists_proj

#check @TopComb.KTheory.familyClass_eq_of_isometry
/-- info: 'TopComb.KTheory.familyClass_eq_of_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.familyClass_eq_of_isometry

#check @TopComb.KTheory.familyClass_sum
/-- info: 'TopComb.KTheory.familyClass_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.familyClass_sum

#check @TopComb.KTheory.familyClass_kronecker
/-- info: 'TopComb.KTheory.familyClass_kronecker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.familyClass_kronecker

#check @TopComb.KTheory.pull_familyClass
/-- info: 'TopComb.KTheory.pull_familyClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pull_familyClass

#check @TopComb.KTheory.familyClass_tmul_eq_sum
/-- info: 'TopComb.KTheory.familyClass_tmul_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.familyClass_tmul_eq_sum

#check @TopComb.KTheory.cyclicClass_eq_of_mvnEquiv
/-- info: 'TopComb.KTheory.cyclicClass_eq_of_mvnEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cyclicClass_eq_of_mvnEquiv

#check @TopComb.KTheory.cyclicClass_eq_one
/-- info: 'TopComb.KTheory.cyclicClass_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cyclicClass_eq_one

#check @TopComb.KTheory.exists_familyClass_cyclicSum
/-- info: 'TopComb.KTheory.exists_familyClass_cyclicSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_familyClass_cyclicSum

#check @TopComb.KTheory.exists_cyclicClass_add
/-- info: 'TopComb.KTheory.exists_cyclicClass_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_cyclicClass_add

#check @TopComb.KTheory.cyclicClass_kronecker
/-- info: 'TopComb.KTheory.cyclicClass_kronecker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cyclicClass_kronecker

#check @TopComb.KTheory.psiClass_add
/-- info: 'TopComb.KTheory.psiClass_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.psiClass_add

#check @TopComb.KTheory.psiClass_kronecker
/-- info: 'TopComb.KTheory.psiClass_kronecker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.psiClass_kronecker

#check @TopComb.KTheory.psiClass_eq_pow_of_line
/-- info: 'TopComb.KTheory.psiClass_eq_pow_of_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.psiClass_eq_pow_of_line

#check @TopComb.KTheory.adamsPsi
/-- info: 'TopComb.KTheory.adamsPsi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.adamsPsi

#check @TopComb.KTheory.adamsPsi_toK
/-- info: 'TopComb.KTheory.adamsPsi_toK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.adamsPsi_toK

#check @TopComb.KTheory.adamsPsi_familyClass
/-- info: 'TopComb.KTheory.adamsPsi_familyClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.adamsPsi_familyClass

#check @TopComb.KTheory.adamsPsi_familyClass_eq_pow
/-- info: 'TopComb.KTheory.adamsPsi_familyClass_eq_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.adamsPsi_familyClass_eq_pow

#check @TopComb.KTheory.pull_adamsPsi
/-- info: 'TopComb.KTheory.pull_adamsPsi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pull_adamsPsi

#check @TopComb.KTheory.exists_adamsPsi_sub_pow_eq
/-- info: 'TopComb.KTheory.exists_adamsPsi_sub_pow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_adamsPsi_sub_pow_eq

#check @TopComb.KTheory.adamsPsi_comm
/-- info: 'TopComb.KTheory.adamsPsi_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.adamsPsi_comm

#check @TopComb.KTheory.nonempty_onePoint_homeomorph_cp
/-- info: 'TopComb.KTheory.nonempty_onePoint_homeomorph_cp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.nonempty_onePoint_homeomorph_cp

#check @TopComb.KTheory.adamsPsi_eq_of_rankAt_cp
/-- info: 'TopComb.KTheory.adamsPsi_eq_of_rankAt_cp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.adamsPsi_eq_of_rankAt_cp

#check @TopComb.KTheory.adamsPsi_eq_of_finrank_one
/-- info: 'TopComb.KTheory.adamsPsi_eq_of_finrank_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.adamsPsi_eq_of_finrank_one

#check @TopComb.KTheory.adamsPsi_sphereBottK
/-- info: 'TopComb.KTheory.adamsPsi_sphereBottK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.adamsPsi_sphereBottK
