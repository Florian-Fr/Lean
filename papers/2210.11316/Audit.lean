module

import RandomInvolution

/-!
# Statement and axiom audit for arXiv:2210.11316

Prints the statement of every result of the package and checks that each depends only on the axioms
`propext`, `Classical.choice` and `Quot.sound`.
-/

#check RandomInvolution.faces_sepData
/-- info: 'RandomInvolution.faces_sepData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RandomInvolution.faces_sepData

#check RandomInvolution.lemma_10
/-- info: 'RandomInvolution.lemma_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RandomInvolution.lemma_10

#check RandomInvolution.theorem_11
/-- info: 'RandomInvolution.theorem_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RandomInvolution.theorem_11

#check RandomInvolution.theorem_11_cover
/-- info: 'RandomInvolution.theorem_11_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RandomInvolution.theorem_11_cover

#check RandomInvolution.proj_eq_iff
/-- info: 'RandomInvolution.proj_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RandomInvolution.proj_eq_iff

#check RandomInvolution.pi_one_Z_of_simplyConnected
/-- info: 'RandomInvolution.pi_one_Z_of_simplyConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RandomInvolution.pi_one_Z_of_simplyConnected

#check RandomInvolution.homotopyGroup_Z_equiv
/-- info: 'RandomInvolution.homotopyGroup_Z_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RandomInvolution.homotopyGroup_Z_equiv

#check RandomInvolution.theorem_3_of_isNConnected
/-- info: 'RandomInvolution.theorem_3_of_isNConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RandomInvolution.theorem_3_of_isNConnected

#check RandomInvolution.corollary_5_of_isNConnected
/-- info: 'RandomInvolution.corollary_5_of_isNConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RandomInvolution.corollary_5_of_isNConnected

#check RandomInvolution.lemma_27
/-- info: 'RandomInvolution.lemma_27' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RandomInvolution.lemma_27

#check RandomInvolution.lemma_27_example
/-- info: 'RandomInvolution.lemma_27_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RandomInvolution.lemma_27_example

#check RandomInvolution.collapsesTo_deleteAll
/-- info: 'RandomInvolution.collapsesTo_deleteAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RandomInvolution.collapsesTo_deleteAll
