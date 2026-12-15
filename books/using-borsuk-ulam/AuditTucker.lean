module

import UsingBorsukUlam.Tucker

/-! The statements of Section 2.3 (Tucker's lemma) in `UsingBorsukUlam/Tucker.lean`: each
`#print axioms` is guarded to list only Lean's three standard axioms. -/

#check UsingBorsukUlam.theorem_2_3_1
/--
info: 'UsingBorsukUlam.theorem_2_3_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UsingBorsukUlam.theorem_2_3_1

#check UsingBorsukUlam.theorem_2_3_2
/--
info: 'UsingBorsukUlam.theorem_2_3_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UsingBorsukUlam.theorem_2_3_2
