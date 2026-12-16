module

import UsingBorsukUlam.BierSphere

/-! The statement of Theorem 5.6.2 (the Bier spheres are spheres) in
`UsingBorsukUlam/BierSphere.lean`: its `#print axioms` is guarded to list only Lean's three
standard axioms. -/

#check UsingBorsukUlam.theorem_5_6_2
/--
info: 'UsingBorsukUlam.theorem_5_6_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UsingBorsukUlam.theorem_5_6_2
