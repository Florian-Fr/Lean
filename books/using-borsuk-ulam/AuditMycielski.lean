module

import UsingBorsukUlam.Mycielski

/-! The statement of Section 5.9 on generalized Mycielski graphs (Theorem 5.9.6) in
`UsingBorsukUlam/Mycielski.lean`: the `#print axioms` is guarded to list only Lean's three standard
axioms. -/

#check UsingBorsukUlam.theorem_5_9_6
/--
info: 'UsingBorsukUlam.theorem_5_9_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UsingBorsukUlam.theorem_5_9_6
