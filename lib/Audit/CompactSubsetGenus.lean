module

import TopComb.Index.CompactSubsetGenus

/-! Compact invariant subsets of large genus: each `#print axioms` is guarded to list only Lean's
three standard axioms. -/

#check @TopComb.PrincipalGenus.exists_isCompact_lt_genus
/-- info: 'TopComb.PrincipalGenus.exists_isCompact_lt_genus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalGenus.exists_isCompact_lt_genus

#check @TopComb.PrincipalGenus.exists_isCompact_lt_genus_of_sphere
/-- info: 'TopComb.PrincipalGenus.exists_isCompact_lt_genus_of_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalGenus.exists_isCompact_lt_genus_of_sphere
