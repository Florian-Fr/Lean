import TopComb.Tverberg.HellCounting

/-! # Axiom audit of Hell's prime-power Tverberg counting theorem -/

#check @TopComb.HellCounting.many_covering_tverberg_partitions

/--
info: 'TopComb.HellCounting.many_covering_tverberg_partitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HellCounting.many_covering_tverberg_partitions

#check @TopComb.HellCounting.many_tverberg_partitions

/--
info: 'TopComb.HellCounting.many_tverberg_partitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HellCounting.many_tverberg_partitions
