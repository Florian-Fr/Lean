import TopComb.HobbyRice.Theorem

/-! # Axiom audit of the library: the Hobby–Rice theorem

Prints the Hobby–Rice theorem in its signed-partition, monotone-counter and sign-function forms
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`
(in particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/HobbyRice.lean`.
The file imports only the module of the results it checks, not the root `TopComb`.

From the formalization of arXiv:1906.04417 (`papers/1906.04417`), Theorem 1.1. -/

-- Signed-partition form, from Borsuk–Ulam (HobbyRice/Cuts.lean).
#check TopComb.exists_signed_integral_partition

/-- info: 'TopComb.exists_signed_integral_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_signed_integral_partition

-- A global monotone counter bounded by n (HobbyRice/Theorem.lean).
#check TopComb.hobby_rice_counter

/-- info: 'TopComb.hobby_rice_counter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hobby_rice_counter

-- The monotone-counter form on [0,1] (HobbyRice/Theorem.lean).
#check TopComb.hobby_rice

/-- info: 'TopComb.hobby_rice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hobby_rice

-- A measurable ±1 function with at most n sign changes (HobbyRice/Theorem.lean).
#check TopComb.hobby_rice_sign

/-- info: 'TopComb.hobby_rice_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hobby_rice_sign
