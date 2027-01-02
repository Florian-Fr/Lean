module

import TopComb.Combinatorics.SkewHammingPairs

/-! Guards the set-pair theorems for the Hamming distance. -/

open TopComb Finset

set_option pp.funBinderTypes true in
/--
info: TopComb.card_le_two_pow_of_skew_hammingDist.{u_1} {A : Type u_1} [DecidableEq A] {n m t :
    ℕ} (a b : Fin m → Fin n → A)
  (h : ∀ (i : Fin m), t + 1 ≤ hammingDist (a i) (b i)) (h' : ∀ (i j : Fin m), i < j → hammingDist
    (a i) (b j) ≤ t) :
  m ≤ 2 ^ (t + 1)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.card_le_two_pow_of_skew_hammingDist

/--
info: 'TopComb.card_le_two_pow_of_skew_hammingDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_two_pow_of_skew_hammingDist

set_option pp.funBinderTypes true in
/--
info: TopComb.card_le_two_pow_of_hammingDist.{u_1} {A : Type u_1} [DecidableEq A] {n m t : ℕ} (a
    b : Fin m → Fin n → A)
  (h : ∀ (i : Fin m), t + 1 ≤ hammingDist (a i) (b i)) (h' : ∀ (i j : Fin m), i ≠ j → hammingDist
    (a i) (b j) ≤ t) :
  m ≤ 2 ^ (t + 1)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.card_le_two_pow_of_hammingDist

/--
info: 'TopComb.card_le_two_pow_of_hammingDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_two_pow_of_hammingDist
