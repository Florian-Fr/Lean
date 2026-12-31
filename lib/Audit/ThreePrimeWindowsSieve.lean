import TopComb.NumberTheory.ThreePrimeWindows.FourierUniform

/-! Public statements of the enveloping sieve for one linear form (NT2: divisor bound, Selberg
weights, the exact Fourier expansion of Green–Tao Proposition 7.1) and of its Fourier uniformity
(NT3: major arcs, minor arcs with Vinogradov's lemma), with their transitive axioms. -/

#check TopComb.NumberTheory.ThreePrimeWindows.card_divisors_le_rpow
/--
info: 'TopComb.NumberTheory.ThreePrimeWindows.card_divisors_le_rpow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumberTheory.ThreePrimeWindows.card_divisors_le_rpow

#check TopComb.NumberTheory.ThreePrimeWindows.one_le_sieveG
/--
info: 'TopComb.NumberTheory.ThreePrimeWindows.one_le_sieveG' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumberTheory.ThreePrimeWindows.one_le_sieveG

#check TopComb.NumberTheory.ThreePrimeWindows.sieveLambda_one
/--
info: 'TopComb.NumberTheory.ThreePrimeWindows.sieveLambda_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumberTheory.ThreePrimeWindows.sieveLambda_one

#check TopComb.NumberTheory.ThreePrimeWindows.abs_sieveLambda_le_one
/--
info: 'TopComb.NumberTheory.ThreePrimeWindows.abs_sieveLambda_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumberTheory.ThreePrimeWindows.abs_sieveLambda_le_one

#check TopComb.NumberTheory.ThreePrimeWindows.sieveWeight_nonneg
/--
info: 'TopComb.NumberTheory.ThreePrimeWindows.sieveWeight_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumberTheory.ThreePrimeWindows.sieveWeight_nonneg

#check TopComb.NumberTheory.ThreePrimeWindows.sieveWeight_of_prime
/--
info: 'TopComb.NumberTheory.ThreePrimeWindows.sieveWeight_of_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumberTheory.ThreePrimeWindows.sieveWeight_of_prime

#check TopComb.NumberTheory.ThreePrimeWindows.primeWeight_le_sieveWeight
/--
info: 'TopComb.NumberTheory.ThreePrimeWindows.primeWeight_le_sieveWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumberTheory.ThreePrimeWindows.primeWeight_le_sieveWeight

#check TopComb.NumberTheory.ThreePrimeWindows.sieveWeight_eq_sum_lcm
/--
info: 'TopComb.NumberTheory.ThreePrimeWindows.sieveWeight_eq_sum_lcm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumberTheory.ThreePrimeWindows.sieveWeight_eq_sum_lcm

#check TopComb.NumberTheory.ThreePrimeWindows.sieveWeight_le
/--
info: 'TopComb.NumberTheory.ThreePrimeWindows.sieveWeight_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumberTheory.ThreePrimeWindows.sieveWeight_le

#check TopComb.NumberTheory.ThreePrimeWindows.sieveWeight_fourier
/--
info: 'TopComb.NumberTheory.ThreePrimeWindows.sieveWeight_fourier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumberTheory.ThreePrimeWindows.sieveWeight_fourier

#check TopComb.NumberTheory.ThreePrimeWindows.sieveG_ge_log
/--
info: 'TopComb.NumberTheory.ThreePrimeWindows.sieveG_ge_log' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumberTheory.ThreePrimeWindows.sieveG_ge_log

#check TopComb.NumberTheory.ThreePrimeWindows.sieveG_le_log
/--
info: 'TopComb.NumberTheory.ThreePrimeWindows.sieveG_le_log' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumberTheory.ThreePrimeWindows.sieveG_le_log

#check TopComb.NumberTheory.ThreePrimeWindows.vinogradov_sum_le
/--
info: 'TopComb.NumberTheory.ThreePrimeWindows.vinogradov_sum_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumberTheory.ThreePrimeWindows.vinogradov_sum_le

#check TopComb.NumberTheory.ThreePrimeWindows.norm_expSum_sub_le_major
/--
info: 'TopComb.NumberTheory.ThreePrimeWindows.norm_expSum_sub_le_major' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumberTheory.ThreePrimeWindows.norm_expSum_sub_le_major

#check TopComb.NumberTheory.ThreePrimeWindows.norm_expSum_le_minor
/--
info: 'TopComb.NumberTheory.ThreePrimeWindows.norm_expSum_le_minor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumberTheory.ThreePrimeWindows.norm_expSum_le_minor

#check TopComb.NumberTheory.ThreePrimeWindows.sieveWeight_fourier_uniform
/--
info: 'TopComb.NumberTheory.ThreePrimeWindows.sieveWeight_fourier_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumberTheory.ThreePrimeWindows.sieveWeight_fourier_uniform
