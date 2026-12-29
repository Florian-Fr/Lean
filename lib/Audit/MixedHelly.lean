import TopComb.MixedHelly.Grid
import TopComb.MixedHelly.Optimization
import TopComb.MixedHelly.Planar
import TopComb.MixedHelly.Transversal

/-! # Transversal numbers over subsets of linear spaces, arXiv:1002.0948 -/

#check TopComb.MixedHelly.helly_real_left
#check TopComb.MixedHelly.helly_integer_right
#check TopComb.MixedHelly.helly_lattice
#check TopComb.MixedHelly.helly_mixed
#check TopComb.MixedHelly.helly_iff_certificates
#check TopComb.MixedHelly.helly_iff_opt
#check TopComb.MixedHelly.fractional
#check TopComb.MixedHelly.fractional_mixed
#check TopComb.MixedHelly.piercing
#check TopComb.MixedHelly.colored
#check TopComb.MixedHelly.radon_integer_right
#check TopComb.MixedHelly.radon_le
#check TopComb.MixedHelly.radon_mixed
#check TopComb.MixedHelly.planar

/-- info: 'TopComb.MixedHelly.helly_real_left' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MixedHelly.helly_real_left

/-- info: 'TopComb.MixedHelly.helly_integer_right' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MixedHelly.helly_integer_right

/-- info: 'TopComb.MixedHelly.helly_lattice' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MixedHelly.helly_lattice

/-- info: 'TopComb.MixedHelly.helly_mixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MixedHelly.helly_mixed

/-- info: 'TopComb.MixedHelly.helly_iff_certificates' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MixedHelly.helly_iff_certificates

/-- info: 'TopComb.MixedHelly.helly_iff_opt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MixedHelly.helly_iff_opt

/-- info: 'TopComb.MixedHelly.fractional' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MixedHelly.fractional

/-- info: 'TopComb.MixedHelly.fractional_mixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MixedHelly.fractional_mixed

/-- info: 'TopComb.MixedHelly.piercing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MixedHelly.piercing

/-- info: 'TopComb.MixedHelly.colored' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MixedHelly.colored

/-- info: 'TopComb.MixedHelly.radon_integer_right' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MixedHelly.radon_integer_right

/-- info: 'TopComb.MixedHelly.radon_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MixedHelly.radon_le

/-- info: 'TopComb.MixedHelly.radon_mixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MixedHelly.radon_mixed

/-- info: 'TopComb.MixedHelly.planar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MixedHelly.planar
