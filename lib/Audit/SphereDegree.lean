import TopComb.Index.SphereDegree

/-! # Axiom audit of the library: homological degrees on products of spheres

Prints the orientability of spheres and of products of spheres, the null-homotopy of the inclusion
of the products of equators and the vanishing of the degree of its composites (arXiv:1502.02975,
Lemma 5.2), and the dimension of the test space `U_k^{⊕j}`, and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run
with `lake env lean -DwarningAsError=true Audit/SphereDegree.lean`. The file imports only the
module of the results it checks, not the root `TopComb`. -/

-- Products of simply connected spaces are simply connected (Index/SphereDegree.lean).
#check TopComb.SphereDegree.simplyConnectedSpace_pi

/-- info: 'TopComb.SphereDegree.simplyConnectedSpace_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereDegree.simplyConnectedSpace_pi

-- `(Sⁿ)ᵏ` is orientable for `n ≥ 2`.
#check TopComb.SphereDegree.nonempty_orientation_spherePow

/-- info: 'TopComb.SphereDegree.nonempty_orientation_spherePow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereDegree.nonempty_orientation_spherePow

-- Unit spheres of inner product spaces of dimension at least three are orientable.
#check TopComb.SphereDegree.nonempty_orientation_sphere

/-- info: 'TopComb.SphereDegree.nonempty_orientation_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereDegree.nonempty_orientation_sphere

-- A map homotopic to a constant has degree zero.
#check TopComb.SphereDegree.degree_eq_zero_of_homotopic_const

/-- info: 'TopComb.SphereDegree.degree_eq_zero_of_homotopic_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereDegree.degree_eq_zero_of_homotopic_const

-- The inclusion of the products of equators is homotopic to a constant.
#check TopComb.SphereDegree.equatorPow_homotopic_const

/-- info: 'TopComb.SphereDegree.equatorPow_homotopic_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereDegree.equatorPow_homotopic_const

-- Restrictions to the products of equators have degree zero (Lemma 5.2 of arXiv:1502.02975).
#check TopComb.SphereDegree.degree_comp_equatorPow_eq_zero

/-- info: 'TopComb.SphereDegree.degree_comp_equatorPow_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereDegree.degree_comp_equatorPow_eq_zero

-- `dim U_k^{⊕j} = (2^k − 1) j`, and the test sphere is orientable.
#check TopComb.SphereDegree.finrank_testSpace

/-- info: 'TopComb.SphereDegree.finrank_testSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereDegree.finrank_testSpace

#check TopComb.SphereDegree.nonempty_orientation_testSphere

/-- info: 'TopComb.SphereDegree.nonempty_orientation_testSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereDegree.nonempty_orientation_testSphere
