import TopComb.Homotopy.Backport.Cylinder
import TopComb.Index.EquivHopf.Spheres
import TopComb.MassPartition.WkDegree

/-! # Axiom audit of the library: the theorem of Kushkuley and Balanov for products of spheres

Prints the counting of local indices along free orbits, the degree difference as a local degree
on the cylinder, the equivariant regular approximation on `(S^m)^k × ℝ`, the congruence
`deg φ ≡ deg ψ mod |G|` for products of spheres (Theorem 5.3 of arXiv:1502.02975 for `(S^m)^k`
and linear actions) and its `W_k` case, and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/EquivHopf.lean`. The file imports only the modules of
the results it checks, not the root `TopComb`. -/

-- The connecting morphism of the cylinder pair `(X × I, X × ∂I)` is `ι₁ − ι₀` (Tau Ceti).
#check TopComb.CylinderPair.singularHomologyδ_cylinderBoundaryPair

/-- info: 'TopComb.CylinderPair.singularHomologyδ_cylinderBoundaryPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderPair.singularHomologyδ_cylinderBoundaryPair

-- `|G|` divides the local degree of an equivariant map with finitely many zeros, all free.
#check TopComb.EquivHopf.card_dvd_localDegree

/-- info: 'TopComb.EquivHopf.card_dvd_localDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.card_dvd_localDegree

-- The local degree of `(1 − t) φ + t ψ` on `M × (0, 1)` is `±(deg ψ − deg φ)`.
#check TopComb.EquivHopf.localDegree_cylMap_eq

/-- info: 'TopComb.EquivHopf.localDegree_cylMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.localDegree_cylMap_eq

-- The local degree formula for a cylinder map with prescribed unit endpoints.
#check TopComb.EquivHopf.localDegree_cylinder_eq

/-- info: 'TopComb.EquivHopf.localDegree_cylinder_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.localDegree_cylinder_eq

-- At a regular point of `Z`, the derivative of the thickened map is an isomorphism.
#check TopComb.EquivHopf.isRegZ_of_isRegPt

/-- info: 'TopComb.EquivHopf.isRegZ_of_isRegPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.isRegZ_of_isRegPt

-- Zeros at regular zero points are isolated in `Z = (S^m)^k × ℝ`.
#check TopComb.EquivHopf.eventually_ne_of_isRegZ

/-- info: 'TopComb.EquivHopf.eventually_ne_of_isRegZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.eventually_ne_of_isRegZ

-- One equivariant perturbation step on a free ball (Morse–Sard).
#check TopComb.EquivHopf.SphAct.exists_step

/-- info: 'TopComb.EquivHopf.SphAct.exists_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.SphAct.exists_step

-- Equivariant regular approximation: smooth equivariant maps with regular zeros on a compact
-- free set.
#check TopComb.EquivHopf.SphAct.exists_regular_approx

/-- info: 'TopComb.EquivHopf.SphAct.exists_regular_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.SphAct.exists_regular_approx

-- Kushkuley–Balanov for `(S^m)^k`, `m ≥ 2`, linear isometric actions: `|G| ∣ deg φ − deg ψ`.
#check TopComb.EquivHopf.card_dvd_degree_sub

/-- info: 'TopComb.EquivHopf.card_dvd_degree_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.card_dvd_degree_sub

-- Kushkuley–Balanov with an equivariant homotopy avoiding zero at non-free points.
#check TopComb.EquivHopf.card_dvd_degree_sub_of_homotopy

/-- info: 'TopComb.EquivHopf.card_dvd_degree_sub_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivHopf.card_dvd_degree_sub_of_homotopy

-- `|W_k| = 2^k k!`.
#check TopComb.MassPartition.card_wk

/-- info: 'TopComb.MassPartition.card_wk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.card_wk

-- A point of `(S^n)^k` with a nontrivial stabilizer is not free.
#check TopComb.MassPartition.not_mem_freeConfig_of_wkAct_eq

/-- info: 'TopComb.MassPartition.not_mem_freeConfig_of_wkAct_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.not_mem_freeConfig_of_wkAct_eq

-- Degrees of `W_k`-maps `(S^n)^k → S(U_k^{⊕j})` agree modulo `2^k k!` when they are never
-- antipodal off `Z_{n,k}`.
#check TopComb.MassPartition.card_wk_dvd_degree_sub

/-- info: 'TopComb.MassPartition.card_wk_dvd_degree_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.card_wk_dvd_degree_sub
