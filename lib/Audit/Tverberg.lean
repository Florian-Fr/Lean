import TopComb.Tverberg.AlmostEmbedding
import TopComb.Tverberg.JoinPower
import TopComb.Tverberg.LinearRadon
import TopComb.Tverberg.MultiRadon
import TopComb.Tverberg.MultiRadonDihedral
import TopComb.Tverberg.Tverberg

/-! # Axiom audit: Tverberg

Axiom audit of the topological Tverberg theorem for prime powers, the `r`-fold van Kampen–Flores
theorem, the constraint lemma, and join powers of almost embeddings
(`TopComb/Tverberg/`), from the MWPos program, and of several Radon pairs avoiding a
family (`TopComb/Tverberg/MultiRadon.lean`, `TopComb/Tverberg/MultiRadonDihedral.lean`,
arXiv:2210.15423).
It imports only the modules it checks. For each main result (16 here), a `#guard_msgs` check that
its axioms are only `propext`, `Classical.choice` and `Quot.sound`. Run by `scripts/verify.sh` as
`lake env lean -DwarningAsError=true Audit/Tverberg.lean`. -/

-- Results from related papers.

-- The constraint lemma (Gromov; Blagojević–Frick–Ziegler).
#check TopComb.constraint_lemma

/-- info: 'TopComb.constraint_lemma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.constraint_lemma

-- Lovász join step for almost r-embeddings.
#check TopComb.exists_isAlmostEmb_succ

/-- info: 'TopComb.exists_isAlmostEmb_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_isAlmostEmb_succ

-- Topological Tverberg theorem for prime powers, classical form (BSS81, Özaydin, Volovikov).
#check TopComb.topological_tverberg

/-- info: 'TopComb.topological_tverberg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.topological_tverberg

-- r-fold van Kampen–Flores theorem for prime powers.
#check TopComb.van_kampen_flores

/-- info: 'TopComb.van_kampen_flores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.van_kampen_flores

-- K₅ is not planar.
#check TopComb.k5_not_planar

/-- info: 'TopComb.k5_not_planar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.k5_not_planar

-- Joins and join powers of almost r-embeddings (BFZ, arXiv:1510.07984, Lemma 5.2; Sk16 Rmk 1.5 (c)).

#check TopComb.exists_isAlmostEmb_join

/-- info: 'TopComb.exists_isAlmostEmb_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_isAlmostEmb_join

#check TopComb.exists_isAlmostEmb_joinPower

/-- info: 'TopComb.exists_isAlmostEmb_joinPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_isAlmostEmb_joinPower

-- The linear Radon pair of d + 2 points in general position in ℝ^d is unique (Sk16 §4, TR_d⁺, linear case).
#check TopComb.linear_radon_unique

/-- info: 'TopComb.linear_radon_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.linear_radon_unique

-- Several Radon pairs avoiding a family (arXiv:2210.15423, Theorem 4.1).
#check TopComb.exists_radonPairs_of_admissibleOdd

/-- info: 'TopComb.exists_radonPairs_of_admissibleOdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_radonPairs_of_admissibleOdd

-- The test map in lemmas, and two Radon pairs avoiding a family by the dihedral index
-- (arXiv:2210.15423, Theorems 5.1 and 6.1).
#check TopComb.radonPairs_of_zero

/-- info: 'TopComb.radonPairs_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.radonPairs_of_zero

#check TopComb.familyMap_update_neg

/-- info: 'TopComb.familyMap_update_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.familyMap_update_neg

#check TopComb.familyMap_comp_perm

/-- info: 'TopComb.familyMap_comp_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.familyMap_comp_perm

#check TopComb.walsh11_familyMap_nonneg

/-- info: 'TopComb.walsh11_familyMap_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.walsh11_familyMap_nonneg

#check TopComb.exists_two_radonPairs_of_exists_zero

/-- info: 'TopComb.exists_two_radonPairs_of_exists_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_two_radonPairs_of_exists_zero

#check TopComb.exists_two_radonPairs_two_pow

/-- info: 'TopComb.exists_two_radonPairs_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_two_radonPairs_two_pow

#check TopComb.exists_two_radonPairs_dihedral

/-- info: 'TopComb.exists_two_radonPairs_dihedral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_two_radonPairs_dihedral
