import TopComb.Tverberg.AlmostEmbedding
import TopComb.Tverberg.JoinPower
import TopComb.Tverberg.Tverberg

/-! # Axiom audit: Tverberg

Axiom audit of the topological Tverberg theorem for prime powers, the `r`-fold van Kampen–Flores
theorem, the constraint lemma, and join powers of almost embeddings
(`TopComb/Tverberg/`), from the MWPos program. It imports only the modules it
checks. For each main result (7 here), a `#guard_msgs` check that its axioms are only `propext`,
`Classical.choice` and `Quot.sound`. Run by `scripts/verify.sh` as `lake env lean
-DwarningAsError=true Audit/Tverberg.lean`. -/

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

-- The combinatorial core of Sk16 Lemma 4.2 (van Kampen and Conway–Gordon–Sachs numbers).
