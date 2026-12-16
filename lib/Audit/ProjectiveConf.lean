import TopComb.ProjectiveConf.Flag
import TopComb.Cohomology.ThomLine
import TopComb.ProjectiveConf.Height

/-! # Axiom audit of the pairs of lines in `ℝⁿ⁺¹`

Prints the main results of `Cohomology/Flags/RealCut.lean`, `Cohomology/ThomLine.lean` and
`ProjectiveConf/`: the cut lemma for the orthogonal pairs of lines, the Thom isomorphism for real
line bundles, the circle bundle over the orthogonal pairs, and the heights of the circle bundle
`Ŝ` and of `Conf₂(ℝP^{2ᵏ})`. Checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`.
Run with `lake env lean -DwarningAsError=true Audit/ProjectiveConf.lean`. -/

-- A class vanishing on a subspace lifts to the relative cohomology of the pair.
#check TopComb.Height.lifts_of_pull_eq_zero

/-- info: 'TopComb.Height.lifts_of_pull_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.lifts_of_pull_eq_zero

-- Cup products vanishing on a cover by two open sets.
#check TopComb.Height.cup_eq_zero_of_cover

/-- info: 'TopComb.Height.cup_eq_zero_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.cup_eq_zero_of_cover

-- Real projective spaces are metrizable.
#check TopComb.ProjectiveConf.instMetrizableSpaceRP

/-- info: 'TopComb.ProjectiveConf.instMetrizableSpaceRP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveConf.instMetrizableSpaceRP

-- `aᵐ ≠ 0` on `ℝPⁿ` for `m ≤ n`.
#check TopComb.ProjectiveConf.mono_rpClass_ne_zero

/-- info: 'TopComb.ProjectiveConf.mono_rpClass_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveConf.mono_rpClass_ne_zero

-- `(x₁ + x₂)^{2n−1} ≠ 0` on `ℝPⁿ × ℝPⁿ` for `n = 2ᵏ`.
#check TopComb.ProjectiveConf.mono_xClass_ne_zero

/-- info: 'TopComb.ProjectiveConf.mono_xClass_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveConf.mono_xClass_ne_zero

-- The distinct pairs of lines retract onto the orthogonal pairs up to homotopy.
#check TopComb.ProjectiveConf.homotopic_retract

/-- info: 'TopComb.ProjectiveConf.homotopic_retract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveConf.homotopic_retract

-- `x₁ + x₂` vanishes on the non-orthogonal pairs.
#check TopComb.ProjectiveConf.pull_xClass_eq_zero

/-- info: 'TopComb.ProjectiveConf.pull_xClass_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveConf.pull_xClass_eq_zero

-- The cut lemma: `(x₁ + x₂)^{2n−2} ≠ 0` on the orthogonal pairs for `n = 2ᵏ`.
#check TopComb.ProjectiveConf.power_ne_zero_fl

/-- info: 'TopComb.ProjectiveConf.power_ne_zero_fl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveConf.power_ne_zero_fl

-- The Thom isomorphism for a product line bundle.
#check TopComb.ThomLine.bijective_pullbackCup_prodThomPair

/-- info: 'TopComb.ThomLine.bijective_pullbackCup_prodThomPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ThomLine.bijective_pullbackCup_prodThomPair

-- The Thom isomorphism for real line bundles over a finitely trivialized base.
#check TopComb.ThomLine.bijective_thomMap_of_biUnion_eq_univ

/-- info: 'TopComb.ThomLine.bijective_thomMap_of_biUnion_eq_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ThomLine.bijective_thomMap_of_biUnion_eq_univ

-- The Thom isomorphism for real line bundles over a compact base.
#check TopComb.ThomLine.bijective_thomMap

/-- info: 'TopComb.ThomLine.bijective_thomMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ThomLine.bijective_thomMap

-- The circle bundle over the orthogonal pairs is a principal cover of the projective bundle.
#check TopComb.ProjectiveConf.isQuotientCoveringMap_circleQuot

/-- info: 'TopComb.ProjectiveConf.isQuotientCoveringMap_circleQuot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveConf.isQuotientCoveringMap_circleQuot

-- `t` vanishes on `{α ≠ 0}`.
#check TopComb.ProjectiveConf.pull_tClass_UQ

/-- info: 'TopComb.ProjectiveConf.pull_tClass_UQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveConf.pull_tClass_UQ

-- `t + π^*(x₁ + x₂)` vanishes on `{X ≠ 0}`.
#check TopComb.ProjectiveConf.pull_tClass_add_VQ

/-- info: 'TopComb.ProjectiveConf.pull_tClass_add_VQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveConf.pull_tClass_add_VQ

-- `t^{m+1} = π^* x^m ⌣ t`.
#check TopComb.ProjectiveConf.mono_tClass_succ

/-- info: 'TopComb.ProjectiveConf.mono_tClass_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveConf.mono_tClass_succ

-- The cohomology of `{α ≠ 0}` comes from the projective bundle.
#check TopComb.ProjectiveConf.exists_pull_UQ

/-- info: 'TopComb.ProjectiveConf.exists_pull_UQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveConf.exists_pull_UQ

-- `π^* xᵈ ⌣ t ≠ 0` when `xᵈ ≠ 0`, `d ≥ 1` (the Thom isomorphism of `ℓ₁ ⊗ ℓ₂`).
#check TopComb.ProjectiveConf.cup_tClass_ne_zero

/-- info: 'TopComb.ProjectiveConf.cup_tClass_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveConf.cup_tClass_ne_zero

-- `ht Ŝ ≥ 2n − 1` for `n = 2ᵏ`, `k ≥ 1`.
#check TopComb.ProjectiveConf.heightGE_circleBundle

/-- info: 'TopComb.ProjectiveConf.heightGE_circleBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveConf.heightGE_circleBundle

-- The eigenline map takes the involution to the exchange of the two lines.
#check TopComb.ProjectiveConf.toConf_neg

/-- info: 'TopComb.ProjectiveConf.toConf_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveConf.toConf_neg

-- `ht Conf₂(ℝP^{2ᵏ}) ≥ 2^{k+1} − 1`.
#check TopComb.ProjectiveConf.heightGE_conf₂_rp

/-- info: 'TopComb.ProjectiveConf.heightGE_conf₂_rp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveConf.heightGE_conf₂_rp

-- No odd map `Conf₂(ℝP^{2ᵏ}) → S^{2^{k+1}−2}`.
#check TopComb.ProjectiveConf.not_exists_odd_conf₂_rp

/-- info: 'TopComb.ProjectiveConf.not_exists_odd_conf₂_rp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveConf.not_exists_odd_conf₂_rp
