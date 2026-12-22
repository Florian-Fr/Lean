# Hyperplane mass partitions via relative equivariant obstruction theory

> P. V. M. Blagojević, F. Frick, A. Haase, G. M. Ziegler, *Hyperplane mass partitions via relative
> equivariant obstruction theory*, Doc. Math. 21 (2016), 735–771,
> [arXiv:1509.02959](https://arxiv.org/abs/1509.02959).

This package formalizes the main results of the paper on the Grünbaum–Hadwiger–Ramos problem:
the count of equipartitions of intervals on a moment curve by equiparting matrices
(Theorem 1.3), the criterion of an odd number of equiparting matrices (Theorem 1.4), the values
of `Δ(j, 2)` (Theorem 1.5) and of `Δ(2, 3)`, `Δ(4, 3)` (Theorem 1.6), Corollary 1.7, the product
and join schemes of Section 2 with the obstruction cocycle and the relative equivariant
obstruction theory of Section 2.6, the stratifications of
Section 3 with the regular `W_k`-CW model of the join (Proposition 3.7 and Theorem 3.11) and the
boundary formulas of Example 3.12, and the Gray-code counts of Section 4, Table 1 included, by
kernel computation. The results not formalized are listed under "Not formalized",
and the readings of the statements under "Differences from the paper".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`HyperplaneEOT`; the definitions of Section 3 are in `HyperplaneEOT.Strata`.
[`formalization.yaml`](formalization.yaml) records the same information in machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Definition 1.1 | `definition_1_1` | [`GrayCodes.lean`](HyperplaneEOT/GrayCodes.lean) |
| Example 1.2 | `example_1_2` | [`GrayCodes.lean`](HyperplaneEOT/GrayCodes.lean) |
| Theorem 1.3 | `theorem_1_3` | [`Theorem13.lean`](HyperplaneEOT/Theorem13.lean) |
| Theorem 1.4 | `theorem_1_4` | [`Theorem14.lean`](HyperplaneEOT/Theorem14.lean) |
| Theorem 1.5 | `theorem_1_5_i`, `theorem_1_5_ii`, `theorem_1_5_iii` | [`Intro.lean`](HyperplaneEOT/Intro.lean) |
| Theorem 1.6 | `theorem_1_6` | [`Theorem14.lean`](HyperplaneEOT/Theorem14.lean) |
| Corollary 1.7 | `corollary_1_7` | [`Theorem14.lean`](HyperplaneEOT/Theorem14.lean) |
| Proposition 2.1 | `proposition_2_1_i`, `proposition_2_1_ii` | [`Scheme.lean`](HyperplaneEOT/Scheme.lean) |
| Proposition 2.2 | `proposition_2_2_i`, `proposition_2_2_ii`, `proposition_2_2_iii` | [`Scheme.lean`](HyperplaneEOT/Scheme.lean) |
| Theorem 2.3 | `theorem_2_3_i`, `theorem_2_3_ii` | [`Scheme.lean`](HyperplaneEOT/Scheme.lean) |
| Section 2.6, `N₁ > N₂` iff `(2^k − 1) j ≤ dk` | `section_2_6_N1_gt_N2_iff` | [`Obstruction.lean`](HyperplaneEOT/Obstruction.lean) |
| Section 2.6, the obstruction cocycle `𝔬(g)` with twisted coefficients | `section_2_6_twisted`, `section_2_6_coefficients`, `section_2_6_coefficients_two` | [`Obstruction.lean`](HyperplaneEOT/Obstruction.lean) |
| Section 2.6, `𝔬(g)(e_θ)` as the sum of the local degrees | `section_2_6_value`, `section_2_6_zeros`, `section_2_6_odd`, `section_2_6_extends` | [`Obstruction.lean`](HyperplaneEOT/Obstruction.lean) |
| Section 2.6 and Section 4, the coboundary argument | `section_2_6_coboundary_even`, `section_2_6_not_coboundary`, `section_2_6_obstruction_not_coboundary` | [`Obstruction.lean`](HyperplaneEOT/Obstruction.lean) |
| Section 2.6, the relative `W_k`-CW complex `(X_{d,k}, X^{>1}_{d,k})`, free off `X^{>1}_{d,k}`, of dimension `N₁` | `section_2_6_relative_complex` | [`ObstructionTheory.lean`](HyperplaneEOT/ObstructionTheory.lean) |
| Section 2.6, `S(W_k ⊕ U_k^{⊕j})` is `(N₂ − 1)`-connected and `N₂`-simple (`N₂ ≥ 2`) | `section_2_6_connected`, `section_2_6_simple` | [`ObstructionTheory.lean`](HyperplaneEOT/ObstructionTheory.lean) |
| Section 2.6, the map exists for `N₁ ≤ N₂` | `section_2_6_exists_of_le`, `section_2_6_exists_of_le_joinMap`, `section_2_6_exists_of_le_masses` | [`ObstructionTheory.lean`](HyperplaneEOT/ObstructionTheory.lean) |
| Section 2.6, `h` extends to the `N₂`-skeleton | `section_2_6_extends_skeleton` | [`ObstructionTheory.lean`](HyperplaneEOT/ObstructionTheory.lean) |
| Section 2.6, `𝔬(g)` is a cocycle, `𝔬(g)(e) = [g ∘ f\|∂θ]` | `section_2_6_cocycle`, `section_2_6_obstruction_cell` | [`ObstructionTheory.lean`](HyperplaneEOT/ObstructionTheory.lean) |
| Section 2.6, `g` extends to the `(N₂ + 1)`-skeleton iff `𝔬(g) = 0` | `section_2_6_extends_iff` | [`ObstructionTheory.lean`](HyperplaneEOT/ObstructionTheory.lean) |
| Section 2.6, two extensions are homotopic on the `(N₂ − 1)`-skeleton, `[𝔬(g)] = [𝔬(g′)]` | `section_2_6_homotopic_skeleton`, `section_2_6_class_independent` | [`ObstructionTheory.lean`](HyperplaneEOT/ObstructionTheory.lean) |
| Section 2.6, `[𝔬(g)] = 0` if `g` restricted to the `(N₂ − 1)`-skeleton extends; no map if `[𝔬(g)] ≠ 0` | `section_2_6_class_zero_of_extends`, `section_2_6_no_map` | [`ObstructionTheory.lean`](HyperplaneEOT/ObstructionTheory.lean) |
| Definition 3.1 | `definition_3_1` | [`StrataStatements.lean`](HyperplaneEOT/StrataStatements.lean) |
| Example 3.2 | `example_3_2` | [`StrataStatements.lean`](HyperplaneEOT/StrataStatements.lean) |
| Definition 3.3 | `definition_3_3` | [`StrataStatements.lean`](HyperplaneEOT/StrataStatements.lean) |
| Lemma 3.4 | `lemma_3_4` | [`StrataStatements.lean`](HyperplaneEOT/StrataStatements.lean) |
| Proposition 3.5 | `proposition_3_5` | [`StrataStatements.lean`](HyperplaneEOT/StrataStatements.lean) |
| Example 3.6 | `example_3_6` | [`StrataStatements.lean`](HyperplaneEOT/StrataStatements.lean) |
| Proposition 3.7 | `proposition_3_7` | [`StrataCW.lean`](HyperplaneEOT/StrataCW.lean) |
| Section 3.2, `𝒞` and `𝒞 = 𝒞'` | `section_3_2_coneStrat_eq_coneFamily` | [`StrataStatements.lean`](HyperplaneEOT/StrataStatements.lean) |
| Section 3.2, the dimension of `C^S_I(σ)` | `section_3_2_cone_dim` | [`StrataStatements.lean`](HyperplaneEOT/StrataStatements.lean) |
| Section 3.2, meeting cones are equal | `section_3_2_cone_eq_of_mem` | [`StrataStatements.lean`](HyperplaneEOT/StrataStatements.lean) |
| Lemma 3.8 | `lemma_3_8` | [`StrataStatements.lean`](HyperplaneEOT/StrataStatements.lean) |
| Example 3.9 | `example_3_9`, `example_3_9_dim` | [`StrataStatements.lean`](HyperplaneEOT/StrataStatements.lean) |
| Example 3.10 | `example_3_10` | [`StrataStatements.lean`](HyperplaneEOT/StrataStatements.lean) |
| Theorem 3.11, strata and dimensions | `theorem_3_11_strata`, `theorem_3_11_dim` | [`StrataStatements.lean`](HyperplaneEOT/StrataStatements.lean) |
| Theorem 3.11, formulas (3.3) and (3.4) | `theorem_3_11_action_perm`, `theorem_3_11_action_flip` | [`StrataStatements.lean`](HyperplaneEOT/StrataStatements.lean) |
| Theorem 3.11, top and codimension-one strata | `theorem_3_11_top_orbit`, `theorem_3_11_codim_one_orbits` | [`StrataStatements.lean`](HyperplaneEOT/StrataStatements.lean) |
| Theorem 3.11, the strata of `X^{>1}_{d,k}` | `theorem_3_11_nonFree` | [`StrataStatements.lean`](HyperplaneEOT/StrataStatements.lean) |
| Theorem 3.11, the regular `W_k`-CW structure | `theorem_3_11_cw` | [`StrataCW.lean`](HyperplaneEOT/StrataCW.lean) |
| Theorem 3.11, the subcomplex `X^{>1}_{d,k}` | `theorem_3_11_subcomplex` | [`StrataCW.lean`](HyperplaneEOT/StrataCW.lean) |
| Example 3.12, the cell `θ` | `example_3_12_theta` | [`StrataStatements.lean`](HyperplaneEOT/StrataStatements.lean) |
| Example 3.12, the boundary cells `γ_i` | `example_3_12_gamma_1_2`, `example_3_12_gamma_wall`, `example_3_12_gamma_sign`, `example_3_12_gamma_33` | [`StrataStatements.lean`](HyperplaneEOT/StrataStatements.lean) |
| Example 3.12, `∂e_θ` with the cells oriented by the walls `V_i` | `example_3_12_boundary` | [`Boundary.lean`](HyperplaneEOT/Boundary.lean) |
| Example 3.12, relations (3.5), (3.6), (3.7) | `example_3_12_rel_1`, `example_3_12_rel_2`, `example_3_12_rel_3` | [`Boundary.lean`](HyperplaneEOT/Boundary.lean) |
| Lemma 3.13 | `lemma_3_13` | [`Reference.lean`](HyperplaneEOT/Reference.lean) |
| Lemma 4.1 | `lemma_4_1` | [`Theorem13.lean`](HyperplaneEOT/Theorem13.lean) |
| Lemma 4.2 | `lemma_4_2` | [`Theorem13.lean`](HyperplaneEOT/Theorem13.lean) |
| Remark 4.3 | `remark_4_3` | [`Reference.lean`](HyperplaneEOT/Reference.lean) |
| Lemma 4.4 | `lemma_4_4` | [`GrayCodes.lean`](HyperplaneEOT/GrayCodes.lean) |
| Lemma 4.5 | `lemma_4_5_i`, `lemma_4_5_ii` | [`GrayCodes.lean`](HyperplaneEOT/GrayCodes.lean) |
| Lemma 4.6 (Kummer, cited) | `lemma_4_6` | [`GrayCodes.lean`](HyperplaneEOT/GrayCodes.lean) |
| Lemma 4.7 | `lemma_4_7_i`, `lemma_4_7_ii` | [`GrayCodes.lean`](HyperplaneEOT/GrayCodes.lean) |
| Proposition 4.8 | `proposition_4_8` | [`GrayCodes.lean`](HyperplaneEOT/GrayCodes.lean) |
| Enumeration 4.9 | `enumeration_4_9` | [`GrayCodes.lean`](HyperplaneEOT/GrayCodes.lean) |
| Remark 4.10 (Table 1), `k = 3` | `remark_4_10` | [`GrayCodes.lean`](HyperplaneEOT/GrayCodes.lean) |
| Remark 4.10 (Table 1), `k = 4` | `remark_4_10_four` | [`GrayCodes.lean`](HyperplaneEOT/GrayCodes.lean) |

**Not formalized:** in Section 2.6, the converse half of "`[𝔬(g)] = 0` iff the restriction of
`g` to the `(N₂ − 1)`-skeleton extends to the `(N₂ + 1)`-skeleton" (it needs the realization of a
cochain as a difference cochain), the `N₂`-simplicity for `N₂ = 1` (`k = 1`, `j = 2`: the
fundamental group of the circle is abelian), and the identification of the obstruction cocycle
`𝔬(g)`, with values in `H_{N₂}(S(W_k ⊕ U_k^{⊕j}); ℤ)`, with the integer cochain `obstr` given by
degrees (the degree of `ν ∘ α` on `∂θ` and the sum of the local degrees); the identification of
the oriented boundary of Example 3.12 with the boundary of the cellular chain complex of the CW
complex (degrees of attaching maps), which needs cellular homology; and the evaluation of
`𝔬(g)(e_θ)` for the masses of Section 4, which the proofs of Theorems 1.4–1.6 replace by a degree
argument (see "Differences from the paper"). The results cited in the introduction (the bounds of
Avis, Ramos and Mani-Levitska–Vrećica–Živaljević, and the reduction `Δ(j, k) ≤ Δ(2j, k − 1)` of
Hadwiger and Ramos) are used through the library and not restated.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| a mass on `ℝ^d` | `TopComb.MassPartition.IsMass` | [`Masses.lean`](../../lib/TopComb/MassPartition/Masses.lean) |
| `k` affine hyperplanes equipart a mass | `TopComb.MassPartition.IsEquipartitionK` | [`Masses.lean`](../../lib/TopComb/MassPartition/Masses.lean) |
| `Δ(j, k)` | `TopComb.MassPartition.massDelta j k` | [`Masses.lean`](../../lib/TopComb/MassPartition/Masses.lean) |
| `⌈(2^k − 1) j/k⌉` | `TopComb.MassPartition.ramosBound j k` | [`Masses.lean`](../../lib/TopComb/MassPartition/Masses.lean) |
| the transition count of a row | `TopComb.GrayCode.transitions`, `TopComb.GrayCode.transitionCount` | [`GrayCode.lean`](../../lib/TopComb/Combinatorics/GrayCode.lean) |
| a `k`-bit Gray code | `TopComb.GrayCode.IsGrayCode` | [`GrayCode.lean`](../../lib/TopComb/Combinatorics/GrayCode.lean) |
| an `ℓ`-equiparting matrix | `TopComb.GrayCode.IsEquipartingMatrix d ℓ` | [`GrayCode.lean`](../../lib/TopComb/Combinatorics/GrayCode.lean) |
| the number `N(j, k, d)` of non-equivalent `ℓ`-equiparting matrices | `TopComb.GrayCode.numEquiparting j k d ℓ` | [`GrayCode.lean`](../../lib/TopComb/Combinatorics/GrayCode.lean) |
| the number of carries in a base-`p` addition | `numCarries` | [`GrayCodes.lean`](HyperplaneEOT/GrayCodes.lean) |
| the group `W_k = (ℤ/2)^k ⋊ 𝔖_k`, `ε_i`, `τ` | `TopComb.MassPartition.Wk k`, `Wk.flip i`, `Wk.perm τ` | [`Scheme.lean`](../../lib/TopComb/MassPartition/Scheme.lean) |
| `Y_{d,k} = (S^d)^k` and its free part | `Fin k → Examples.Sphere d`, `freeConfig d k` | [`Scheme.lean`](../../lib/TopComb/MassPartition/Scheme.lean) |
| `U_k^{⊕j}` and the product test map `φ_M` | `WkTarget j k`, `testMap μ` | [`Scheme.lean`](../../lib/TopComb/MassPartition/Scheme.lean) |
| `X_{d,k} = (S^d)^{∗k}` and `X_{d,k}^{>1}` | `joinSphere d k`, `joinNonFree d k` | [`Join.lean`](../../lib/TopComb/Index/Hyperoctahedral/Join.lean) |
| `W_k ⊕ U_k^{⊕j}` and the join test map `ψ_M` | `JTgt j k`, `joinMapK (testMap μ)` | [`Join.lean`](../../lib/TopComb/Index/Hyperoctahedral/Join.lean) |
| `W_k`-maps and `W_k`-homotopies | `IsWkMapOn`, `IsJoinMap`, `IsWkHomotopyOn`, `IsJoinHomotopyOn` | [`Scheme.lean`](../../lib/TopComb/MassPartition/Scheme.lean), [`Join.lean`](../../lib/TopComb/Index/Hyperoctahedral/Join.lean) |
| a curve `(b₁(t), …, b_d(t))` with `(1, b₁, …, b_d)` a basis of the polynomials of degree `≤ d` | `TopComb.MassPartition.PolyCurve d` | [`PolyCurve.lean`](../../lib/TopComb/MassPartition/MomentCurve/PolyCurve.lean) |
| the moment curve, the binomial moment curve | `PolyCurve.moment d`, `binomialCurve d` | [`PolyCurve.lean`](../../lib/TopComb/MassPartition/MomentCurve/PolyCurve.lean), [`ReferenceKBasic.lean`](../../lib/TopComb/MassPartition/MomentCurve/ReferenceKBasic.lean) |
| `j` disjoint intervals on the curve | `Intervals a b` | [`Classify.lean`](../../lib/TopComb/MassPartition/MomentCurve/Classify.lean) |
| the arrangements that equipart the intervals, one hyperplane through `γ(q_1), …, γ(q_ℓ)` | `intervalEquiparts γ a b q` | [`GrayCount.lean`](../../lib/TopComb/MassPartition/MomentCurve/GrayCount.lean) |
| the matrix of an arrangement in Lemmas 4.1, 4.2: its sign matrix on the intervals | `curveSignMatrix γ a b x` | [`GrayCount.lean`](../../lib/TopComb/MassPartition/MomentCurve/GrayCount.lean) |
| a stratification by cones associated to an arrangement | `Strata.IsConeStratification` | [`StrataBasic.lean`](HyperplaneEOT/StrataBasic.lean) |
| a relatively open polyhedral cone | `Strata.IsRelOpenPolyCone` | [`StrataBasic.lean`](HyperplaneEOT/StrataBasic.lean) |
| the common refinement | `Strata.commonRefinement` | [`StrataBasic.lean`](HyperplaneEOT/StrataBasic.lean) |
| the flag stratification of Example 3.2 | `Strata.flagStrata φ`, `Strata.flagSubspace φ` | [`StrataBasic.lean`](HyperplaneEOT/StrataBasic.lean) |
| `C^S_I(σ)` and the families `𝒞`, `𝒞'` | `Strata.cone σ I S`, `Strata.coneStrat d k`, `Strata.coneFamily d k` | [`StrataCones.lean`](HyperplaneEOT/StrataCones.lean) |
| `D^S_I(σ)` and its dimension | `Strata.cell σ I S`, `Strata.cellDim σ I S` | [`StrataModel.lean`](HyperplaneEOT/StrataModel.lean) |
| a CW complex, its cells, open and closed cells, characteristic maps | Mathlib's `CWComplex`, `RelCWComplex.cell`, `openCell`, `closedCell`, `TopComb.CW.characteristic` | [`Cells.lean`](../../lib/TopComb/CW/Cells.lean) |
| a subcomplex | Mathlib's `RelCWComplex.Subcomplex` | Mathlib |
| the regular CW complex of a partition into cones | `TopComb.CW.ConeComplex.cw` | [`ConeComplex.lean`](../../lib/TopComb/CW/ConeComplex.lean) |
| the `W_k`-CW model of `X_{d,k}` and its subcomplex `X^{>1}_{d,k}` | `Strata.joinCW d k`, `Strata.joinSubcomplex d k` | [`StrataCW.lean`](HyperplaneEOT/StrataCW.lean) |
| the cellular chains `C_n(X_{d,k}, X^{>1}_{d,k})`, the boundary `∂`, the action of `W_k` | `Strata.Ch d k n`, `Strata.bd d k n`, `Strata.act d k n g` (`TopComb.CW.ConeChains.Chains`, `bdry`, `chainAct`) | [`ConeChains.lean`](../../lib/TopComb/CW/ConeChains.lean), [`Boundary.lean`](HyperplaneEOT/Boundary.lean) |
| the basis element `e_c` of an oriented cell, the facet orientation | `TopComb.CW.ConeChains.cellChain`, `inducedOr` | [`ConeChains.lean`](../../lib/TopComb/CW/ConeChains.lean) |
| `e_θ`, the walls `V_i` and their orientations, the cells `γ` on `V_i` | `Strata.eθ`, `Strata.wallV`, `Strata.wallOr`, `Strata.wallCells` | [`BoundaryCells.lean`](HyperplaneEOT/BoundaryCells.lean), [`Boundary.lean`](HyperplaneEOT/Boundary.lean) |
| equivariant cochains with twisted coefficients, the coboundary `δ` | `TopComb.CW.ConeChains.IsTwisted`, `cobdry` | [`ConeChains.lean`](../../lib/TopComb/CW/ConeChains.lean) |
| the obstruction cocycle `𝔬(g)` of the join map of `F` | `Strata.obstr F bV` (`TopComb.CW.ConeChains.obsCochain`, `obsVal`) | [`Obstruction.lean`](HyperplaneEOT/Obstruction.lean), [`ConeObstruction.lean`](../../lib/TopComb/CW/ConeObstruction.lean) |
| the cell `θ` of Example 3.12 | `Strata.ex312Theta d ℓ` | [`StrataExamples.lean`](HyperplaneEOT/StrataExamples.lean) |
| `N₁ = (d + 1) k − 1`, `N₂ = (2^k − 1) j + k − 2` | `Strata.dimX d k`, `Strata.dimSV j k` | [`ObstructionTheory.lean`](HyperplaneEOT/ObstructionTheory.lean) |
| the relative `W_k`-CW complex `X = (X_{d,k}, X^{>1}_{d,k})`, its `n`-skeleton `X^{(n)}` | `Strata.joinRelGCW d k`, `(joinRelGCW d k).skeletonLT (n + 1)` | [`ObstructionTheory.lean`](HyperplaneEOT/ObstructionTheory.lean) |
| `S(W_k ⊕ U_k^{⊕j})` with the action `y ↦ g·y/\|g·y\|` | `Strata.SV j k` | [`ObstructionTheory.lean`](HyperplaneEOT/ObstructionTheory.lean) |
| a relative `G`-CW complex, a `W_k`-map on the `n`-skeleton | `TopComb.RelGCWComplex`, `RelGCWComplex.SkeletonGMap` | [`Basic.lean`](../../lib/TopComb/GCW/Basic.lean), [`Obstruction.lean`](../../lib/TopComb/GCW/Obstruction.lean) |
| the equivariant cellular chains, the obstruction cocycle `𝔬(g)` in `H_{N₂}(S(V); ℤ)` | `RelGCWComplex.cellularChains`, `RelGCWComplex.obstructionCochain` | [`CellularChains.lean`](../../lib/TopComb/GCW/CellularChains.lean), [`Obstruction.lean`](../../lib/TopComb/GCW/Obstruction.lean) |
| the difference cochain `d(g, g′)` | `RelGCWComplex.differenceCochain` | [`ObstructionDifference.lean`](../../lib/TopComb/GCW/ObstructionDifference.lean) |
| the set `θ` of Lemma 3.13 | `TopComb.Hyperoctahedral.thetaK ℓ` | [`Reference.lean`](../../lib/TopComb/Index/Hyperoctahedral/Reference.lean) |
| the linear action of `W_k` on `W_k ⊕ U_k^{⊕j}` | `TopComb.Hyperoctahedral.jtActSub` | [`TargetSigns.lean`](../../lib/TopComb/Index/Hyperoctahedral/TargetSigns.lean) |

**Matrices.** A binary `k × n` matrix is `Fin n → Fin k → ZMod 2` (column, row), and a
`k × j 2^k` matrix `(A_1, …, A_j)` is `A : Fin j → Fin (2^k) → Fin k → ZMod 2` (block, column,
row). `W_k` acts on matrices by permuting the rows and inverting the bits of rows; two matrices are
equivalent when they lie in one orbit, and `numEquiparting j k d ℓ` is the number of orbits of
`ℓ`-equiparting matrices.

**Arrangements.** An oriented affine hyperplane in `ℝ^d`, or the hyperplane at infinity, is a
point of `S^d`, and an arrangement of `k` of them is a point of `(S^d)^k`; `W_k` acts by
renumbering and reorienting. The join `X_{d,k} = (S^d)^{∗k}` is the unit sphere of
`(ℝ^{d+1})^k`, a point `z` being the formal convex combination `λ₁v₁ + ⋯ + λ_kv_k` with
`λ_i = |z_i|²` and `v_i = z_i/|z_i|`, and `ψ_M(z) = (λ_i − 1/k)_i ⊕ (λ₁ ⋯ λ_k) · φ_M(v)`.

**The two sets `θ`.** `ex312Theta d ℓ` is the cell `θ` of Example 3.12, a subset of the join
`X_{d,k}`. `thetaK ℓ` is the set of `(k + 1)`-tuples of unit normals that Lemma 3.13 describes,
ordered by their first coordinates (see "Lemma 3.13" below). The two sets differ: `thetaK ℓ` is
not the image of `θ` under `z_i ↦ z_i/|z_i|`.

**Carries and classes.** The exponent of `p` in `C(n, m)` is `emultiplicity p (C(n, m))`, and the
number of carries is the number of places `i ≥ 1` with `p^i ≤ (m mod p^i) + ((n − m) mod p^i)`
(Lemma 4.6). "Up to the order of the rows" is a permutation of the transition-count vector, and
the three equivalence classes of Lemma 4.7 are the three `W_3`-orbits on the `3`-bit Gray codes.

## Differences from the paper

**Masses (Theorems 1.4–1.6, Corollary 1.7, Section 2).** The paper's masses are Borel probability
measures on `ℝ^d` for which every hyperplane is null. `IsMass` admits all finite Borel measures for
which every affine hyperplane is null; since equipartitions do not change when a measure is scaled,
`Δ(j, k)` is the same for both classes. Stating Theorems 1.4–1.6 and Corollary 1.7 for masses is
confirmed by the author. The results that use the normalization (Propositions 2.2(ii), (iii) and
Theorem 2.3) assume `μ(ℝ^d) = 1`, and Proposition 2.2(i) assumes that not all masses are zero.

**Definition 1.1.** The paper defines `ℓ`-equiparting matrices under the standing hypotheses
`dk = (2^k − 1) j + ℓ` and `0 ≤ ℓ ≤ d − 1`. `IsEquipartingMatrix d ℓ` is the matrix condition
alone, for all `j, k, d, ℓ`; the results that use the relation assume it.

**Theorem 1.3.** The paper states Theorem 1.3 for a moment curve, `d ≥ 1`, `k ≥ 2` and
`0 ≤ ℓ ≤ d − 1`. `theorem_1_3` holds for every curve `γ = (b₁, …, b_d)` such that
`(1, b₁, …, b_d)` is a basis of the polynomials of degree at most `d`, which includes the moment
curve and the binomial moment curve; each interval `[a_l, b_l]` of the parameter line carries the
normalized Lebesgue measure, pushed forward along `γ`. This reading is confirmed by the author.
The number of arrangements up to renumbering and orientation change is the number of
`W_k`-orbits of arrangements, and the number of non-equivalent matrices the number of
`W_k`-orbits of matrices. This reading is confirmed by the author. The theorem assumes `j ≥ 1`,
`dk = (2^k − 1) j + ℓ` and `ℓ ≤ d` (in place of `ℓ ≤ d − 1`), and neither `k ≥ 2` nor `d ≥ 1`.
The intervals are ordered from left to right and may share endpoints (`b_l ≤ a_{l+1}`), the
parameters `q_1, …, q_ℓ` are distinct with `q_m ≤ a_l` for all `m` and `l`, and "one of the
hyperplanes passes through the points" reads: for some `r`, every `γ(q_m)` lies on `H_r`.

**Lemmas 4.1 and 4.2.** The hypotheses are those of `theorem_1_3`, except that Lemma 4.1 needs
only `ℓ ≤ d` and Lemma 4.2 only `dk = (2^k − 1) j + ℓ`. `lemma_4_2` also states that every point
`a_l + c (b_l − a_l)/2^k`, `0 < c < 2^k`, lies on one of the hyperplanes, a fact from its proof.

**Theorem 1.5.** The proof does not use the obstruction cocycle of Section 2.6. It is the
library's degree argument on the cell `θ` of the join for two hyperplanes (the `D₄` theorem
`TopComb.Dihedral.exists_zero`), applied to masses (`massDelta_two_pow_sub_one`,
`massDelta_two_pow`, `massDelta_two_pow_add_one`). In §4.3.3, case (3), the local degrees at the
zeros of the reference map are taken to be equal, which gives the count `±C(2^s+1, 2^{s−1})`. The
formal proof computes each local sign: it is `(−1)^{inv S}` up to a common sign. The count is then
`±C(2^{s−1}, 2^{s−2})` (`brouwerDegree_sliceRef_two_pow_add_one`). Both counts are `≡ 2 mod 4`,
which is all that Theorem 1.5(iii) uses. Additional details are needed for a full Lean
formalization of that step. This different argument is confirmed by the author.

**Theorems 1.4 and 1.6.** `theorem_1_4` is stated as printed, for `k ≥ 3` and `j ≥ 1`, with
`d = ⌈(2^k − 1) j/k⌉` (`ramosBound j k`) and `ℓ = dk − (2^k − 1) j`. In place of the obstruction
cocycle of Section 2.6, the proof compares the degree of a `W_k`-map on the set `θ` of Lemma 3.13
with that of a reference map, the test map of intervals on the binomial moment curve
(`TopComb.Hyperoctahedral.exists_zero_of_isReferenceK`). This different argument is confirmed by
the author.

**Propositions 2.1, 2.2 and Theorem 2.3.** The join `X_{d,k}` is the unit sphere of
`(ℝ^{d+1})^k` with `λ_i = |z_i|²`, keeping the formula for `ψ_M`. This encoding is confirmed by
the author. "There is no `W_k`-map `Y_{d,k} → S(U_k^{⊕j})`" reads: there is no `W_k`-map
`Y_{d,k} → U_k^{⊕j}` with values of norm one, and likewise for `X_{d,k}`. In Theorem 2.3 the maps
are `W_k`-maps without zeros, and "the restriction to `Y^{>1}_{d,k}` is `W_k`-homotopic to
`ρ ∘ φ_M`" reads: there is a `W_k`-homotopy without zeros on `Y^{>1}_{d,k}`, over the time
interval `[0, 1]`, from `φ_M` to the map; the radial projections `ρ` and `ν` are not needed.
Proposition 2.2(ii) and (iii) state that the straight-line homotopy is such a homotopy. The
hypotheses `d ≥ 1`, `j ≥ 1` and `k ≥ 1` are assumed where the proofs use them. This convention is
confirmed by the author.

**Definition 3.1, Lemma 3.4, Proposition 3.5.** Stratifications are defined in a real normed
space `V`; a relatively open polyhedral cone is a set
`{x | f x = 0 (f ∈ F), g x > 0 (g ∈ G)}` for finite sets `F`, `G` of linear functionals. Lemma 3.4
and Proposition 3.5 assume that `V` is finite-dimensional, and Lemma 3.4 is stated for relatively
open convex sets (convex sets equal to their intrinsic interior).

**Example 3.2.** The flag `V ⊃ L^{(1)} ⊃ ⋯ ⊃ L^{(r)}` is given by jointly surjective functionals
`φ_1, …, φ_r` with `L^{(i)} = ker φ_1 ∩ ⋯ ∩ ker φ_i`, so that `dim L^{(i)} = dim V − i`; the strata
are named by their sign vectors.

**Section 3.2.** The paper states that two cones `C^S_I(σ)` with the same `σ` are equal or
disjoint. `section_3_2_cone_eq_of_mem` states that any two cones `C^S_I(σ)` and `C^{S′}_{I′}(σ′)`
that meet are equal, also for `σ ≠ σ′`, which includes the printed case.

**Proposition 3.7.** The space is a finite-dimensional real normed space `V` and `S(V)` its unit
sphere. "Essential" reads: every point that lies in all subspaces of the arrangement is `0`. "Gives
a regular CW complex" reads: there is a CW structure on `S(V)` (Mathlib's `CWComplex`) whose open
cells are the sets `c ∩ S(V)` for the strata `c ≠ {0}`, a cell of level `n` coming from a cone of
dimension `n + 1`, which is finite and whose characteristic maps are embeddings of the closed cube
`[−1, 1]^n` (Mathlib's model of the closed `n`-ball), so that every closed cell is a ball with the
open cell as its interior. These readings are confirmed by the author.

**Theorem 3.11, the CW structure.** "A finite regular `N₁`-dimensional `W_k`-CW complex" reads:
the CW structure `joinCW d k` on `X_{d,k}` given by Proposition 3.7 (for the Euclidean norm of
`ℝ^{(d+1)×k}`) is finite and regular, its open cells are the strata `D^S_I(σ)` with
`I ≠ (d + 2, …, d + 2)`, a cell of level `n` being a stratum of dimension `n`, and for `k ≥ 1` it
has a cell of level `N₁` and none above; `W_k` acts by homeomorphisms of `X_{d,k}` that permute the
open cells of each level, and an element mapping a cell onto itself fixes its closed cell
pointwise. "Is a `W_k`-CW subcomplex and models `X^{>1}_{d,k}`" reads: the cells with some
`i_s = d + 2` form a Mathlib `Subcomplex` whose underlying set is `X^{>1}_{d,k}`; on the other cells
`W_k` acts freely. The hypotheses `d ≥ 1` and `k ≥ 1` are not used, except `k ≥ 1` for the
dimension. These readings are confirmed by the author.

**Theorem 3.11, the strata.** The dimension of the stratum
`D^S_I(σ)` is the dimension of the cone `C^S_I(σ)` minus one (`cellDim`). "The strata of
dimension `N₁` form one free orbit" is stated as: every such stratum is `g · D_top` for a unique
`g ∈ W_k`, for `k ≥ 1`; "the strata of dimension `N₁ − 1` form `k` free orbits" as: every such
stratum is `g · D_t` for a unique `t` and a unique `g`, for `d ≥ 1`. `X^{>1}_{d,k}` is the set of
points with `z_i = 0` for some `i` or `z_r = ±z_s` for some `r ≠ s`; `theorem_3_11_nonFree`
identifies the union of the strata with some `i_s = d + 2` with the set of points of `X_{d,k}`
with a nontrivial stabilizer. This convention is confirmed by the author.

**Formula (3.4).** In the cone `C^S_I(σ)` the sign `s_t` belongs to the position `t`, which holds
the column `σ_t`, so the antipodal map `ε_r` of the column `r` changes the sign `s_{σ⁻¹(r)}`:
`ε_r · D^S_I(σ) = D^{S'}_I(σ)` with `S'` differing from `S` at the position `σ⁻¹(r)`
(`theorem_3_11_action_flip`). For `σ = id` this is the printed
`ε_t · D^{…,s_t,…}_I(σ) = D^{…,−s_t,…}_I(σ)`, which `theorem_3_11_action_flip` also states. This
reading is confirmed by the author.

**Example 3.12.** The set-theoretic statements are the identities and inclusions of the example: the
description of `θ` and its dimension `N₁ − ℓ` and the inclusion of its boundary in
`V_1 ∪ ⋯ ∪ V_k` (for `ℓ ≤ d + 1`), and the identities `γ_2 = ε_1 · γ_1`,
`γ_{2i} = τ_{i−1,i} · γ_{2i−1}` (for `i ≥ 3`, or `ℓ ≤ 1`) and `γ_4 = ε_2 · γ_3` (for `ℓ ≥ 1`)
with the inclusions of the cells `γ` in the walls `V`, for every `k ≥ 1`. The cell
`γ_{33} = D^{−,+,…,+}_{2,2,1,…,1}(2,1,3,…,k)` is the image of `γ_3` under
`τ_{1,2} ε_1 = ε_2 τ_{1,2}`, where `ε_i` is the antipodal map of the column `i`; the paper writes
`ε_1 τ_{1,2} · γ_3`, which with this convention is a different cell, and which agrees with
`ε_2 τ_{1,2} · γ_3` when `ε_1` is read as the change of the first sign of the symbol, as in
formula (3.4). This reading is confirmed by the author.

**Example 3.12, the boundary formulas.** The cellular chains of `(X_{d,k}, X^{>1}_{d,k})` are the
oriented chains of the cone complex: the chain group of level `n` is the free `ℤ`-module on the
cells of level `n` not in `X^{>1}_{d,k}`; an orientation of a cell is an orientation of the span of
its cone, read as the radial direction followed by an orientation of the open cell; `∂` sends an
oriented cell to the sum of its facets (the cells of one dimension less in its closure, not in
`X^{>1}_{d,k}`), each with the boundary orientation `o'` given by `o = p ∧ o'` for a point `p` of
the cell; and `g ∈ W_k` sends an oriented cell `(c, o)` to `(g c, g_* o)`. That this boundary is
the boundary of the cellular chain complex of `joinCW d k` (degrees of attaching maps) is not
proved. An orientation of `θ` is an orientation of the slice `S = {x_{1,1} = ⋯ = x_{ℓ,1} = 0}`, and
"the cells oriented consistently with the orientation of `V_i`" are the cells on `V_i` with the
orientation of `V_i` induced by it (`wallOr`). `(1 + s g) · e` is `e + s (g · e)`. The formulas are
stated for the cell `θ` of level `n + 1` with `n + 2 + ℓ = (d + 1) k`, for `ℓ < d`, and for `k ≥ 2`
when `ℓ ≥ 1`; the relation `dk = (2^k − 1) j + ℓ` is not used. In (3.6) the coefficient of
`γ_{33}` is that of `τ_{1,2} ε_1`, by the reading of `γ_{33}` above.

**Section 2.6.** The join map `ψ` is formed for every `W_k`-map `F : Y_{d,k} → U_k^{⊕j}`, for
instance `φ_M` (`ψV F`, with the value `0` off the join, where it does not lie in
`V = W_k ⊕ U_k^{⊕j}`), and `V` is oriented by a basis `bV`. The obstruction cocycle `𝔬(g)` is the
integer cochain `obstr F bV`: its value on an oriented cell is the Brouwer degree at `0` of
`x ↦ (|x| − 1, ψ(x/|x|))` on the open cone of the cell, in coordinates oriented by the cell and by
`ℝ ⊕ V`; its zeros are the zeros of `ψ` on the open cell. The paper defines `𝔬(g)(e)` as the class
of `ν ∘ ψ ∘ f|∂θ` in `π_{N₂}(S(V)) ≅ ℤ`, its degree, and uses that this degree is the sum of the
local degrees at the zeros (Outerelo–Ruiz, Prop. IV.4.5); `section_2_6_value` states the sum, and
the identification of the degree on `∂θ` with the degree on the cell is not formalized.
"Equivariant with coefficients in `π_{N₂}(S(V))`" reads: `𝔬(g · x) = χ(g) 𝔬(x)` with
`χ(g) = sign det (g|V)`, as in Remark 4.3. The coboundary argument is stated for every cochain with
coefficients twisted by a sign character, and the oddness of `𝔬(g)(e_θ)` under the hypotheses of
Section 2.6: finitely many zeros of `ψ` on `θ`, of local degree `±1` and odd in number.

**Section 2.6, relative equivariant obstruction theory.** `W_k` is a discrete group, and the
relative `W_k`-CW complex `X = (X_{d,k}, X^{>1}_{d,k})` is the `W_k`-complex of `joinCW d k`
(tom Dieck II(1.15)) relative to its subcomplex `X^{>1}_{d,k}`, with skeleta
`X^{>1}_{d,k} ∪ X^{(n)}`; the `n`-skeleton `X^{(n)}` is `skeletonLT (n + 1)`. `N₁` and `N₂` are
natural numbers, with `j, k ≥ 1`. `S(W_k ⊕ U_k^{⊕j})` is the unit sphere of `V` for the norm of
`ℝ^k × (ℝ^{(ℤ/2)^k})^j`, and `W_k` acts on it by `y ↦ g·y/|g·y|`. The obstruction cocycle is
tom Dieck's homological cochain `𝔬(g) = g_* ∘ ∂` with values in `H_{N₂}(S(V); ℤ)` (the library's
form of II.3), which the Hurewicz theorem identifies with `π_{N₂}(S(V))` for `N₂ ≥ 2`;
equivariant cochains are morphisms of `ℤ[W_k]`-modules `C_{N₂+1}(X) → H_{N₂}(S(V); ℤ)`. "The
class `[𝔬(g)]`" is stated through cohomologous cochains: `[𝔬(g)] = [𝔬(g′)]` reads
`𝔬(g) − 𝔬(g′) = δ c` and `[𝔬(g)] = 0` reads `𝔬(g) = δ c` for an equivariant cochain `c`. "`g`
extends iff `𝔬(g) = 0`" assumes `N₂ ≥ 2`. "`N₂`-simple" is stated through the reasons the paper
gives: the sphere is path connected for `N₂ ≥ 1` and its fundamental group is trivial for
`N₂ ≥ 2`. "Any two extensions `g`, `g′` of `h`" are `W_k`-maps on `X^{(N₂)}` that agree on
`X^{>1}_{d,k}`, and they are `W_k`-homotopic on `X^{(N₂−1)}` relative to `X^{>1}_{d,k}`. For
`N₁ ≤ N₂` every `W_k`-map `X^{>1}_{d,k} → S(V)` extends to `X_{d,k}`; for masses, not all zero,
the restriction of the map is `ν ∘ ψ_M` itself. In `section_2_6_no_map` a restriction
"`W_k`-homotopic to" that of `g` means a `W_k`-homotopy over `[0, 1] × X^{>1}_{d,k}`.

**Lemma 3.13.** The hyperplanes are numbered from `0` and there are `k + 1` of them, and `ℓ < d`.
A hyperplane is given by its unit normal vector `x_r ∈ S^d` in the paper's coordinates, and
`binSph` changes it to the library's encoding of affine hyperplanes. `lemma_3_13` characterizes
the arrangements in the cell `θ`, with orientations and order fixed, by the conditions of the
lemma: `⟨x_0, q_1⟩ = ⋯ = ⟨x_0, q_ℓ⟩ = 0`, `⟨x_0, q_{ℓ+1}⟩ > 0`, `⟨x_r, q_1⟩ > 0` for `r ≠ 0`,
and `⟨x_0, q_1⟩ < ⟨x_1, q_1⟩ < ⋯ < ⟨x_k, q_1⟩`, where `q_i = γ(i − 1)` on the binomial moment
curve. This convention is confirmed by the author.

**Remark 4.3.** The action of `ε_i` and `τ_{i,t}` on `π_{N₂}(S(W_k ⊕ U_k^{⊕j})) ≅ ℤ` is stated as
the sign of the determinant of their linear action on `W_k ⊕ U_k^{⊕j}`, the degree of the
restriction to the unit sphere. This reading is confirmed by the author.

**Lemma 4.5.** The paper assumes `d = ⌈3j/2⌉` and `ℓ = 2d − 3j ≤ 1`. `lemma_4_5_i` assumes
`2d = 3j` and `j ≥ 1` (the case `ℓ = 0`), and `lemma_4_5_ii` assumes `2d = 3j + 1` (the case
`ℓ = 1`). This convention is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Theorem 1.4 for every `k ≥ 1` | `TopComb.MassPartition.massDelta_eq_ramosBound_of_odd` | [`OddEquiparting.lean`](../../lib/TopComb/MassPartition/OddEquiparting.lean) |
| Formula (3.4) for every `σ` | `theorem_3_11_action_flip` | [`StrataStatements.lean`](HyperplaneEOT/StrataStatements.lean) |
| Zero of every shielded `W_k`-map, given a reference map | `TopComb.Hyperoctahedral.exists_zero_of_isReferenceK` | [`ExistsZero.lean`](../../lib/TopComb/Index/Hyperoctahedral/ExistsZero.lean) |

For `k = 1` the library form of Theorem 1.4 gives the ham sandwich theorem `Δ(j, 1) = j`, as
noted after Theorem 1.4 in the paper.

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* masses, `Δ(j, k)`, the lower bound `⌈(2^k − 1) j/k⌉ ≤ Δ(j, k)` of Avis and Ramos
  (`TopComb.MassPartition.ramosBound_le_massDelta`) and the values of `Δ(j, 2)` used for
  Theorem 1.5 (`massDelta_two_pow_sub_one`, `massDelta_two_pow`, `massDelta_two_pow_add_one`), in
  `TopComb/MassPartition/Masses.lean`; the reduction `Δ(j, k + 1) ≤ Δ(2j, k)`
  (`massDelta_succ_le_two_mul` in `TopComb/MassPartition/Reductions.lean`); and the product scheme
  (`TopComb/MassPartition/Scheme.lean`);
* Gray codes, equiparting matrices and their counts,
  [`Combinatorics/GrayCode.lean`](../../lib/TopComb/Combinatorics/GrayCode.lean),
  `GrayCodeCount.lean`, `GrayCodeEnum.lean`, `GrayCodeTable.lean`, `GrayCodeValues.lean`,
  `GrayCodeCanonical.lean` and `GrayCodeFour.lean` (`numEquiparting_two_three`,
  `numEquiparting_four_three`), with the audit
  [`Audit/GrayCode.lean`](../../lib/Audit/GrayCode.lean);
* equipartitions of intervals on polynomial curves and Theorem 1.3
  (`TopComb.MassPartition.card_orbits_intervalEquiparts`), in
  `TopComb/MassPartition/MomentCurve/PolyCurve.lean`, `SignRegions.lean`, `GrayZeros.lean` and
  `GrayCount.lean`, with the audit [`Audit/GrayCount.lean`](../../lib/Audit/GrayCount.lean);
* the join scheme and the degree argument for `W_k`-maps,
  `TopComb/Index/Hyperoctahedral/Join.lean`, `Avoid.lean`, `Collar.lean`, `Homotopy.lean`,
  `Cell.lean`, `Reference.lean`, `Count.lean`, `ExistsZero.lean` and `TargetSigns.lean`, with the
  audit [`Audit/Hyperoctahedral.lean`](../../lib/Audit/Hyperoctahedral.lean);
* the reference maps of the binomial moment curve and Theorems 1.4, 1.6 and Corollary 1.7
  (`TopComb.MassPartition.isReferenceK_refMapK`, `massDelta_eq_ramosBound_of_odd`), in
  `TopComb/MassPartition/MomentCurve/ReferenceKBasic.lean`, `ReferenceKCount.lean`,
  `ReferenceKLocal.lean`, `ReferenceKGeneric.lean`, `ReferenceK.lean` and
  `TopComb/MassPartition/OddEquiparting.lean`, with the audit
  [`Audit/ReferenceK.lean`](../../lib/Audit/ReferenceK.lean);
* the regular CW complexes of partitions into cones (closed cells of cones are balls), in
  `TopComb/CW/ConeCell.lean` and `ConeComplex.lean`, with the audit
  [`Audit/ConeComplex.lean`](../../lib/Audit/ConeComplex.lean).
* the oriented cellular chains of complexes of cones, their boundary, the action of a group, twisted
  cochains and the obstruction cochain of a map, in `TopComb/CW/ConeChains.lean` and
  `ConeObstruction.lean`, with the audit [`Audit/ConeChains.lean`](../../lib/Audit/ConeChains.lean).
* relative `W_k`-CW complexes and tom Dieck's equivariant obstruction theory for discrete groups
  (II.1, II.3): the relative complex of a subcomplex and of a cellular action, extension over
  free cells, the obstruction cocycle and its extension criterion, difference cochains and the
  obstruction class, in `TopComb/GCW/RelSubcomplex.lean`, `FreeExtension.lean`,
  `Obstruction.lean`, `ObstructionExtension.lean` and `ObstructionDifference.lean`, with the
  audits [`Audit/GCW.lean`](../../lib/Audit/GCW.lean) and
  [`Audit/GCWObstructionClass.lean`](../../lib/Audit/GCWObstructionClass.lean).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also builds, audits and replays the
library modules on Gray codes, equipartitions of intervals, the degree argument for `W_k`-maps,
the reference maps, the CW complexes, chains and obstruction cochains of cones, and the
equivariant obstruction theory listed under "Dependencies".
[`verification.log`](verification.log) is the output of a run.

## Layout

```
HyperplaneEOT.lean                    root module; imports the files below
HyperplaneEOT/Intro.lean              Theorem 1.5
HyperplaneEOT/Scheme.lean             Propositions 2.1, 2.2 and Theorem 2.3
HyperplaneEOT/StrataBasic.lean        stratifications by cones (Section 3.1)
HyperplaneEOT/StrataCones.lean        the cones C^S_I(σ) and the stratifications 𝒞, 𝒞'
HyperplaneEOT/StrataModel.lean        the strata D^S_I(σ), Theorem 3.11 without CW structures
HyperplaneEOT/StrataCW.lean           Proposition 3.7, the W_k-CW structure of Theorem 3.11
HyperplaneEOT/StrataExamples.lean     Examples 3.9, 3.10 and 3.12
HyperplaneEOT/StrataStatements.lean   the results of Section 3 under the paper's numbering
HyperplaneEOT/BoundaryCells.lean      the facets of the cell θ of Example 3.12
HyperplaneEOT/BoundarySigns.lean      the action of W_k on the walls of θ, determinants
HyperplaneEOT/Boundary.lean           the boundary formulas (3.5)–(3.7) of Example 3.12
HyperplaneEOT/Obstruction.lean        the obstruction cocycle of Section 2.6
HyperplaneEOT/ObstructionTheory.lean  relative equivariant obstruction theory of Section 2.6
HyperplaneEOT/Reference.lean          Lemma 3.13 and Remark 4.3
HyperplaneEOT/Theorem13.lean          Theorem 1.3 and Lemmas 4.1, 4.2
HyperplaneEOT/Theorem14.lean          Theorems 1.4, 1.6 and Corollary 1.7
HyperplaneEOT/GrayCodes.lean          Definition 1.1, Example 1.2, Lemmas 4.4–4.7,
                                      Proposition 4.8, Enumeration 4.9, Remark 4.10
Audit.lean                            statements and axiom checks
scripts/verify.sh                     verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.
