# Transversal generalizations of hyperplane equipartitions

> F. Frick, S. Murray, S. Simon, L. Stemmler, *Transversal generalizations of hyperplane
> equipartitions*, Int. Math. Res. Not. IMRN 2024(7) (2024), 5586–5618,
> [arXiv:2210.15423](https://arxiv.org/abs/2210.15423).

The package formalizes Theorems 1.1–1.9, the remark on `d + 4` points after Theorem 1.9,
Propositions 2.1, 2.2, 4.2 and 7.1, Lemma 3.1, Theorems 3.3, 4.1, 5.1 and 6.1, Remarks 3.2 and
3.4, the lower bound of Avis and Ramos and the passage from measures to finite point sets recalled
in Section 1.1, the extension of Theorems 1.2, 1.5 and 1.6 to convex sets, Propositions 5.3
and 6.2(b) with Remarks 5.4 and 6.3 for maps on the whole product, Propositions 5.3 and 6.2(a)
with Remarks 5.4 and 6.3 for maps on the non-free part, and Propositions 6.5–6.7, in the ranges
described under "Differences from the paper". It also formalizes Lemma 5.2 and the three degree
computations in Section 5. Result numbers refer to arXiv v3.

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`TransversalEquipartitions`. [`formalization.yaml`](formalization.yaml) records the same information
in machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1.1, discrete ham sandwich | `theorem_1_1` | [`Polytopes.lean`](TransversalEquipartitions/Polytopes.lean) |
| Theorem 1.2, Dolnikov | `theorem_1_2` | [`Polytopes.lean`](TransversalEquipartitions/Polytopes.lean) |
| Theorem 1.2, convex sets | `theorem_1_2_convex` | [`Convex.lean`](TransversalEquipartitions/Convex.lean) |
| Section 1.1, lower bound of Avis and Ramos (cited) | `avis_ramos`, `avis_ramos_pointDelta` | [`AvisRamos.lean`](TransversalEquipartitions/AvisRamos.lean) |
| Theorem 1.3 (Mani-Levitska–Vrećica–Živaljević, cited) | `theorem_1_3`, `theorem_1_3_le` | [`RadonPairs.lean`](TransversalEquipartitions/RadonPairs.lean) |
| Theorem 1.4(i) | `theorem_1_4_i` | [`AvisRamos.lean`](TransversalEquipartitions/AvisRamos.lean) |
| Theorem 1.4(ii)–(iv) | `theorem_1_4_ii`, `theorem_1_4_iii`, `theorem_1_4_iv` | [`TwoRadonPairs.lean`](TransversalEquipartitions/TwoRadonPairs.lean) |
| Theorem 1.4(v)–(vi) | `theorem_1_4_v`, `theorem_1_4_vi` | [`Measures.lean`](TransversalEquipartitions/Measures.lean) |
| Section 1.1, from measures to finite point sets by approximation | `pointEquipartProp_of_equipartPropK` | [`Measures.lean`](TransversalEquipartitions/Measures.lean) |
| Theorem 1.5 | `theorem_1_5` | [`RadonPairs.lean`](TransversalEquipartitions/RadonPairs.lean) |
| Theorem 1.5, convex sets | `theorem_1_5_convex` | [`Convex.lean`](TransversalEquipartitions/Convex.lean) |
| Theorem 1.6 | `theorem_1_6`, `theorem_1_6_t_zero`, `theorem_1_6_t_one` | [`TwoRadonPairs.lean`](TransversalEquipartitions/TwoRadonPairs.lean) |
| Theorem 1.6, `t = −1` and `(t, s) = (1, 1)` | `theorem_1_6_t_neg_one`, `theorem_1_6_three` | [`RadonPairs.lean`](TransversalEquipartitions/RadonPairs.lean) |
| Theorem 1.6, convex sets | `theorem_1_6_convex`, `theorem_1_6_t_zero_convex`, `theorem_1_6_t_one_convex` | [`TwoRadonPairs.lean`](TransversalEquipartitions/TwoRadonPairs.lean) |
| Theorem 1.6, `t = −1` and `(t, s) = (1, 1)`, convex sets | `theorem_1_6_t_neg_one_convex`, `theorem_1_6_three_convex` | [`Convex.lean`](TransversalEquipartitions/Convex.lean) |
| Theorem 1.7 | `theorem_1_7` | [`TwoRadonPairs.lean`](TransversalEquipartitions/TwoRadonPairs.lean) |
| Theorem 1.8 (Sarkaria, cited) | `theorem_1_8` | [`Sarkaria.lean`](TransversalEquipartitions/Sarkaria.lean) |
| Theorem 1.9 | `theorem_1_9`, `theorem_1_9_t_zero`, `theorem_1_9_t_one` | [`TwoRadonPairs.lean`](TransversalEquipartitions/TwoRadonPairs.lean) |
| Theorem 1.9, `t = −1` and `(t, s) = (1, 1)` | `theorem_1_9_t_neg_one`, `theorem_1_9_three` | [`RadonPairs.lean`](TransversalEquipartitions/RadonPairs.lean) |
| Text after Theorem 1.9, `d + 4` points | `two_radon_pairs` | [`RadonPairs.lean`](TransversalEquipartitions/RadonPairs.lean) |
| Proposition 2.1(i) | `proposition_2_1_i` | [`GaleDuality.lean`](TransversalEquipartitions/GaleDuality.lean) |
| Proposition 2.1(ii) | `proposition_2_1_ii` | [`GaleDuality.lean`](TransversalEquipartitions/GaleDuality.lean) |
| Proposition 2.2 | `proposition_2_2`, `proposition_2_2_finset` | [`Finite.lean`](TransversalEquipartitions/Finite.lean) |
| Lemma 3.1 | `lemma_3_1`, `radonForm_of_linearPiercing`, `linearPiercing_of_radonForm` | [`Reductions.lean`](TransversalEquipartitions/Reductions.lean) |
| Remark 3.2 | `remark_3_2_piercing`, `remark_3_2` | [`Reductions.lean`](TransversalEquipartitions/Reductions.lean) |
| Theorem 3.3, (1) ⇒ (2) ⇒ (3) | `theorem_3_3_radon_piercing`, `theorem_3_3` | [`Reductions.lean`](TransversalEquipartitions/Reductions.lean) |
| Theorem 3.3, (2) ⇒ (3) | `theorem_3_3_piercing_equipart` | [`Piercing.lean`](TransversalEquipartitions/Piercing.lean) |
| Remark 3.4 | `remark_3_4` | [`AvisRamos.lean`](TransversalEquipartitions/AvisRamos.lean) |
| Theorem 4.1 | `theorem_4_1` | [`RadonPairs.lean`](TransversalEquipartitions/RadonPairs.lean) |
| Proposition 4.2 (Simon, cited) | `proposition_4_2` | [`RadonPairs.lean`](TransversalEquipartitions/RadonPairs.lean) |
| Proposition 5.3, maps on the whole product | `proposition_5_3`, `exists_nonfree_homotopy` | [`NonfreeHomotopy.lean`](TransversalEquipartitions/NonfreeHomotopy.lean) |
| Remark 5.4, maps on the whole product | `remark_5_4` | [`NonfreeHomotopy.lean`](TransversalEquipartitions/NonfreeHomotopy.lean) |
| Proposition 5.3, maps on the non-free part | `proposition_5_3_a`, `exists_nonfree_homotopy_on` | [`NonfreeHomotopy.lean`](TransversalEquipartitions/NonfreeHomotopy.lean) |
| Remark 5.4, maps on the non-free part | `remark_5_4_a` | [`NonfreeHomotopy.lean`](TransversalEquipartitions/NonfreeHomotopy.lean) |
| Lemma 5.2, the moment-curve reference and its degree | `exists_lemma_5_2_map`, `lemma_5_2` | [`DegreeReference.lean`](TransversalEquipartitions/DegreeReference.lean) |
| Equation (5.1), degree congruence modulo eight | `equation_5_1` | [`DegreeCongruence.lean`](TransversalEquipartitions/DegreeCongruence.lean) |
| Equation (5.2), degree of the product lift | `equation_5_2` | [`DegreeLiftDegree.lean`](TransversalEquipartitions/DegreeLiftDegree.lean) |
| Equation (5.3), vanishing of the equatorial degree | `equation_5_3` | [`DegreeCongruence.lean`](TransversalEquipartitions/DegreeCongruence.lean) |
| Degree contradiction in the proof of Theorem 5.1 | `exists_zero_of_degree_computations` | [`DegreeComputations.lean`](TransversalEquipartitions/DegreeComputations.lean) |
| Theorem 5.1 | `theorem_5_1` | [`TwoRadonPairs.lean`](TransversalEquipartitions/TwoRadonPairs.lean) |
| Proposition 6.2(b) | `proposition_6_2_b`, `TopComb.Dihedral.exists_joinHomotopy_unshielded` | [`NonfreeHomotopy.lean`](TransversalEquipartitions/NonfreeHomotopy.lean) |
| Proposition 6.2(a) | `proposition_6_2_a`, `TopComb.Dihedral.exists_joinHomotopy_nonFreePart` | [`NonfreeHomotopy.lean`](TransversalEquipartitions/NonfreeHomotopy.lean) |
| Proposition 6.2, (a) and (b) | `proposition_6_2` | [`NonfreeHomotopy.lean`](TransversalEquipartitions/NonfreeHomotopy.lean) |
| Remark 6.3 | `remark_6_3`, `remark_6_3_a` | [`NonfreeHomotopy.lean`](TransversalEquipartitions/NonfreeHomotopy.lean) |
| Proposition 6.5 | `proposition_6_5` | [`Proposition65.lean`](TransversalEquipartitions/Proposition65.lean) |
| Proposition 6.5, shielded maps | `proposition_6_5_shielded` | [`Proposition65.lean`](TransversalEquipartitions/Proposition65.lean) |
| Proposition 6.6 and the zero count following it | `proposition_6_6` | [`Proposition66.lean`](TransversalEquipartitions/Proposition66.lean) |
| Proposition 6.7, exact initial join map | `proposition_6_7`, `proposition_6_7_shielded` | [`TransverseHomotopy.lean`](TransversalEquipartitions/TransverseHomotopy.lean) |
| Proposition 6.7, globally smooth homotopy | `proposition_6_7_smooth` | [`TransverseHomotopyCutoff.lean`](TransversalEquipartitions/TransverseHomotopyCutoff.lean) |
| Proposition 6.7 starting with the extension of Proposition 6.6 | `proposition_6_7_of_proposition_6_6` | [`Proposition67.lean`](TransversalEquipartitions/Proposition67.lean) |
| Zero manifold in the proof of Theorem 6.1 | `IsTransverseJoinHomotopy.isCompact_zeroBand`, `IsTransverseJoinHomotopy.exists_zeroManifold` | [`TransverseHomotopy.lean`](TransversalEquipartitions/TransverseHomotopy.lean) |
| Theorem 6.1 | `theorem_6_1` | [`TwoRadonPairs.lean`](TransversalEquipartitions/TwoRadonPairs.lean) |
| Proposition 7.1 | `proposition_7_1`, `proposition_7_1_of_le` | [`TopReduction.lean`](TransversalEquipartitions/TopReduction.lean) |

**Not formalized.** The general manifold form of Theorem 5.5 needs a version of the equivariant
degree congruence for general actions. The cited Theorem 6.4 needs the full `D₄`-equivariant CW
structure of the join. The remaining cases of Propositions 5.3, 6.2 and 6.5 and Remarks 5.4 and 6.3
need the connectivity and parity arguments described under "Differences from the paper". The
approximation from finite point sets to measures in Section 1.1 is unused by the formal proofs.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| Euclidean space | `Pt` | [`Defs.lean`](TransversalEquipartitions/Defs.lean) |
| affine relation | `TopComb.Gale.IsAffRel` | [`Convex/Gale.lean`](../../lib/TopComb/Convex/Gale.lean) |
| Gale transform | `TopComb.Gale.IsGaleDual` | [`Convex/Gale.lean`](../../lib/TopComb/Convex/Gale.lean) |
| Radon pair | `IsRadonPair` | [`Defs.lean`](TransversalEquipartitions/Defs.lean) |
| minimal Radon pair | `IsMinRadonPair` | [`Defs.lean`](TransversalEquipartitions/Defs.lean) |
| Radon pair for a continuous map, minimal | `IsRadonPairFor`, `IsMinRadonPairFor` | [`RadonPairs.lean`](TransversalEquipartitions/RadonPairs.lean) |
| `χ(KG^r(F)) ≤ m` for sets of vertices | `TopComb.FamilyColorable`, `TopComb.kneserGraph` | [`Kneser/Family.lean`](../../lib/TopComb/Kneser/Family.lean) |
| `χ(KG^r(F)) ≤ m` for families of sets | `KGColorable` | [`Piercing.lean`](TransversalEquipartitions/Piercing.lean) |
| hyperplanes piercing a family | `Pierces` | [`Piercing.lean`](TransversalEquipartitions/Piercing.lean) |
| open orthant `H_1^± ∩ ⋯ ∩ H_k^±` | `orthant` | [`Piercing.lean`](TransversalEquipartitions/Piercing.lean) |
| equipartition of a finite set | `IsPointEquipartition` | [`Piercing.lean`](TransversalEquipartitions/Piercing.lean) |
| `D_4`-map `(Sⁿ)² → U₂^{⊕m} ⊕ V₂` | `TopComb.Dihedral.IsD4Map` | [`Index/Dihedral/Basic.lean`](../../lib/TopComb/Index/Dihedral/Basic.lean) |
| non-free part `(Sⁿ)²_{>1}` | `NonFree` | [`NonfreeHomotopy.lean`](TransversalEquipartitions/NonfreeHomotopy.lean) |
| `D_4`-map `(Sⁿ)²_{>1} → U₂^{⊕m} ⊕ V₂` on the non-free part | `TopComb.Dihedral.IsD4MapOn` | [`Index/Dihedral/NonfreePart.lean`](../../lib/TopComb/Index/Dihedral/NonfreePart.lean) |
| join `J(f)` of a map on `(Sⁿ)²` | `TopComb.Dihedral.joinMap` | [`Index/Dihedral/Join.lean`](../../lib/TopComb/Index/Dihedral/Join.lean) |
| non-free part `(Sⁿ)^{*2}_{>1}` of the join | `TopComb.Dihedral.joinNonFreePart` | [`Index/Dihedral/NonfreePart.lean`](../../lib/TopComb/Index/Dihedral/NonfreePart.lean) |
| `D_4`-homotopy of joins, nonzero on the non-free part | `TopComb.Dihedral.IsJoinHomotopy` | [`Index/Dihedral/HomotopyData.lean`](../../lib/TopComb/Index/Dihedral/HomotopyData.lean) |
| `2c`-skeleton `[(S^c)^{*2}]^{(2c)}` of the join | `TopComb.Dihedral.joinSkeleton` | [`Index/Dihedral/JoinCount.lean`](../../lib/TopComb/Index/Dihedral/JoinCount.lean) |
| zeros `J(G)^{-1}(0)` of the join | `TopComb.Dihedral.joinZeros` | [`Index/Dihedral/JoinCount.lean`](../../lib/TopComb/Index/Dihedral/JoinCount.lean) |
| `Δ(m,k) ≤ c` and `Δ(m,k)` | `PointEquipartProp`, `pointDelta` | [`Piercing.lean`](TransversalEquipartitions/Piercing.lean) |
| statement (2) of Lemma 3.1 and of Theorem 3.3 | `LinearPiercing`, `AffinePiercing` | [`Piercing.lean`](TransversalEquipartitions/Piercing.lean) |
| no set of `F` in `σ_1^± ∩ ⋯ ∩ σ_k^±` | `AvoidsFamily` | [`Piercing.lean`](TransversalEquipartitions/Piercing.lean) |
| statement (1) of Lemma 3.1 and Theorem 3.3 | `RadonForm` | [`Piercing.lean`](TransversalEquipartitions/Piercing.lean) |
| `U(m,k)` | `U` | [`RadonPairs.lean`](TransversalEquipartitions/RadonPairs.lean) |
| the statement in Proposition 7.1 | `TopRadonForm` | [`TopReduction.lean`](TransversalEquipartitions/TopReduction.lean) |
| simplicial complex and realization | `TopComb.Cx`, `TopComb.Cx.space` | [`Prescribable/Defs.lean`](../../lib/TopComb/Prescribable/Defs.lean) |

**Gale transforms.** `TopComb.Gale.IsGaleDual a b` says that the coordinate rows of `b` are
linearly independent and span exactly the affine relations of `a`. The library proves existence
for every centered spanning configuration. A minimal Radon pair consists of disjoint labeled
vertex sets whose convex hulls meet, and no proper subset of either side has that property.

**Polytopes and hyperplanes.** A polytope is given by a finite set of points in
`Pt d = EuclideanSpace ℝ (Fin d)` and is its convex hull. A hyperplane is given by a normal
`u ≠ 0` and an offset `c`, with equation `⟪u, z⟫ = c`; `k` hyperplanes are a map
`H : Fin k → Pt d × ℝ`, not necessarily injective. Theorem 1.2 quantifies over `d` finite
families of these vertex sets; intersection of two polytopes means nonempty intersection of their
convex hulls. Theorems 1.5 and 1.6 and statement (2) of Lemma 3.1 and Theorem 3.3 take a family
indexed by a finite type, so a polytope may occur several times.

**Kneser hypergraphs.** `TopComb.FamilyColorable r m F` assigns to each member of a family `F`
of vertex sets a natural-number color less than `m` such that no `r` pairwise disjoint members
have one color. For `r = 2` and nonempty members, `TopComb.familyColorable_two_iff` identifies
this with `m`-colorability of the Kneser graph. `KGColorable r m K` colors the indices of an
indexed family `K` of sets in the same way; `r` indices whose sets are pairwise disjoint do not
all get the same color. The hypothesis `χ(KG^8(F)) = 1` of Theorem 1.7, that no eight members are
pairwise disjoint, is `KGColorable 8 1`.

**Orthants and `Δ(m,k)`.** A sign pattern is `s : Fin k → Bool`; `orthant H s` is the open
orthant on the positive side of `H t` where `s t = true` and on the negative side otherwise.
`IsPointEquipartition H X` says that `2^k · |X ∩ orthant H s| ≤ |X|` for every `s`, and
`pointDelta m k` is the least `c` with `PointEquipartProp m k c`; it is finite by Theorem 1.3.

**Radon pairs avoiding a family.** `k` pairs are two maps `σ τ : Fin k → Finset _`, with
`σ_t^+ = σ t` and `σ_t^- = τ t`. In `RadonForm`, a linear map `Δ_{n−1} → ℝ^d` is given by the
images `a : Fin n → Pt d` of the vertices `[n] = Fin n`. A continuous map `f : Δ_n → ℝ^d` is a
function `(Fin (n + 1) → ℝ) → Fin d → ℝ` that is continuous on `TopComb.Simplex n`; the simplex
`Δ_n` has the vertex set `Fin (n + 1)`. In Theorem 1.9 and Proposition 7.1, whose simplex is
`Δ_{n−1}` with vertex set `[n]`, the paper's `n` is therefore `n + 1` in Lean: the bound
`n ≥ d + 3m/2 + 2` of Theorem 1.9 reads `2d + 3m + 4 ≤ 2(n + 1)`, and `n ≥ d + c + 2` of
Proposition 7.1 reads `d + c + 1 ≤ n`.

**Complexes.** `TopComb.Cx N` records the nonempty faces on `Fin (N + 1)`. Its realization is the
union of the corresponding closed faces of the standard simplex. The empty face is implicit, and
does not contribute points to the realization.

**Propositions 5.3 and 6.2, Remarks 5.4 and 6.3.** The paper's modules `U₂^{⊕m} ⊕ V₂`,
`V₂ = (ℝ^{d+1})²`, are written with `e = d + 1`, and the statements hold for every `e`; `e = 0`
is the case `d = −1` of Remarks 5.4 and 6.3, in which `V₂` is omitted. A `D_4`-map is a pair
`(f, g)` with `TopComb.Dihedral.IsD4Map f g`: `f` takes values in functions on `(ℤ/2)²` with
coordinate sum zero (`U₂^{⊕m}`), `g` in `(ℝ^e)²`. The homotopies of `proposition_5_3` and
`remark_5_4` take values in the Walsh coordinates `TopComb.Dihedral.Crd m e` of `U₂^{⊕m} ⊕ V₂`,
where the maps are `TopComb.Dihedral.coordMap f g`; those of `proposition_6_2_b` and
`remark_6_3` take values in `W₂ ⊕ U₂^{⊕m} ⊕ V₂` (`TopComb.Dihedral.IsJoinHomotopy`).
The join `(Sⁿ)^{*2}` is the unit sphere `‖z₀‖² + ‖z₁‖² = 1` of `ℝ^{n+1} × ℝ^{n+1}`, with
`z = (cos(πμ/2) y₁, sin(πμ/2) y₂)` as in Section 6.1, and
`J(f)(z) = (‖z₀‖² − ‖z₁‖², ‖z₀‖‖z₁‖ f(ẑ₀, ẑ₁))` (`TopComb.Dihedral.joinMap`); its `W₂`
coordinate is the paper's `(cos²(πμ/2) − 1/2, sin²(πμ/2) − 1/2)` up to the factor 2. Its non-free
part `TopComb.Dihedral.joinNonFreePart` consists of the points with `z₀ = 0`, `z₁ = 0` or
`z₁ = ±z₀`. A `D_4`-map on the non-free part (`TopComb.Dihedral.IsD4MapOn`, in
`proposition_6_2_a` and `remark_6_3_a`) is a pair `(f, g)` with the conditions of
`TopComb.Dihedral.IsD4Map` required only on `(Sⁿ)²_{>1}`; its values elsewhere play no role. The
homotopy of `proposition_6_2_a` is continuous, `D_4`-equivariant and nonzero on
`[0, 1] × (Sⁿ)^{*2}_{>1}`. Such a map extends to a `D_4`-map on the whole product by
`|u|² f(û, û) + |w|² f(ŵ, −ŵ)`, `u = (x₀ + x₁)/2`, `w = (x₀ − x₁)/2`
(`TopComb.Dihedral.nonFreeExt`, `TopComb.Dihedral.isD4Map_nonFreeExt`), which agrees with it on
the non-free part, and whose join agrees with its join on the non-free part of the join.
`proposition_6_2` states parts (a) and (b) together.

**Proposition 6.5.** Here `m = 2^s` and `c = 3·2^{s−1}`. The paper's map `G : (S^c)² → U₂^{⊕m}`
is a pair `(f, g)` with `TopComb.Dihedral.IsD4Map f g`, `g` with values in `(ℝ^0)²`, and `J(G)` is
`TopComb.Dihedral.joinMap f g` (see the previous paragraph); the factor 2 in its `W₂` coordinate
changes neither its zeros nor the local homeomorphism condition. The top cells of the `D_4`-CW
structure of Theorem 6.4 (Theorem 3.11 of arXiv:1509.02959) are the eight open sectors
`{0 < ±x₀ < ±y₀}` and `{0 < ±y₀ < ±x₀}` of the join, where `x₀`, `y₀` are the first coordinates
of `z₀`, `z₁`; they form one free orbit, and all other cells have dimension at most `2c`. The
`2c`-skeleton is therefore the set `TopComb.Dihedral.joinSkeleton c` of points of the join with
`x₀ y₀ (x₀² − y₀²) = 0`, and "non-vanishing on `[(S^c)^{*2}]^{(2c)}`" is non-vanishing there. The
zero set `J(G)^{-1}(0)` is `TopComb.Dihedral.joinZeros f g`, its number of points `Set.ncard`,
and "local homeomorphism at each zero" is `IsLocalHomeomorphOn` for `J(G)` on the join
`{z | jn z = 1}` with values in `W₂ ⊕ U₂^{⊕m}`, on the set of zeros.

## Differences from the paper

**Theorems 1.1 and 1.2.** `theorem_1_1`, `theorem_1_2` and `theorem_1_2_convex` assume `d ≥ 1`,
as the paper implicitly does; in dimension zero there is no nonzero hyperplane normal. This
convention is confirmed by the author.

**Theorems 1.2, 1.5 and 1.6 for convex sets.** The paper extends these theorems to compact convex
sets by approximation. `theorem_1_2_convex`, `theorem_1_5_convex`, `theorem_1_6_convex` and its
cases `theorem_1_6_t_neg_one_convex`, `theorem_1_6_three_convex`, `theorem_1_6_t_zero_convex` and
`theorem_1_6_t_one_convex` hold for finite families of convex sets, without compactness.

**Section 1.1, measures and point sets.** The paper notes that approximation arguments show the
problems for finite point sets and for finite Borel measures to be equivalent.
`pointEquipartProp_of_equipartPropK` proves the direction used for Theorem 1.4(v)–(vi): common
equipartitions of any `m` absolutely continuous probability measures on `ℝ^c` give common
equipartitions of any `m` finite point sets, for `c ≥ 1` (in dimension zero there is no nonzero
hyperplane normal). This version is confirmed by the author.

**Text after Theorem 1.9.** The paper speaks of two partitions `A ⊔ B` and `C ⊔ D` of `d + 4`
points of `ℝ^d` with intersecting convex hulls whose four intersections have at most
`(d + 4)/4` points. `two_radon_pairs` gives two Radon pairs `(A, B)` and `(C, D)` with this
property; the sides of a Radon pair are disjoint but need not cover all points. This reading is
confirmed by the author.

**Proposition 2.1(i).** `proposition_2_1_i` is stated for any labeled configurations
satisfying `TopComb.Gale.IsGaleDual`, without separate affine-spanning or coordinate-dimension
hypotheses on the original configuration. The printed definition reads `B⁻ = {b_j : j ∈ I⁺}`;
the formalization uses the intended `B⁻ = {b_j : j ∈ I⁻}`. This reading is confirmed by the
author.

**Proposition 2.2.** `proposition_2_2` uses an indexed finite configuration, so repeated points
are allowed. It and `proposition_2_2_finset` assume `d ≥ 1`, as the paper implicitly does; the
hyperplane has a nonzero normal. This convention is confirmed by the author.

**Lemma 3.1.** Statement (1) is printed for a fixed `d`. Its use in (1) ⇒ (2) needs the
dimension `n − c − 2`, which depends on the family, so `lemma_3_1` and
`linearPiercing_of_radonForm` assume (1) for all `d ≥ 1`; `radonForm_of_linearPiercing` gives (1)
for each `d`. This reading is confirmed by the author.

**Theorem 3.3.** As in Lemma 3.1, `theorem_3_3_radon_piercing` and `theorem_3_3` assume
statement (1) for all `d ≥ 1`. The implication (2) ⇒ (3) (`theorem_3_3_piercing_equipart`) is as
printed. This reading is confirmed by the author.

**Remark 3.4.** `remark_3_4` takes statement (1) for all `d ≥ 1`, as `theorem_3_3` does, and
states the conclusion `c ≥ ⌈(2^k − 1)m/k⌉` as `(2^k − 1)m ≤ kc`. The tightness of Theorems 1.6
and 1.9 is its case `k = 2`. This reading is confirmed by the author.

**Equations (5.1)–(5.3).** The targets use the Euclidean norm on the orthant coordinates of
`U₂ᵐ` and the two normal blocks. The equivariant homotopy from Proposition 5.3 gives the
Kushkuley–Balanov congruence in (5.1). For (5.2), the degree of the lift equals the degree of the
reference up to the sign from independent orientations. The proof uses excision around the
equatorial fibre and the degree of the product with the identity on the normal factor. Both
signs give residue `4` modulo `8` for the moment-curve reference of Lemma 5.2. For (5.3),
the inclusion of the product of equators is nullhomotopic.

**Propositions 5.3 and 6.2(b), Remarks 5.4 and 6.3.** The paper states Proposition 5.3 for
`m ≥ 1`, and Remark 5.4, Proposition 6.2 and Remark 6.3 for `m ≥ 2`, with `c = ⌈3m/2⌉`; the
homotopy is built cell by cell, using that `U^± ∖ {0}` is highly connected. In
`proposition_5_3` and `remark_5_4` the maps are defined and `D_4`-equivariant on the whole product
`(Sⁿ)²` and nonzero on its non-free part (`NonFree`), and the homotopy is defined and equivariant
on the whole product and nonzero on the non-free part; the paper's maps in Proposition 5.3 and
Remark 5.4 are defined on the non-free part only. The formal proof applies avoidance for the
finite group to the linear homotopy in the swap-fixed part of the target, of dimension `2m + e`,
which needs `N + 1 < 2m + e` for the domain `(Sᴺ)²` (`exists_nonfree_homotopy`). With this
dimension count, `proposition_5_3` holds for `m ≥ 2`, and `remark_5_4`, `proposition_6_2_b` and
`remark_6_3` hold for `m ≥ 4`. Proposition 5.3 for `m = 1` and Remark 5.4, Proposition 6.2(b)
and Remark 6.3 for `m = 2, 3` are not formalized. The proofs of Theorems 5.1 and 6.1 do not use
these results. This version is confirmed by the author.

**Proposition 6.2(a).** `proposition_6_2_a` is stated, as printed, for `D_4`-maps defined on the
non-free part only (`TopComb.Dihedral.IsD4MapOn`), and holds for `m ≥ 4` (printed `m ≥ 2`), the
range of Proposition 6.2(b) above; `remark_6_3_a` is its case `e = 0`. Proposition 6.2(a) for
`m = 2, 3` is not formalized. This range is confirmed by the author.

**Proposition 5.3 and Remark 5.4 for maps on the non-free part.** `proposition_5_3_a` and
`remark_5_4_a` are stated, as printed, for `D_4`-maps defined on the non-free part only, with the
homotopy continuous, equivariant and nonzero on `[0, 1] × (Sᴺ)²_{>1}`. They hold in the ranges of
`proposition_5_3` and `remark_5_4` above: `m ≥ 2` (printed `m ≥ 1`) and `m ≥ 4` (printed
`m ≥ 2`). Proposition 5.3 for `m = 1` and Remark 5.4 for `m = 2, 3` are not formalized.

**Proposition 6.5.** The paper states Proposition 6.5 for `s ≥ 1`. Its proof joins `J(G)` to
the join of a reference map by the homotopy of Remark 6.3, which the formalization provides for
`m ≥ 4` (see above); so `proposition_6_5` holds for `s ≥ 2`. `proposition_6_5_shielded` holds
for all `s ≥ 1` under the additional hypothesis that `f` satisfies the sign condition
`TopComb.Dihedral.IsShielded f` on the diagonal: for every `x` and every `U₂`-component `r` of
`f(x, x)`, `r_{(0,0)} + r_{(1,1)} − r_{(0,1)} − r_{(1,0)} ≥ 0` (this is `0 ≤ walsh11 r`), which the
test map in the proofs of Theorems 5.1 and 6.1 satisfies (`TopComb.walsh11_familyMap_nonneg`);
under this condition the formal proof joins `J(G)` to the reference map without the dimension
count. Proposition 6.5 for `s = 1` without the sign condition is not formalized. This range is
confirmed by the author.

**Proposition 6.6.** Smoothness of the product map is witnessed by an ambient Walsh-coordinate
extension. The join has surjective derivative on its zero set, expressed by adjoining the scalar
equation `jn = 1`. The approximating map keeps the sign condition on the diagonal, which gives
the odd orbit count for every `s ≥ 1`, including `m = 2`.

**Proposition 6.7.** `proposition_6_7` uses the non-free-locus homotopy for `m ≥ 4`.
`proposition_6_7_shielded` uses the shielded homotopy, including `m = 2` as needed for the paper's
test maps. Both keep the exact joined map at time zero and are smooth wherever the two join
factors are nonzero. This region contains the entire zero set. The radial formula in (6.2)
contains the factor `‖z₀‖ ‖z₁‖`, which can fail to be differentiable on a join axis.
`proposition_6_7_smooth` gives an everywhere-smooth homotopy starting at a cutoff of the joined
map. The cutoff keeps the norm-difference coordinate and agrees with the joined map in a
neighborhood of every zero. The zero set in the closed time interval is a compact smooth
one-manifold whose boundary is precisely its intersection with time zero.
`proposition_6_7_of_proposition_6_6` uses a smooth representative of (6.3) obtained by cutting
off the normalized projection near the axes. It agrees with (6.3) near the zeros and preserves
the shielding sign and transversality of the joined map.

**Theorem 6.1.** The printed hypothesis reads `n ≥ d + 3·2^{t−1} + 1`; the formalization uses the
intended `n ≥ d + 3·2^{s−1} + 1` (`theorem_6_1`), the bound of Theorem 1.9 for `t = 0`. This
reading is confirmed by the author.

**Proposition 7.1.** The proof derives `c ≥ m` from the hypothesis by Theorem 3.3 and the bound
of Avis and Ramos, which needs the hypothesis for all `d ≥ 1` (see Lemma 3.1). `proposition_7_1`
assumes the hypothesis for all `d ≥ 1` and gives the conclusion for all `d ≥ 1`;
`proposition_7_1_of_le` gives it for a single `d` under the assumption `m ≤ c`. This reading is
confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| `k` Radon pairs avoiding a family, any parity witness | `TopComb.exists_radonPairs_of_admissibleOdd` | [`Tverberg/MultiRadon.lean`](../../lib/TopComb/Tverberg/MultiRadon.lean) |
| Piercing polytopes gives piercing finite convex families | `AffinePiercing.convex`, `exists_inner_polytopes` | [`Convex.lean`](TransversalEquipartitions/Convex.lean) |
| Theorem 1.7 for finite families of convex sets | `theorem_1_7_convex` | [`TwoRadonPairs.lean`](TransversalEquipartitions/TwoRadonPairs.lean) |
| Proposition 6.5 for every `e`; free orbits after Proposition 6.6 | `TopComb.Dihedral.exists_odd_ncard_joinZeros` | [`Index/Dihedral/OddOrbits.lean`](../../lib/TopComb/Index/Dihedral/OddOrbits.lean) |
| The same for shielded maps, every `s ≥ 1` | `TopComb.Dihedral.exists_odd_ncard_joinZeros_of_isShielded` | [`Index/Dihedral/OddOrbits.lean`](../../lib/TopComb/Index/Dihedral/OddOrbits.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb.Convex.Gale` for coordinate rows, affine relations, the existence of Gale transforms,
  and `IsGaleDual.affRel_iff_exists_inner`;
* `TopComb.Kneser.Family`, `TopComb.Kneser.Complex` and `TopComb.Kneser.Sarkaria` for family
  colorings, forbidden-face complexes, and Sarkaria's theorem `TopComb.sarkaria`;
* `TopComb.Tverberg.MultiRadon` for `k` Radon pairs avoiding a family
  (`TopComb.exists_radonPairs_of_admissibleOdd`), which rests on the Fadell–Husseini criterion of
  `TopComb.Index.Products` and the parity lemma `TopComb.Dickson.admissibleOdd_mlvz`;
* `TopComb.Tverberg.MultiRadonDihedral` for two Radon pairs avoiding a family
  (`TopComb.exists_two_radonPairs_dihedral`), which rests on the `D_4` zero theorem
  `TopComb.Dihedral.exists_zero` of `TopComb.Index.Dihedral` for the parameters
  `TopComb.Dihedral.Admissible m c`;
* `TopComb.Index.Dihedral.UnshieldedHomotopy` for the equivariant homotopy on the non-free part of
  the join (`TopComb.Dihedral.exists_joinHomotopy_unshielded`,
  `TopComb.Dihedral.exists_joinHomotopy_unshielded_fst`), for Propositions 5.3 and 6.2(b) and
  Remarks 5.4 and 6.3;
* `TopComb.Index.Dihedral.NonfreePart` for `D_4`-maps on the non-free part, their equivariant
  extension to the whole product and the homotopy of their joins
  (`TopComb.Dihedral.exists_joinHomotopy_nonFreePart`), for Propositions 5.3 and 6.2(a) and
  Remarks 5.4 and 6.3 for maps on the non-free part;
* `TopComb.Index.EquivHopf.Spheres` for the Kushkuley–Balanov congruence on products of spheres,
  `TopComb.Index.DegreeExcision` and `TopComb.Index.ProductDegree` for the product lift, and
  `TopComb.Index.SphereDegree` for the equatorial restriction;
* `TopComb.MassPartition.MomentCurve.StandardDegree` for the degree of the reference map in
  Lemma 5.2;
* `TopComb.Index.Dihedral.OddOrbits` for Proposition 6.5
  (`TopComb.Dihedral.exists_odd_ncard_joinZeros`,
  `TopComb.Dihedral.exists_odd_ncard_joinZeros_of_isShielded`), which rests on the relative
  degree argument on the top cell `θ₀` (`TopComb.Index.Dihedral.Theta0`), the count of zeros
  over the eight top cells (`TopComb.Index.Dihedral.JoinCount`) and the reference map of
  `TopComb.MassPartition.MomentCurve.Reference`;
* `TopComb.Index.Dihedral.SmoothApprox` and `TopComb.Index.Dihedral.TransversePerturb` for smooth
  equivariant approximation and parametric transversality in Propositions 6.6 and 6.7, and
  `TopComb.Manifold.RegularFiber` and `TopComb.Manifold.RegularZeroCobordism` for the isolated zeros
  and the one-dimensional zero manifold;
* `TopComb.MassPartition.MomentCurve.Curve` and `TopComb.MassPartition.MomentCurve.AvisRamos` for
  the moment curve, the roots of hyperplanes along it and the hyperplanes as points of `ℝ^{c+1}`
  (`momentCurve`, `curveRoots`, `exists_root_between`, `hypPoint`), and the limit of
  equipartitions of smoothed measures (`tendsto_cond_ball_orthant`, with `smoothMeasure` of
  `TopComb.MassPartition.Masses`);
* `TopComb.MassPartition.OddEquiparting` for `Δ(2, 3) = 5` and `Δ(4, 3) = 10` for masses
  (`TopComb.MassPartition.massDelta_two_three`, `TopComb.MassPartition.massDelta_four_three`;
  Theorem 1.6 of arXiv:1509.02959), which rests on the counts of equiparting matrices
  (`TopComb.Combinatorics.GrayCode{,Count,Enum,Table,Values}`), the reference maps for `k`
  hyperplanes (`TopComb.MassPartition.MomentCurve.ReferenceK*`) and the degree argument for maps
  equivariant under the hyperoctahedral group (`TopComb.Index.Hyperoctahedral`);
* Mathlib's finite-dimensional linear algebra, finite sets, convex hulls and convex halfspaces.

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also replays the library modules
behind Theorems 4.1, 5.1 and 6.1, Proposition 6.5 and the moment curve:
`TopComb.Tverberg.MultiRadon`, `TopComb.Tverberg.MultiRadonDihedral`,
`TopComb.Obstruction.DegreeCalculus`, `TopComb.Index.EquivHopf.{Cylinder,Spheres}`,
`TopComb.Index.{DegreeExcision,ProductDegree}`, `TopComb.MassPartition.WkDegree`,
and the modules of `TopComb/Index/Dihedral/` and
`TopComb/MassPartition/MomentCurve/`, and the library modules behind Theorem 1.4(v)–(vi):
`TopComb.MassPartition.{Masses,TestMap,OddEquiparting}`,
`TopComb/Combinatorics/GrayCode{,Count,Enum,Table,Values}.lean` and
`TopComb/Index/Hyperoctahedral/` but `TargetSigns.lean`.
[`verification.log`](verification.log) is the output of a run. The shared library statements are
checked in [`Gale.lean`](../../lib/Audit/Gale.lean), [`Kneser.lean`](../../lib/Audit/Kneser.lean),
[`Tverberg.lean`](../../lib/Audit/Tverberg.lean), [`Dihedral.lean`](../../lib/Audit/Dihedral.lean),
[`DihedralNonfreePart.lean`](../../lib/Audit/DihedralNonfreePart.lean),
[`EquivHopf.lean`](../../lib/Audit/EquivHopf.lean),
[`ProductDegree.lean`](../../lib/Audit/ProductDegree.lean),
[`StandardDegree.lean`](../../lib/Audit/StandardDegree.lean),
[`MomentCurve.lean`](../../lib/Audit/MomentCurve.lean) and
[`ReferenceK.lean`](../../lib/Audit/ReferenceK.lean).

## Layout

```
TransversalEquipartitions.lean                root module; imports the files below
TransversalEquipartitions/Defs.lean           Radon pairs and minimality
TransversalEquipartitions/Lifting.lean        centered spanning affine lifts
TransversalEquipartitions/GaleDuality.lean    Proposition 2.1
TransversalEquipartitions/Sarkaria.lean       Theorem 1.8
TransversalEquipartitions/Finite.lean         Proposition 2.2
TransversalEquipartitions/Polytopes.lean      Theorems 1.1 and 1.2
TransversalEquipartitions/Piercing.lean       piercing, equipartitions, Δ(m,k), Theorem 3.3
TransversalEquipartitions/Reductions.lean     Lemma 3.1, Remark 3.2, Theorem 3.3
TransversalEquipartitions/RadonPairs.lean     Theorems 4.1, 1.3, 1.5, 1.6, 1.9, Proposition 4.2
TransversalEquipartitions/AvisRamos.lean      Avis–Ramos bound, Remark 3.4, Theorem 1.4(i)
TransversalEquipartitions/TopReduction.lean   Proposition 7.1
TransversalEquipartitions/Convex.lean         Theorems 1.2, 1.5 and 1.6 for convex sets
TransversalEquipartitions/TwoRadonPairs.lean  Theorems 5.1, 6.1, 1.6, 1.7, 1.9, 1.4(ii)–(iv)
TransversalEquipartitions/Measures.lean       measures to point sets, Theorem 1.4(v)–(vi)
TransversalEquipartitions/NonfreeHomotopy.lean Propositions 5.3, 6.2, Remarks 5.4, 6.3
TransversalEquipartitions/DegreeReference.lean moment-curve reference and Lemma 5.2
TransversalEquipartitions/DegreeCoordinates.lean Euclidean targets and dihedral equivariance
TransversalEquipartitions/DegreeCongruence.lean equations (5.1) and (5.3)
TransversalEquipartitions/DegreeProduct.lean product lift and normal coordinates
TransversalEquipartitions/DegreeLiftChart.lean chart formulas near the reference fibre
TransversalEquipartitions/DegreeLiftDegree.lean equation (5.2)
TransversalEquipartitions/DegreeLiftEquivariance.lean equivariance of the product lift
TransversalEquipartitions/DegreeComputations.lean degree contradiction in Theorem 5.1
TransversalEquipartitions/Proposition65.lean  Proposition 6.5
TransversalEquipartitions/Proposition66.lean  Proposition 6.6 and the odd zero count
TransversalEquipartitions/TransverseMap*.lean smooth equivariant maps, skeleton avoidance and zero count
TransversalEquipartitions/TransverseHomotopy*.lean Proposition 6.7 and the zero manifold
TransversalEquipartitions/TransverseJoinCutoff.lean smooth representative of the join map
TransversalEquipartitions/Proposition67.lean  transverse homotopy from the extended map of Proposition 6.6
Audit.lean                                    statements and axiom checks
scripts/verify.sh                             verification of this package
verification.log                              output of a run of scripts/verify.sh
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.
