# Topological methods in zero-sum Ramsey theory

> F. Frick, J. Lehmann Duke, M. McNamara, H. Park-Kaufmann, S. Raanes, S. Simon, D. Thornburgh,
> Z. Wellner, *Topological methods in zero-sum Ramsey theory*, Forum Math. Sigma 13 (2025), e192,
> [arXiv:2310.17065](https://arxiv.org/abs/2310.17065).

This package formalizes every numbered result, with Remark 3.4 for the groups whose order is not
a prime power, together with the unnumbered consequences: Kříž's inequality before Theorem 1.3,
the Erdős–Ginzburg–Ziv theorem for primes after Theorems 1.1, 1.3 and 1.5, before Corollary 1.6
and by the second proof in Section 5, the zero-sum matchings after Theorem 1.3, the homeomorphism
`|Δ_{2,3}| ≅ S¹` of Example 5.2, the identification of chessboard complexes with deleted joins
after Definition 5.1, the deduction of the Erdős–Ginzburg–Ziv theorem from the surjectivity in
Theorem 5.6 and the extension to `(ℤ/p)^k` at the end of Section 5; Theorem 1.4 is proved for
every `n`. The rest is listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`ZeroSumRamsey`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1.1 | `theorem_1_1` | [`BoxSphere.lean`](ZeroSumRamsey/BoxSphere.lean) |
| After Theorem 1.1, EGZ for primes | `egz_prime` | [`BoxSphere.lean`](ZeroSumRamsey/BoxSphere.lean) |
| Theorem 1.2 (Olson) | `theorem_1_2` | [`LinearBox.lean`](ZeroSumRamsey/LinearBox.lean) |
| Before Theorem 1.3, Kříž's inequality | `kriz_inequality`, `TopComb.krizWidth_le_familyChromatic` | [`Kriz.lean`](ZeroSumRamsey/Kriz.lean), [`KrizWidth.lean`](../../lib/TopComb/Kneser/KrizWidth.lean) |
| Theorem 1.3 | `theorem_1_3`, `theorem_1_3_prime`, `exists_disjoint_dvd_sum` | [`Defect.lean`](ZeroSumRamsey/Defect.lean) |
| After Theorem 1.3, zero-sum matchings | `theorem_1_3_matching`, `theorem_1_3_egz` | [`Defect.lean`](ZeroSumRamsey/Defect.lean) |
| Theorem 1.4 (M. Hall) | `theorem_1_4`, `theorem_1_4_prime` | [`Hall.lean`](ZeroSumRamsey/Hall.lean), [`HallZeroSum.lean`](../../lib/TopComb/Combinatorics/HallZeroSum.lean) |
| Theorem 1.5, fractional EGZ | `theorem_1_5` | [`Barycenter.lean`](ZeroSumRamsey/Barycenter.lean) |
| After Theorem 1.5, EGZ for primes from Dirac measures | `bijective_add_of_dirac`, `egz_of_theorem_1_5` | [`Barycenter.lean`](ZeroSumRamsey/Barycenter.lean) |
| Before Corollary 1.6, EGZ for primes from singletons | `bijective_of_isBalanced_singleton`, `egz_of_corollary_1_6` | [`Barycenter.lean`](ZeroSumRamsey/Barycenter.lean) |
| Corollary 1.6, balanced collections | `corollary_1_6` | [`Barycenter.lean`](ZeroSumRamsey/Barycenter.lean) |
| Theorem 1.7, EGZ with constraints | `theorem_1_7` | [`Constraints.lean`](ZeroSumRamsey/Constraints.lean) |
| Theorem 2.3 (Sarkaria, cited) | `theorem_2_3`, `TopComb.exists_zero_of_affine_groupDeletedJoin` | [`LinearBox.lean`](ZeroSumRamsey/LinearBox.lean), [`CompleteBox.lean`](../../lib/TopComb/Kneser/CompleteBox.lean) |
| Theorem 2.4 (cited) | `theorem_2_4` | [`BoxSphere.lean`](ZeroSumRamsey/BoxSphere.lean) |
| Theorem 3.1 | `theorem_3_1` | [`LinearBox.lean`](ZeroSumRamsey/LinearBox.lean) |
| Lemma 3.2 | `lemma_3_2` | [`Stochastic.lean`](ZeroSumRamsey/Stochastic.lean) |
| Proposition 3.3 | `proposition_3_3` | [`Stochastic.lean`](ZeroSumRamsey/Stochastic.lean) |
| Remark 3.4, groups whose order is not a prime power | `remark_3_4` | [`Remark34.lean`](ZeroSumRamsey/Remark34.lean), [`Ozaydin.lean`](../../lib/TopComb/TopObstruction/Ozaydin.lean) |
| Remark 3.5, Kříž's bound `χ(H) ≥ (d + 1)/(p − 1)` | `remark_3_5_kriz` | [`Kriz.lean`](ZeroSumRamsey/Kriz.lean) |
| Remark 3.5, `d ≥ 2p − 2` gives `χ(H) ≥ 3` | `remark_3_5_three_le` | [`Kriz.lean`](ZeroSumRamsey/Kriz.lean) |
| Remark 3.5, example | `remark_3_5` | [`Remark35.lean`](ZeroSumRamsey/Remark35.lean) |
| Remark 3.6, `R(G, 2) ≤ R(G, ℤ/k) ≤ R(G, k)` | `remark_3_6`, `mem_ramseySet_iff`, `ramseySet_nonempty`, `exists_not_zeroSum_of_colorable_two`, `exists_zeroSum_of_not_colorable` | [`Remark36.lean`](ZeroSumRamsey/Remark36.lean) |
| Lemma 4.1 | `lemma_4_1` | [`Defect.lean`](ZeroSumRamsey/Defect.lean) |
| After Definition 5.1, `Δ_{m,n} ≅ [m]^{*n}_Δ` | `remark_5_1`, `remark_5_1_homeomorph` | [`DeletedJoin.lean`](ZeroSumRamsey/DeletedJoin.lean) |
| Example 5.2, faces and `6`-cycle | `example_5_2`, `example_5_2_cycle` | [`Chessboard.lean`](ZeroSumRamsey/Chessboard.lean) |
| Example 5.2, `\|Δ_{2,3}\| ≅ S¹` | `example_5_2_circle` | [`Example52.lean`](ZeroSumRamsey/Example52.lean), [`BierBistellar.lean`](../../lib/TopComb/Simplicial/BierBistellar.lean) |
| Example 5.2, `Δ_{2,3} ≅ [2]^{*3}_Δ ≅ [3]^{*2}_Δ` | `example_5_2_deletedJoin`, `chessboard_swap` | [`DeletedJoin.lean`](ZeroSumRamsey/DeletedJoin.lean) |
| Lemma 5.3 | `lemma_5_3` | [`Lemma53.lean`](ZeroSumRamsey/Lemma53.lean) |
| Theorem 5.4, partial transversals | `theorem_5_4` | [`Hall.lean`](ZeroSumRamsey/Hall.lean) |
| Lemma 5.5 | `lemma_5_5` | [`Barycenter.lean`](ZeroSumRamsey/Barycenter.lean) |
| Section 5, second proof of EGZ for primes | `egz_of_chessboard`, `exists_bijective_add_of_chessboard` | [`Barycenter.lean`](ZeroSumRamsey/Barycenter.lean) |
| Before Theorem 5.6, the surjectivity implies EGZ for `n`, and conversely | `egz_of_forall_surjOn`, `forall_surjOn_iff_egz` | [`DeletedJoin.lean`](ZeroSumRamsey/DeletedJoin.lean) |
| Theorem 5.6 | `theorem_5_6`, `theorem_5_6_prime` | [`Simplicial.lean`](ZeroSumRamsey/Simplicial.lean) |
| End of Section 5, elementary abelian groups | `lemma_5_5_elementary`, `theorem_1_5_elementary`, `corollary_1_6_elementary`, `exists_eq_barycenter_of_elementary`, `exists_shiftCombination_eq_barycenter`, `exists_isBalanced_of_elementary` | [`Barycenter.lean`](ZeroSumRamsey/Barycenter.lean) |

**Not formalized:** the remark after Theorem 2.3 that it is equivalent to the colorful
Carathéodory theorem (informal); the remark after Theorem 2.4 that its `ℤ/2` case is the
Borsuk–Ulam theorem (informal); Remark 3.4 for the groups of prime-power order that are neither
elementary abelian nor `ℤ/4` (cited from Sarkaria, equivariant obstruction theory beyond Özaydin's
theorem); the statement of Remark 3.5 that the condition of Theorem 1.1 coincides with Kříž's
criterion, beyond the implication `remark_3_5_three_le` (informal); the sentences of Remark 3.6
that the first inequality is often strict, that the asymptotics are open, and on the topological
lower bounds (informal); the comparison with Kříž's chain complex at the start of Section 4
(informal); the remarks before Lemma 5.3 on chessboard complexes as orientable pseudomanifolds
and degree theory, and the degree `(p − 1)!` in the printed proof of Lemma 5.3 (cited background
for the printed proof, for which the formal proof uses another argument).

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| Zero-sum hyperedge of a `G`-coloring | `IsZeroSum` | [`Defs.lean`](ZeroSumRamsey/Defs.lean) |
| Box complex `B(H)` | `boxCx` | [`Defs.lean`](ZeroSumRamsey/Defs.lean) |
| Action of `G` by left multiplication | `TopComb.partShift` | [`CompleteBox.lean`](../../lib/TopComb/Kneser/CompleteBox.lean) |
| Deleted join `[m]^{*n}_Δ` of the complex of `m` points (after Definition 5.1) | `pointsDeletedJoin`, `TopComb.PFoldDeletedJoin.IsDeletedFace` | [`DeletedJoin.lean`](ZeroSumRamsey/DeletedJoin.lean), [`PFoldDeletedJoin.lean`](../../lib/TopComb/Index/PFoldDeletedJoin.lean) |
| Deleted join `(Δ_{m−1})^{*n}_Δ` | `TopComb.groupDeletedJoin` | [`CompleteBox.lean`](../../lib/TopComb/Kneser/CompleteBox.lean) |
| `ℂ^⊥[G]` and its representation | `cPerp`, `cPerpRep` | [`Defs.lean`](ZeroSumRamsey/Defs.lean) |
| `S^{2p−3}` with the action of the roots of unity | `rootRep` | [`Defs.lean`](ZeroSumRamsey/Defs.lean) |
| Kneser hypergraph `KG^n(F)` | `kgHyperedges` | [`Defs.lean`](ZeroSumRamsey/Defs.lean) |
| Colorability defect `cd^n(F)` | `TopComb.colorabilityDefect` | [`ColorabilityDefect.lean`](../../lib/TopComb/Kneser/ColorabilityDefect.lean) |
| Chromatic number `χ(H)` | `TopComb.hypergraphChromatic` | [`Box.lean`](../../lib/TopComb/Kneser/Box.lean) |
| Spheres with a free `ℤ/p`-action receiving a map from `B(H)` (Remark 3.5) | `boxSphereDims` | [`Kriz.lean`](ZeroSumRamsey/Kriz.lean) |
| `{y : G → ℝ^c \| ∑ y = 0}` and its representation | `colorPerp`, `colorRep` | [`Kriz.lean`](ZeroSumRamsey/Kriz.lean) |
| Hypergraph and coloring of Remark 3.5 | `remarkH`, `remarkColoring` | [`Remark35.lean`](ZeroSumRamsey/Remark35.lean) |
| Vertices and faces of `(Δ_{N−1})^{*G}_Δ`, `ℂ^⊥[G]` by continuous maps (Remark 3.4) | `DJVertex`, `djFaces`, `cPerpCLE` | [`Remark34.lean`](ZeroSumRamsey/Remark34.lean) |
| Edges of `K_n`, the hypergraph `H_n` (Remark 3.6) | `KEdge`, `copyHypergraph` | [`Remark36.lean`](ZeroSumRamsey/Remark36.lean) |
| `R(G, r)` and `R(G, ℤ/k)` (Remark 3.6) | `ramseyNumber`, `zeroSumRamseyNumber` | [`Remark36.lean`](ZeroSumRamsey/Remark36.lean) |
| Definition 5.1, chessboard complex `Δ_{m,n}` | `chessboard` | [`Chessboard.lean`](ZeroSumRamsey/Chessboard.lean) |
| Geometric realization `\|Δ_{m,n}\|` | `chessboardSpace`, `TopComb.Realization` | [`Chessboard.lean`](ZeroSumRamsey/Chessboard.lean), [`Defs.lean`](../../lib/TopComb/Basic/Defs.lean) |
| `1`-skeleton of a chessboard complex | `chessboardGraph` | [`Chessboard.lean`](ZeroSumRamsey/Chessboard.lean) |
| Simplex `Δ_{n−1}` | `TopComb.simplex` | [`FlagComplex.lean`](../../lib/TopComb/Index/FlagComplex.lean) |
| Boundary and barycenter of `Δ_{n−1}` | `simplexBoundary`, `simplexBarycenter` | [`Chessboard.lean`](ZeroSumRamsey/Chessboard.lean) |
| Measure `μ + j`, actions on rows and columns | `shiftFun`, `rowShift`, `colShift` | [`Chessboard.lean`](ZeroSumRamsey/Chessboard.lean) |
| Simplicial map to `Δ_{n−1}` from a vertex map | `vertexLinearExt` | [`Chessboard.lean`](ZeroSumRamsey/Chessboard.lean) |
| Balanced collection | `IsBalanced` | [`Barycenter.lean`](ZeroSumRamsey/Barycenter.lean) |

**Definitions 2.1 and 2.2: complexes, maps and actions.** A point of a complex on the vertex set
`V × G` is recorded in join coordinates as `x : G → V → ℝ`, with `x ≥ 0` and total mass `1`; its
support is a face. A map on a complex is a function on the ambient space that is continuous on the
complex. A group `G` of order `n` acts by left multiplication on the part index,
`(g • x) h = x (g⁻¹ h)` (`TopComb.partShift`), on the box complex, on the deleted join and on
`G → ℂ`; a map `f` is equivariant if `f (g • x) = ρ g (f x)` for the points `x` of the complex. A
linear map on a complex is the restriction of an `ℝ`-linear map on `G → V → ℝ`; since the vertices
are the basis vectors, these are the simplexwise linear maps. In Theorem 3.1 the maps are the
`ℝ`-linear maps from `G → V → ℝ` to `G → ℂ` with values in `ℂ^⊥[G]` that commute with the action
everywhere, which for linear maps is the same as commuting with it on `B(H)`.

**Box complex.** `boxCx ι H` is the printed `B(H)`: a point `x` lies in it if every transversal
`a` of its supports (`a i ∈ supp (x i)` for all `i`) is a hyperedge. When some part is empty there
is no transversal, so such faces are unconstrained. For the complete `n`-uniform hypergraph on
`[2n − 1]`, `B(H)` contains the deleted join `(Δ_{2n−2})^{*n}_Δ`
(`groupDeletedJoin_subset_boxCx`), and for `n ≥ 3` it is larger; Theorem 1.2 and the
Erdős–Ginzburg–Ziv theorem for primes use only this inclusion. All results are stated for the
printed `B(H)`.

**Spheres and representations.** The group `ℤ/p` is written multiplicatively,
`Multiplicative (ZMod p)`, and `(ℤ/p)^k` as `Multiplicative (Fin k → ZMod p)`. The sphere
`S^{2p−3}` of Theorem 1.1 is the unit sphere of `ℂ^{p−1}` (`EuclideanSpace ℂ (Fin (p − 1))`) on
which `k` multiplies the coordinate `j` by `ζ^{k(j+1)}`, `ζ = e^{2πi/p}` (`rootRep`). For a
representation sphere `S(U)` in Theorem 2.4 and Lemma 4.1, a map to `S(U)` is recorded as a map
to `U ∖ 0`; the two are equivalent by radial projection, as noted before Theorem 2.4.

**Colorings and Kneser hypergraphs.** In Theorem 1.1 a coloring is `c : V → ZMod p` and a
hyperedge `e` is zero-sum if `∑ v ∈ e, c v = 0`; for a general group `G` (Theorem 3.1),
`IsZeroSum c e` asks for an ordering of `e` with product of colors `1`. The Kneser hypergraph
`KG^n(F)` of a set system `F` on `Fin m` has the vertex set `F`; its hyperedges
(`kgHyperedges n F`) are the sets of `n` pairwise disjoint members. In Theorem 1.3 and the
zero-sum matchings, a zero-sum hyperedge is given as `n` distinct pairwise disjoint members
`A i` with `∑ i, c (A i) = 0`.

**Remark 3.5.** The vertex `v_i` is `i : Fin 7`, `A = {1, 2, 3}` and `B = {4, 5, 6}`; the
hyperedges are read as the `3`-element sets `e` with `|e ∩ A| = 2` or `|e ∩ B| = 2`. This reading
is confirmed by the author.

**Remark 3.5, first sentence.** A sphere `S^d` with a free `ℤ/p`-action is, as in Lemma 4.1, the
unit sphere of a real representation `U` of `ℤ/p` of dimension `d + 1` that is free away from `0`,
and a map to `S(U)` is recorded as a map to `U ∖ 0` (`boxSphereDims p H`). `remark_3_5_kriz` shows
that the least such `d` exists and that `χ(H) ≥ (d + 1)/(p − 1)`: a proper `c`-coloring gives the
linear equivariant map `colorBoxMap` from `B(H)` to the sphere of `colorPerp (ℤ/p) c`, of dimension
`(p − 1) c − 1`. This reading is confirmed by the author.

**Remark 3.6.** For a graph `G` on a finite vertex type `W` with `k = |E(G)|` edges, the edges of
`K_n` are the unordered pairs of distinct elements of `Fin n` (`KEdge n`), and the hyperedges of
`H_n` are the images of `E(G)` under the injective maps `W → Fin n` (`copyHypergraph G n`).
`ramseyNumber G r` is the least `n` such that every `r`-coloring of the edges of `K_n` has a
monochromatic copy of `G`; by `mem_ramseySet_iff` these are the `n` for which `H_n` has no proper
`r`-coloring, which is how `χ(H_n) ≥ 3` (`r = 2`) and `χ(H_n) > k` (`r = k`) are read.
`zeroSumRamseyNumber G` is the least `n` such that every `ℤ/k`-coloring of `H_n` has a hyperedge
with color sum `0`. All three numbers exist by the finite Ramsey theorem (`ramseySet_nonempty`).

**Chessboard complexes.** `chessboard R C` is the set of faces on the board `R × C`: the sets of
squares any two of which lie in different rows and different columns, the empty face included
(simplicial complexes are downward closed, Definition 2.2); `Δ_{m,n}` is
`chessboard (Fin m) (Fin n)`, with rows and columns numbered from `0`. Its geometric realization
`chessboardSpace R C` is the realization of Definition 2.2 in `ℝ^{R × C}`: the points of the
standard simplex whose support is a face. In Lemma 5.3 the `p` columns of `Δ_{p−1,p}` are indexed
by `ZMod p` (`chessboard (Fin (p - 1)) (ZMod p)`), in Lemma 5.5 and Theorems 1.5 and 1.7 the `p`
rows of `Δ_{p,2p−1}` are (`chessboard (ZMod p) (Fin (2 * p - 1))`), in Theorem 5.6 the `n` rows
of `Δ_{n,2n−1}`, and `ℤ/p` (`ℤ/n`) acts by shifting them (`colShift`, `rowShift`).

**Simplices, measures and equivariant maps.** `Δ_{n−1}` is `TopComb.simplex A ⊆ ℝ^A` for the
vertex set `A = ℤ/n` (or `(ℤ/p)^k`); its points are the probability measures on `A`, and
`shiftFun j μ` is `μ + j`, `(μ + j)(b) = μ(b − j)`; the Dirac measure at `a` is the vertex
`Pi.single a 1`. `∂Δ_{p−1}` is `simplexBoundary`, the points with a vanishing coordinate, and the
barycenter is `simplexBarycenter`, the uniform measure. A continuous equivariant map from a
chessboard complex is a function on the ambient space that is continuous on the realization
(`ContinuousOn`), maps it into the target (`Set.MapsTo`) and satisfies
`f (rowShift a x) = shiftFun a (f x)` (or `colShift`) for all `a` and all points `x` of the
realization. A simplicial map `Δ_{n,2n−1} → Δ_{n−1}` is a vertex map
`φ : ℤ/n × [2n − 1] → ℤ/n` (every vertex map to a simplex is simplicial), equivariant if
`φ(i + g, j) = φ(i, j) + g`; its geometric realization is the linear extension
`vertexLinearExt φ` (Mathlib's `FunOnFinite.map φ`). The set `{0, 1, …, p − 2}` of Theorem 5.4
is `{k : ZMod p | k.val < p − 1}`; a permutation `b_1, …, b_n` of `ℤ/n` in Theorem 1.4 is a
bijection `Fin n ≃ ZMod n`, and `n ≥ 1` is the instance `[NeZero n]`.

**Deleted joins of points.** For a simplicial complex `K` on `V`, a face of the deleted join
`K^{*n}_Δ` of Section 2.1, with copies indexed by a type `C`, is a set `σ` of vertices `⟨v, c⟩`
(the vertex `v` in the copy `c`) whose slices `σ_c = {v | ⟨v, c⟩ ∈ σ}` are empty or faces of `K`
and pairwise disjoint (`TopComb.PFoldDeletedJoin.IsDeletedFace`, the empty face included). For
`[m]`, the complex of the points of `R` (`⊥`, whose faces are the singletons), this is
`pointsDeletedJoin R C`; `remark_5_1` identifies it with `chessboard R C` through
`⟨r, c⟩ ↦ (r, c)`, the copies being the columns.

**Balanced collections.** `IsBalanced F` for an indexed family `F : ι → Finset α` asks for
weights `m i ∈ [0, 1]` with `∑_{i | v ∈ F i} m i = 1` for every `v ∈ α`; here the ground set `α`
is `ℤ/p` (or `(ℤ/p)^k`), and a set occurring twice in the family counts twice. The shifted set
`A + i` is `A.image (· + i)`.

## Differences from the paper

**Theorem 1.3.** The statement assumes `∅ ∉ F`, as the paper implicitly does; for `F = {∅}` the
defect is `m` and `KG^n(F)` has no hyperedge. This convention is confirmed by the author.

**Theorem 1.7.** The printed constraint pairs `d_j` with the position `j` in the subsequence: if
`i_j` is odd and `i_{j+1} = i_j + 1`, then `b_{j+1} = b_j + d_j`. As in the proof, `theorem_1_7`
attaches `d_j` to the pair of columns `{2j − 1, 2j}`: if `i_k = 2j − 1` and `i_{k+1} = 2j`, then
`b_{k+1} = b_k + d_j`. In Lean the columns and pairs are numbered from `0`, so the `j`-th pair is
`{2j, 2j + 1}`, `d : Fin (p - 1) → ZMod p`, and the hypotheses read `i k = 2j`, `i k' = 2j + 1`
(then `k' = k + 1`, since `i` is increasing). This reading is confirmed by the author.

**Theorem 2.4.** The printed statement reads `ℤ/p^k`; the formalization uses the elementary
abelian group `(ℤ/p)^k`, as the sentence before the theorem ("when `G` is elementary abelian")
does (`theorem_2_4`). The same notation at the end of Section 5 is read as `(ℤ/p)^k`, `k ≥ 1`,
of order `q = p^k`, with `2q − 1` measures or sets (`theorem_1_5_elementary`,
`corollary_1_6_elementary`, and `lemma_5_5_elementary` for `Δ_{q,2q−1} → Δ_{q−1}`). This reading
is confirmed by the author. The general forms `exists_eq_barycenter_of_elementary`,
`exists_shiftCombination_eq_barycenter` and `exists_isBalanced_of_elementary` are stated for every
finite abelian group of order at least `2` and exponent `p`, that is, for the groups `(ℤ/p)^k`,
`k ≥ 1`, up to isomorphism.

**After Theorem 1.5.** The remark on Dirac measures asks that the values `a_{π(i)} − i` be
pairwise distinct. With the shift `(μ + j)(A) = μ(A − j)` of the paper, the Dirac measure at `a`
shifted by `i` is the Dirac measure at `a + i`, so `bijective_add_of_dirac` states that the values
`a_{π(i)} + i` are pairwise distinct; the conclusion, the Erdős–Ginzburg–Ziv theorem for primes
(`egz_of_theorem_1_5`), is as printed. This reading is confirmed by the author.

**Lemma 4.1.** The printed lemma allows any free `ℤ/p`-action on `S^{m−2}`. `lemma_4_1` assumes
that `S^{m−2}` is the unit sphere of a real representation `U` of `ℤ/p` of dimension `m − 1` that
is free away from `0`; this covers the action on `ℂ^⊥[ℤ/p]` used for Theorem 1.3. This version is
confirmed by the author. The statement also assumes `∅ ∉ F`, as the paper implicitly does; this
convention is confirmed by the author.

**Definition 5.1.** The printed condition reads "`(i₁, j₁), (i₂, j₂) ∈ σ` whenever `i₁ ≠ i₂` and
`j₁ ≠ j₂`"; the formalization uses the intended condition, as in the paragraph after the
definition: any two distinct elements `(i₁, j₁), (i₂, j₂)` of a face `σ` satisfy `i₁ ≠ i₂` and
`j₁ ≠ j₂`, so that the faces are the matchings of `K_{m,n}` (`chessboard`). This reading is
confirmed by the author.

**Kříž's inequality.** `kriz_inequality` assumes `∅ ∉ F`, as the paper implicitly does; for `F =
{∅}` the defect is `m` and `KG^n(F)` has one vertex and no hyperedge. This reading is confirmed by
the author.

**Remark 3.4.** The remark identifies `B(H)` for the complete `n`-uniform hypergraph on `[2n − 1]`
with the deleted join `(Δ_{2n−2})^{*n}_Δ`; `remark_3_4` is stated for the deleted join
(`TopComb.groupDeletedJoin`). The printed `B(H)` (`boxCx`) contains it and is larger for `n ≥ 3`, as
described under "Box complex". This reading is confirmed by the author.

**Remark 3.5, first sentence.** `remark_3_5_kriz` assumes that the vertex set of `H` is nonempty:
for the empty vertex set, `B(H)` is empty and `χ(H) = 0`, while `(d + 1)/(p − 1) > 0`. This reading
is confirmed by the author.

**Example 5.2, `[3]^{*2}`.** The example reads `Δ_{2,3} ≅ [2]^{*3}_Δ ≅ [3]^{*2}`; the full join
`[3]^{*2}` is the complete bipartite graph `K_{3,3}`, which has nine edges, so
`example_5_2_deletedJoin` reads the last term as the deleted join `[3]^{*2}_Δ` (rows as the two
copies), as does `example_5_2_circle`.

**Remark 3.6.** `remark_3_6` assumes that `G` has at least one edge (`k ≥ 1`), so that `ℤ/k` is a
finite cyclic group. This reading is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Lemma 4.1 without upward closure of `F` | `not_exists_boxMap_of_colorabilityDefect` | [`Defect.lean`](ZeroSumRamsey/Defect.lean) |
| Theorem 3.1 without `n ≥ 2` | `zeroSum_of_linear` | [`LinearBox.lean`](ZeroSumRamsey/LinearBox.lean) |
| Dold's theorem on the deleted join `(Δ_{m−1})^{*G}_Δ` | `exists_zero_groupDeletedJoin_of_free` | [`BoxSphere.lean`](ZeroSumRamsey/BoxSphere.lean) |
| Lemma 5.3 also for `p = 2` | `lemma_5_3` | [`Lemma53.lean`](ZeroSumRamsey/Lemma53.lean) |
| Theorem 5.6 also for `n = 1` | `theorem_5_6` | [`Simplicial.lean`](ZeroSumRamsey/Simplicial.lean) |
| M. Hall's theorem for every finite abelian group | `TopComb.HallZeroSum.sum_eq_zero_iff_exists_equiv_sub`, `TopComb.HallZeroSum.exists_equiv_bijective_add` | [`HallZeroSum.lean`](../../lib/TopComb/Combinatorics/HallZeroSum.lean) |
| Erdős–Ginzburg–Ziv theorem (1961) for integers, and its form for every finite abelian group | `egz_integer`, `egz_commGroup` | [`EGZ.lean`](ZeroSumRamsey/EGZ.lean) |
| Zero-sum stars for even `m` and zero-sum matchings of every uniformity, in the setting of Bialostocki–Dierker (1992) | `even_star_zero`, `disjoint_matching_zero` | [`StarsAndMatchings.lean`](ZeroSumRamsey/StarsAndMatchings.lean) |
| Olson's theorem (1976) on ordered products, for a prescribed finite set of at least `2n − 1` positions | `ordered_product_on` | [`OrderedProduct.lean`](ZeroSumRamsey/OrderedProduct.lean) |
| Caro ([1991](https://doi.org/10.1002/jgt.3190150505)). For positive `r,k,t` with `k` dividing `t`, the exact threshold for a zero-sum matching of `t` edges of size `r` modulo `k` is `rt + k − 1`. As a consequence of this matching bound, a prescribed core of size `c < r` gives the sufficient bound `c + (r − c)t + k − 1` for a sunflower; Caro's Δ-system theorem itself is not formalized. | `matching_zero_iff`, `sunflower_zero_prescribed_core` | [`DeltaSystems.lean`](ZeroSumRamsey/DeltaSystems.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb.Kneser.CompleteBox` for the deleted join with group-indexed parts and Sarkaria's
  linear Borsuk–Ulam theorem (from colorful Carathéodory);
* `TopComb.Volovikov.FreeRepresentation` and `TopComb.Volovikov.Representation` for Dold's and
  Volovikov's theorems, and `TopComb.Prime.DomainJoin` with PaperLib's join connectivity for the
  connectivity of deleted joins;
* `TopComb.Kneser.ColorabilityDefect`, `TopComb.Kneser.Product`, `TopComb.Kneser.Restriction`
  and `TopComb.Kneser.UniformDefect` for the colorability defect, its topological witness
  (Lemma 4.5 of arXiv:1710.09434), Kříž's product estimate, restricted families and the defect
  of `k`-sets;
* `TopComb.Kneser.DeletedJoinMap`, `TopComb.Kneser.CyclicSphere`, `TopComb.Spaces.JoinLift` and
  `TopComb.Prescribable.Complex` for the test map, its equivariant extension, the pairing with a
  constraint and the cyclic action on `W_p^{⊕c}`;
* `TopComb.Kneser.Box` for the chromatic number of hypergraphs, and `TopComb.Kneser.KrizWidth`
  for Kříž's theorem `TopComb.krizWidth_le_familyChromatic` (Kříž's inequality);
* `TopComb.TopObstruction.Ozaydin` for Özaydin's existence theorem
  `TopComb.TopObstruction.exists_equivariant_ne_zero_of_sylow_fixed` (Remark 3.4);
* `TopComb.Por.Ramsey` for the finite Ramsey theorem `TopComb.ramsey_fin` (Remark 3.6);
* `TopComb.Simplicial.BierBistellar` for Bier spheres,
  `TopComb.Bier.nonempty_homeomorph_realization_bierComplex` (Example 5.2);
* `TopComb.Spaces.Chessboard` and `TopComb.Combinatorics.Chessboard.SigmaBridge` for the
  chessboard complexes `sigmaCx` and their shellability `isShellable_sigmaCx`, with
  `TopComb.isNConnected_of_isShellable` (Lemma 5.5);
* `TopComb.Volovikov.Assembly` for Volovikov's theorem
  `TopComb.Volovikov.not_equivariant_of_isNConnected` (Lemma 5.5 for `ℤ/p` and `(ℤ/p)^k`);
* `TopComb.Necklace.ColoredCyclic` for the cyclic Blagojević–Matschke–Ziegler theorem in join
  form, `TopComb.Necklace.exists_zero_of_cyclicMap_bmzJoin` (Lemma 5.3);
* `TopComb.Spaces.CycleJoin` for the joins of cycles with a permutation per pair of coordinates,
  `TopComb.isConnBelow_poly_cycPermPre`, and `TopComb.Prime.Cyclic` for Dold's theorem
  `TopComb.exists_eq_zero_of_cyclic_map` (Theorem 1.7);
* `TopComb.Combinatorics.HallZeroSum` for M. Hall's theorem,
  `TopComb.HallZeroSum.sum_eq_zero_iff_exists_equiv_sub` and
  `TopComb.HallZeroSum.exists_equiv_bijective_add` (Theorems 1.4 and 5.6);
* `TopComb.Index.FlagComplex` and `TopComb.FairDivision.Basic` for the simplex `TopComb.simplex`
  and its barycenter `TopComb.FairDivision.barycenter`;
* Mathlib's Birkhoff–von Neumann theorem (`exists_eq_sum_perm_of_mem_doublyStochastic`), discrete
  Fourier transform (`ZMod.dft`), Erdős–Ginzburg–Ziv theorem (`ZMod.erdos_ginzburg_ziv`, for
  Theorem 5.6) and linear extensions of maps between finite sets (`FunOnFinite.map`).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. [`verification.log`](verification.log)
is the output of a run. The library statements used here are checked in
[`Kneser.lean`](../../lib/Audit/Kneser.lean),
[`Equivariant.lean`](../../lib/Audit/Equivariant.lean),
[`ZeroSum.lean`](../../lib/Audit/ZeroSum.lean),
[`TopObstruction.lean`](../../lib/Audit/TopObstruction.lean),
[`Convex.lean`](../../lib/Audit/Convex.lean),
[`GroupIndex.lean`](../../lib/Audit/GroupIndex.lean) and
[`BierBistellar.lean`](../../lib/Audit/BierBistellar.lean).

## Layout

```
ZeroSumRamsey.lean              root module; imports the files below
ZeroSumRamsey/Defs.lean         zero-sum hyperedges, box complexes, ℂ^⊥[G], roots of unity, KG^n(F)
ZeroSumRamsey/Stochastic.lean   Lemma 3.2 and Proposition 3.3
ZeroSumRamsey/LinearBox.lean    Theorems 3.1, 2.3 and 1.2
ZeroSumRamsey/BoxSphere.lean    Theorems 1.1 and 2.4, the Erdős–Ginzburg–Ziv theorem for primes
ZeroSumRamsey/Remark35.lean     the example of Remark 3.5
ZeroSumRamsey/Remark34.lean     Remark 3.4 for groups whose order is not a prime power
ZeroSumRamsey/Remark36.lean     Remark 3.6, Ramsey and zero-sum Ramsey numbers of graphs
ZeroSumRamsey/Kriz.lean         Kříž's inequality, Remark 3.5 (Kříž's bound for box complexes)
ZeroSumRamsey/Defect.lean       Lemma 4.1, Theorem 1.3 and the zero-sum matchings
ZeroSumRamsey/Chessboard.lean   Definition 5.1, Example 5.2, realizations, simplices, actions
ZeroSumRamsey/Example52.lean    Example 5.2, |Δ_{2,3}| ≅ S¹ through Bier spheres
ZeroSumRamsey/Lemma53.lean      Lemma 5.3
ZeroSumRamsey/Hall.lean         Theorem 5.4, Theorem 1.4 (for primes also with the paper's proof)
ZeroSumRamsey/Barycenter.lean   Lemma 5.5, Theorem 1.5, Corollary 1.6, EGZ from them and chessboards
ZeroSumRamsey/Simplicial.lean   Theorem 5.6
ZeroSumRamsey/DeletedJoin.lean  chessboard complexes as deleted joins, EGZ from Theorem 5.6
ZeroSumRamsey/Constraints.lean  Theorem 1.7
Audit.lean                      statements and axiom checks
scripts/verify.sh               verification of this package
ZeroSumRamsey/EGZ.lean                          Integer and abelian zero-sum subsequences
ZeroSumRamsey/StarsAndMatchings.lean            Zero-sum stars and matchings
ZeroSumRamsey/OrderedProduct.lean               Ordered products on eligible positions
ZeroSumRamsey/DeltaSystems.lean                 Matchings and prescribed cores
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.
