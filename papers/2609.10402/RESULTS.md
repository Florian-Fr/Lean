# Result map

Each row below names the Lean declarations for one result of the [arXiv v2 paper](https://arxiv.org/abs/2609.10402v2). Names are in the `TopologicalFLM` namespace, except the results proved in the shared library `TopComb` ([`../../lib`](../../lib/README.md)), which are written in full (`TopComb.index_sphere`). The library also holds the general definitions and lemmas used below (the index, double covers, CW cells, singular and mod-2 cohomology, Steenrod squares, de Rham's theorem, truncated types, flag and box complexes, Vietoris–Rips complexes; the cohomology of projective spaces, Grassmannians, flag manifolds and the classical groups; covering spaces and Dold's theorem for finite groups; Morse theory; spherical codes). [Audit.lean](Audit.lean) prints every listed statement and checks that it depends only on `propext`, `Classical.choice` and `Quot.sound`. Run `#check` on a name to see its exact hypotheses.

## Conventions

- **Index.** `TopComb.IndexLE τ d` says there is a continuous map to the unit sphere of $\mathbb R^{d+1}$ that commutes with the involutions. `TopComb.index τ` takes values in the reals extended by $+\infty$, and the empty space has index $-1$. `TopComb.CoindexGE τ d` gives an equivariant map from $S^d$.
- **Simplicial complexes.** A finite simplicial complex is Mathlib's `AbstractSimplicialComplex V`. Every element of `V` is a vertex, so `Fintype.card V` is the number of vertices $N$. `K.Realization` is the geometric realization from Tau Ceti.
  - A triangulation of $X$ is a homeomorphism `K.Realization ≃ₜ X`.
  - Lower bounds on the covering type $\mathrm{ct}(X)$ are stated for every `ContinuousMap.HomotopyEquiv K.Realization X`.
- **Truncated targets.** `TopComb.Truncated.IsType T r` says that every homotopy group of $T$ in degree above $r$ vanishes at every basepoint. It does not require $T$ to be a CW complex.
- **The vertex estimate.** `Postnikov.Estimates r d N` states both $d\le C_r\log^2 N$ and $\exp\sqrt{d/C_r}\le N$, with $C_r=2(r+2)(r+1)\bigl(2^{r+3}(r+2)!\bigr)^2\le(2(r+2))^{2r+8}$ (`Postnikov.constant_eq`, `Postnikov.constant_bound`). This constant is $2^{O(r\log r)}$. It differs from the constant in the paper because Lemma 21 is proved with a different $\varepsilon_r$. Corollary 25 has $C_1=110592$.
- **Universes and indexing.** Several statements quantify over types in `Type`, which loses nothing for the mathematics. In Theorem 36 the Lean $d$ is the paper's $d-1$.

## Section 2: the topological FLM inequality

| Paper | Lean | Notes |
| --- | --- | --- |
| Theorem 2 | `topologicalFLM`, `topologicalFLM_index` | Finite CW complexes are Mathlib's `CWComplex`. Strong regularity, cells permuted by $\tau$, vertices (0-cells) and facets (inclusion-maximal closed cells) are defined in [CW/Cells.lean](../../lib/TopComb/CW/Cells.lean) (vertices, facets) and [Cells.lean](TopologicalFLM/Cells.lean) (strong regularity, permuted cells). |
| Theorem 2, simplicial form | `Simplicial.simplicialFLM` | A finite simplicial complex with a free simplicial involution. Here $v$ is the number of vertices and $f$ the number of maximal faces. |
| Remark 3 | `Ball.classical_flm`, `Ball.classical_flm_vertices`, `Ball.polytope_flm` | `Ball.classical_flm` is stated for a normed space whose unit ball is $\mathrm{conv}(\pm u_j)$, with $v$ twice the number of generators $u_j$. `Ball.classical_flm_vertices` assumes only that the unit ball has finitely many extreme points, and then $v$ is their number. `Ball.polytope_flm` is the remark for a centrally symmetric polytope $P$ in dimension $d+1$ with $0$ in its interior. Here $v$ is the number of vertices of $P$, and $f$ the number of its facets, each recorded by the vertices on which a linear functional attains its maximum $1$. The proof makes $P$ the unit ball of its gauge norm and does not compute $\operatorname{ind}\partial P$. |
| Borsuk–Ulam | `TopComb.index_sphere` | The antipodal $d$-sphere has index $d$. |
| Lemma 10, Remark 11 | `EquivariantMorse.superlevel_cw`, `EquivariantMorse.superlevel_index` | For invariant $C^2$ functions and any finite group acting freely on the superlevel set. |
| Theorem 12 | `matrixBound`, `matrixBound_index` | |
| Remark 13 | `Hemispheres.regular_example` | |
| Remark 14 | `Information.entropic_flm`, `Information.radius_bounds` | The bound $4\rho^{-2}\mathcal I(P)\mathcal I(Q)$, without the slack parameters. The interpretation as channel capacity is not formalized. |

## Section 3: projective space triangulations

| Paper | Lean | Notes |
| --- | --- | --- |
| Corollary 4 | `projective_triangulation` | Here $\mathbb{RP}^d$ is the quotient of $S^d$ by $\pm1$. The proof uses a cover by open vertex stars, not the enlarged complex $L$. |
| Theorem 5 | `projective_triangulation_upper` | |
| Remark 6 | `projective_good_cover_lower`, `projective_good_cover_upper`, `projective_cover` | The lower bound needs only contractible members with connected pairwise overlaps. |
| Remark 15 | `ConnectedCover.spherical_explicit` | For every free action of a nontrivial finite group on $S^d$. The bound is stated for complexes homotopy equivalent to the quotient. |
| Lemma 16 | `Radial.polytope_quotient` | |
| Lemma 17 | `Exchange.Family.triangulation` | |
| Lemmas 18, 19 | `Cographs.maximal_meet`, `Cographs.weak_exchange` | |
| Bound (20) | `Exchange.small` | The cograph families appear through their clique and independent-set families. |

## Section 4: low-dimensional factorization and vertex bounds

| Paper | Lean | Notes |
| --- | --- | --- |
| Theorem 7 | `Postnikov.postnikov_factor`, `Postnikov.universal_factor` | The Postnikov section is constructed. One map $j$ factors maps into every truncated target, not only CW $r$-types. |
| Lemma 20 | `TopComb.Truncated.precomposition` | |
| Lemma 21 | `Neighborhood.neighborhood_extension` | |
| Lemma 22 | `Sampling.sampling_factor`, `EquivariantMorse.sampling_cw` | The first is the trivial group case with the paper's dimension bound. The second is the equivariant case with a dimension bound at most the paper's. |
| Corollary 23 | `Postnikov.detection`, `Postnikov.detection_skeleton`, `Postnikov.detection_class` | |
| Corollary 24 | `Postnikov.cohomology_surj`, `Postnikov.generated_bound` | Products over a ring $R$ are cup products with the multiplication of $R$ as coefficient pairing. |
| (28) and essentiality | `Postnikov.postnikov_factor`, `Postnikov.essential_vertices` | (28) is Theorem 7 with $r=1$. `Postnikov.Essential` is topological $d$-essentiality for a map to any CW complex. |
| Natural operations | `Postnikov.natural_operation` | |
| Steenrod-square example | `Postnikov.steenrod_bound`, `TopComb.Geometry.CupOne.sq_natural`, `TopComb.Geometry.CupOne.sq_self`, `TopComb.Geometry.CupOne.sq_eq_zero_of_lt`, `TopComb.Geometry.CupOne.sq_eq_cupIWith` | `sqs [i₁, …, i_t]` is $\mathrm{Sq}^{i_1}\cdots\mathrm{Sq}^{i_t}$, and the bound allows $0\le q\le r$. `TopComb.Geometry.CupOne.sq i` is Steenrod's definition: the class of $a\cup_{q-i}a$, with cup-$i$ products from higher diagonals built with the cone contraction of the standard simplices. The other names show that $\mathrm{Sq}^i$ is natural, that $\mathrm{Sq}^q x=x\smile x$, that $\mathrm{Sq}^i=0$ on $H^q$ for $i>q$, and that every system of higher diagonals gives the same squares. |
| Corollary 25 | `ConnectedCover.principal_uniform`, `ConnectedCover.principal_uniform_numeric` | Uniform in the group. |
| Corollary 27 | `Height.cup_power_bound` | Mod-two singular cohomology. |
| Corollary 28 | `Geometry.special_orthogonal_verified`, `Geometry.special_orthogonal_estimates` | The second gives `Estimates 1` for both $D$ and $n-1$, where $D\ge n-1$ is the largest $h$ with $w^h\ne0$. |
| Theorem 29 | `Algorithms.TapeMachine.FaceWords.theorem29_height_verified`, `Algorithms.TapeMachine.OrderedFaces.theorem29_algebra_verified`, `Algorithms.TapeMachine.OrderedFaces.theorem29_algebra_classes`, `Algorithms.TapeMachine.OrderedFaces.represents_unique` | See below. |

**Corollaries 8 and 26.** Each statement bounds the number of vertices of any finite simplicial complex homotopy equivalent to the space.

| Space | Lean | Bound |
| --- | --- | --- |
| $\mathbb{RP}^d$ | `projective_homotopy_triangulation` | $N\ge\frac12\exp(\sqrt d/2)$ |
| $\mathbb{CP}^n$, $\mathbb{HP}^n$ | `Geometry.complex_projective`, `Geometry.quaternion_projective` | `Estimates 2 (2n)`, `Estimates 4 (4n)` |
| real Grassmannians $\mathrm{Gr}(k,n)$ | `Geometry.real_grassmannian_vertices_verified` | $k(n-k)\le\frac94C_4\log^2N$, and the matching exponential form. Valid for all $k\le n$. |
| complex Grassmannians, complete complex flags | `Geometry.complex_grassmannian_vertices_verified`, `Geometry.flags_vertices_verified` | `Estimates 2` in the real dimension |
| a class $u\in H^2(X;\mathbb R)$ with $u^m\ne0$ | `Geometry.cohomologically_symplectic` | `Estimates 2 (2m)` |
| closed symplectic manifolds $(X^{2m},\omega)$ | `Geometry.symplectic_vertices` | `Estimates 2 (2m)` |
| closed surfaces | `Geometry.closed_surface_vertices` | `Estimates 2 2` |
| closed aspherical manifolds | `Postnikov.aspherical` | `Estimates 1` in the dimension. Holds for compact Hausdorff topological manifolds whose higher homotopy groups vanish. |
| $S^d/\Gamma$ | `ConnectedCover.spherical_uniform` | `Estimates 1 d`, uniform in $\Gamma$ |
| $\prod S^{d_i}$ with $1\le d_i\le r$ | `Postnikov.sphere_product` | `Estimates r` $(\sum d_i)$ |
| $\mathrm{SO}(n)$ | `Geometry.special_orthogonal_verified`, `Geometry.special_orthogonal_estimates` | Corollary 28; `Estimates 1 (n-1)` |
| $\mathrm U(n)$, $\mathrm{SU}(n)$ | `Geometry.unitary_vertices_verified` | `Estimates 3 n` |
| $\mathrm{Conf}_n(\mathbb R^q)$, $\mathrm{Conf}_n(\mathbb R^2)/\mathfrak S_n$ | `Geometry.ordered`, `Geometry.unordered` | `Estimates (q-1) ((q-1)(n-1))`, `Estimates 1 (n-1)` |

Several of these proofs differ from the paper:

- Real Grassmannians do not use $p_1(\gamma)^{ab}\neq0$.
- Complex Grassmannians and flags use Plücker and staircase classes instead of the Fubini–Study form.
- The unitary groups use natural cup-one squares instead of Steenrod squares and the Wu formula.
- $\mathrm{SO}(n)$ uses the Spin double cover.
- Closed symplectic manifolds use $[\omega^m]\neq0$ in de Rham cohomology, transported to singular cohomology by de Rham's theorem and the product compatibility below.
- Unordered configuration spaces use the ordering cover instead of braid groups.

**Theorem 29.** Programs are finite instruction trees for a machine with finitely many binary stacks ([StackSyntax.lean](TopologicalFLM/StackSyntax.lean)). Every push, pop, read and loop step costs one unit. `Executes` bounds the measured count by $\exp(c\,(\log L)^3)$, where $L$ is the bit length of the encoded input. The input is a list of faces generating $K$ and, for the first part, the involution.

- **Part 1.** The output is the largest $h$ with $w_1^h\neq0$, where $w_1$ is the class of the double cover $|K|\to|K|/\tau$ in singular cohomology.
- **Part 2.** The output gives the cup-length of $A_r$ and its dimensions and structure constants with respect to a graded basis of singular cohomology. When $A_r$ is all of $H^*$, the same output describes all of $H^*$. `theorem29_algebra_classes` also says which classes form the basis (`NamesClasses`). The output lists the faces of a skeleton of $K$, and each printed basis column expands to a face cochain. The basis class is represented by a singular cocycle whose values on the affine simplices of the listed faces equal that cochain up to a coboundary. By `represents_unique`, this determines the class.

## Section 5: combinatorial and geometric applications

| Paper | Lean | Notes |
| --- | --- | --- |
| Theorem 30 | `Sign.shattering_bound`, `Sign.vc_paper_bound`, `Flag.complex_bound` | (36) holds with $C=8320$. Entries other than $\pm1$ are stars. |
| Corollary 31 | `Sign.total_bound`, `Sign.fixed_vc` | (39) holds with the explicit constant $2\cdot6^{d_\infty}+32d_\infty$. |
| Section 5.3 | `Sign.vc_both`, `Sign.spherical_both`, `Sign.equivalent_questions`, `Sign.coindex_vc_bound`, `Sign.coindex_fixed_vc` | The last two bound the coindex, which is at most the index. |
| Corollary 32 | `Box.index_bound`, `Box.chromatic_bound` | |
| Box complexes | `TopComb.BoxComplex.coloring_index`, `TopComb.BoxComplex.index_le_colors`, `TopComb.BoxComplex.clique_coindex`, `TopComb.BoxComplex.cliqueNum_coindex` | $\chi(G)\ge\operatorname{ind}\lvert B_0(G)\rvert+1$ and $\omega(G)-1\le\operatorname{coind}\lvert B_0(G)\rvert$. |
| Hardness remark (introduction) | `Box.clique_approximation`, `Box.clique_approximation_index`, `Box.clique_approximation_coindex` | Let $0<\varepsilon\le1$ and let $n$ be large. If $a\le\operatorname{ind}\lvert B_0(G)\rvert$ and $\operatorname{coind}\lvert B_0(G)\rvert\le n^{1-\varepsilon}a$, then $b=\max(1,a/(4\log^2(2n)))$ satisfies $b\le\omega(G)\le n^{1-\varepsilon/2}b$. So an $n^{1-\varepsilon}$-approximation of the coindex or the index, or of anything between them, gives an $n^{1-\varepsilon/2}$-approximation of $\omega(G)$. See the next row for the encoded transfer. |
| Hardness remark (introduction), encoded transfer | `Box.computableInPolyTime_cliqueToBoxThreshold`, `Box.polyTimeReducible_powerCliqueGap_box`, `Box.npHard_powerBoxGaps_of_powerCliqueGap` | The graph and the binary threshold `k ≥ 2` map to the same graph and `k − 1`. For large order `n`, a power gap `n^β` in clique number reduces to a power gap `n^γ` for either invariant, for `0 ≤ γ < β`. The hardness implication assumes the source clique gap is NP-hard. |
| Corollary 33 | `antipodal_vertices` | |
| Corollary 34 | `antipodal_contacts` | |
| Lemma 35 | `Ball.facet_index`, `Ball.one_le_vc`, `Ball.vc_realized`, `Ball.pair_shattered_iff`, `Ball.lone_vertices` | The columns may be any family $u$ with $\mathrm{conv}(\pm u)$ the unit ball. `Ball.lone_vertices` takes the isometric $\ell_1^s$ to be spanned by vertices of the ball. |
| Theorem 36 | `Ball.equilateral_and_lone`, `Ball.equilateral_set`, `Ball.quotient_map`, `Ball.quotient_space` | (47) holds with $c=1/2080$. `Ball.equilateral_set` gives the centrally symmetric set of vertices with pairwise distance $2$ and at least $d/(2\log^2(2N))$ elements. |
| Quotients of $\ell_1^N$ | `Ball.polyBall_quotNorm`, `Ball.quotient_no_pair`, `Ball.quotient_polynomial`, `Ball.no_pair_theta`, `Exchange.no_pair` | `Ball.polyBall_quotNorm` is the converse in Section 5.5: a unit ball $\mathrm{conv}(\pm v_1,\dots,\pm v_n)$ with $n\le N$ is a quotient of $\ell_1^N$. `Ball.quotient_no_pair` is the upper half of the $\Theta(\log^2N)$ statement in the introduction. `Ball.quotient_polynomial` gives $\ell_1^l$ with $l\ge d/(1040((A+1)\log(d+1))^2)$ when $N\le(d+1)^A$. This is stronger than the paper's $d/\log^3d$. `Ball.no_pair_theta` states both halves: some quotient of dimension at least $\log^2N/(100\log^22)-1$ contains no isometric $\ell_1^2$, and every such quotient has dimension at most $4\log^2(2N)+1$. The lower half uses the polytope (12) from the proof of Lemma 17 for the families of Theorem 5; `Exchange.no_pair` shows that its gauge norm contains no isometric $\ell_1^2$. The paper does not spell out this step. |
| Corollary 37 | `Rips.antipodal_sample`, `Rips.whole_sphere` | Holds for $0\le r<\pi$. |
| Adams–Bush–Frick lower bound | `TopComb.Rips.packing_coindex`, `TopComb.Rips.packing_covering_sandwich` | $P_d(\pi-r)-1\le\operatorname{coind}\lvert\mathrm{VR}(S^d,r)\rvert$ for $0\le r<\pi$, proved directly: lifts of a projective packing span a cross-polytope in the Rips complex. The second name combines it with the covering bound. |
| Covering bound and (50) | `TopComb.Rips.index_le_covering`, `Rips.covering_log_rate`, `Rips.fixed_angle_covering`, `Rips.covering_log_rate_pi_six` | |
| Kabatiansky–Levenshtein bound [44] | `TopComb.Zonal.sphere_lp`, `TopComb.Rips.kabatiansky_levenshtein`, `TopComb.Rips.eventually_card_le_of_code` | Proved through the Delsarte linear programming bound `TopComb.Zonal.sphere_lp`. Zonal harmonics are explicit polynomials, so the Gegenbauer kernel is a Gram matrix without integration over the sphere. The test function comes from the Gegenbauer recurrence. |
| (51), the $1.321^d$ example | `Rips.fixed_angle`, `Rips.exponential_gap`, `Rips.two_thirds` | (51) is stated as an eventual rate: for every $b$ above the exponent, the index is at most $e^{bd}$ for large $d$. |
| Comparison of exponents | `Rips.rate_comparison`, `Rips.fixed_angle_cap`, `Rips.exponential_gap_cap`, `Rips.two_thirds_cap` | The spherical-cap estimate alone, without the Kabatiansky–Levenshtein bound, also gives an exponential gain. At $r=2\pi/3$ it gives $a^d$ for every $a>\sqrt2$. |
| (52), (53), the polynomial whole-sphere bound, $C_d\ge2^{d/2}$ | `Rips.packing_welch`, `Rips.near_sample`, `Rips.near_whole`, `Rips.covering_sine`, `Rips.covering_exponential` | The whole-sphere bound is $\frac{256}{39}(d+1)^3\log^2(258(d+1))$. |

## Beyond the paper

- `Sign.vc_bound`: $\operatorname{ind}|S(A)|\le1040\,d_\infty(A)\log^2(2N)$ for every partial sign matrix. The paper states the linear dependence on $d_\infty$ for total matrices.
- `signed_contacts`: in Corollary 34, one can ask for both same-sign and opposite-sign contacts.
- `Ball.equilateral_and_lone` also gives $d_\infty\ge d/(1040\log^2(2N))$.
- `TopComb.Geometry.DeRham.integration_bijective`: de Rham's theorem. On a finite-dimensional, Hausdorff, second-countable manifold, integration over smooth simplices identifies de Rham cohomology with real smooth singular cohomology in every degree; `TopComb.Geometry.DeRham.quasiIso_deRhamIntegration` states it on the level of complexes.
- `TopComb.Geometry.deRhamToSingular_wedge`: this identification takes the wedge product to the cup product. The proof uses acyclic models on the standard simplex.

## Not formalized

- Zuckerman's theorem that approximating the clique number within `n^{1−ε}` is NP-hard is cited in the introduction. The polynomial-time transfer takes a size-dependent clique-gap hardness theorem as its hypothesis.
- The running times quoted in the introduction for earlier algorithms (cited), and the elementary remark that a complex with few maximal simplices can have exponentially many simplices.
