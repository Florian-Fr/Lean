module

public import TopComb.Laplacian.FractionalWidth
public import TopComb.Laplacian.Hodge
public import TopComb.Laplacian.Join
public import TopComb.Laplacian.Kalai
public import TopComb.Laplacian.ProjectivePlane
public import TopComb.Laplacian.TreeEigenvalues
public import TopComb.Laplacian.TricklingDown

/-!
# Combinatorial Laplacians of simplicial complexes

This module collects the results on the Laplacians of finite simplicial complexes, on the vanishing
of homology by bounds for their eigenvalues, and on the enumeration of simplicial spanning trees.

A complex is a set `S` of finite subsets of `α` with `IsLowerSet S`. The degree of a cochain is the
number `n` of vertices of the faces on which it is supported, so that `n = k + 1` belongs to the
cohomology in degree `k`. The empty face belongs to every nonempty complex, and all homology groups
are reduced.

**Laplacians and Hodge theory.**

* `TopComb.Laplacian.FaceWeight S`: positive weights on the faces;
  `TopComb.Laplacian.Cochain W n`: the inner product space of the cochains;
  `TopComb.Laplacian.up`, `TopComb.Laplacian.down`, `TopComb.Laplacian.laplacian`: the operators
  `δ* δ`, `δ δ*` and their sum.
* **The combinatorial Hodge theorem** (B. Eckmann, `TopComb.Laplacian.hodgeEquiv`): the kernel of
  the Laplacian is isomorphic to the reduced real cohomology. Its dimension is the dimension of the
  reduced homology (`TopComb.Laplacian.finrank_ker_laplacian`) and, in positive degrees, of the
  singular homology of the realization (`TopComb.Laplacian.finrank_ker_laplacian_singular`).
* The nonzero eigenvalues of the up and the down Laplacian agree
  (`TopComb.Laplacian.hasEigenvalue_up_iff_down`), with multiplicities
  (`TopComb.Laplacian.finrank_eigenspace_laplacian`).
* In degree `0` the up Laplacian is the Laplacian of the graph (`TopComb.Laplacian.up_vertex`).
* The Laplacian of a simplex is a multiple of the identity (`TopComb.Laplacian.laplacian_simplex`),
  and the eigenvalues of a join are the sums of the eigenvalues of the factors
  (`TopComb.Laplacian.hasEigenvalue_laplacian_join_iff`).

**Bounds from the links.** The weights of the faces are *balanced* here
(`TopComb.Laplacian.IsBalanced`): the weight of a face is the sum of the weights of the faces that
contain it and have one more vertex.

* **Garland's method** (`TopComb.Laplacian.garland_inequality`,
  `TopComb.Laplacian.hasSpectralBound_of_linkGap`): if the weighted graphs of the links of the faces
  with `k` vertices have spectral gap at least `μ`, where `μ ≤ 1`, the eigenvalues of the Laplacian
  in degree `k` are at least `(k + 1) μ - k`. For `μ > k / (k + 1)` the homology in degree `k`
  vanishes (`TopComb.Laplacian.hZero_of_linkGap`).
* **The trickling down theorem** (I. Oppenheim, `TopComb.Laplacian.hasGap_linkWeight_of_insert`,
  `TopComb.Laplacian.hasGap_linkWeight_of_codim`): a spectral gap `μ` of the links of the vertices
  gives the spectral gap `2 - 1 / μ` for a connected complex. With Garland's method: let `S` be a
  pure complex of dimension `m + 1` such that the link graphs of all faces with fewer than `m`
  vertices are connected. If the link graphs of the faces with `m` vertices have spectral gaps
  greater than `m / (m + 1)`, the real homology of `S` vanishes in all degrees below the dimension
  (`TopComb.Laplacian.hZero_of_codimTwo_gap`).
* If every edge of `S` lies in a triangle and the link graph of every vertex is the incidence graph
  of a projective plane, then `H̃_1(S; ℚ) = 0`
  (`TopComb.Laplacian.hZero_of_projectivePlane_links`).

**Bounds from the missing faces.**

* If all missing faces have at most `d + 1` vertices, the smallest eigenvalues in consecutive
  degrees satisfy `(k - d + 1) μ_k ≥ (k + 1) μ_{k-1} - d n` (A. Lew,
  `TopComb.Laplacian.HasSpectralBound.succ`). For `d = 1` this is the theorem of R. Aharoni, E.
  Berger, R. Meshulam on flag complexes; its corollary for the homology is
  `TopComb.Laplacian.hZero_cliqueFaces_of_lapGap`.
* The homology of independence complexes: bounds by the largest eigenvalue of the graph
  (`TopComb.Laplacian.acyc_indep_of_eigenvalue`), by the largest degree
  (`TopComb.Laplacian.acyc_indep_of_degree`) and by the vector domination number
  (`TopComb.Laplacian.acyc_indep_of_domination`), and the Hall type theorem for independent
  transversals (`TopComb.Laplacian.exists_colorful_independent`), with its form for disjoint
  representatives of hypergraphs of large fractional width
  (`TopComb.Laplacian.exists_disjoint_representatives`).

**Spanning trees.**

* **The simplicial matrix tree theorem** (G. Kalai; A. Duval, C. Klivans, J. Martin): the
  determinant of the reduced Laplacian (`TopComb.Laplacian.det_reducedLaplacian`,
  `TopComb.Laplacian.simplicial_matrix_tree`) and the coefficient of the characteristic polynomial
  (`TopComb.Laplacian.card_sq_mul_coeff_charpoly`) as weighted numbers of spanning trees.
* **Kalai's formula** (`TopComb.Laplacian.sum_sq_card_redHom_simplex`):
  `∑_T |H̃_{d-1}(T)|² = N ^ C(N - 2, d)` over the `d`-dimensional spanning trees of the simplex with
  `N` vertices.

## Examples

`TopComb.Laplacian.hZero_of_degree_le_one`: the independence complex of a graph with more than
`2 k + 2` vertices, all of degree at most one, has `H̃_k = 0`. For a perfect matching with `m` edges
this complex is the boundary of the cross-polytope of dimension `m`, a sphere of dimension `m - 1`,
so that the bound for `k` is best possible.

`TopComb.Laplacian.sum_sq_card_redHom_six`: for the two-dimensional spanning trees on six vertices
the sum is `6 ^ 6 = 46656`. The twelve triangulations of the projective plane with six vertices
contribute `4` each.

## References

* B. Eckmann, *Harmonische Funktionen und Randwertaufgaben in einem Komplex*, Comment. Math. Helv.
  17 (1944/45).
* H. Garland, *p-adic curvature and the cohomology of discrete subgroups of p-adic groups*, Ann. of
  Math. 97 (1973).
* G. Kalai, *Enumeration of ℚ-acyclic simplicial complexes*, Israel J. Math. 45 (1983).
* R. Aharoni, E. Berger, R. Meshulam, *Eigenvalues and homology of flag complexes and vector
  representations of graphs* (arXiv:math/0312482).
* A. Duval, C. Klivans, J. Martin, *Simplicial matrix-tree theorems* (arXiv:0802.2576).
* D. Horak, J. Jost, *Spectra of combinatorial Laplace operators on simplicial complexes*
  (arXiv:1105.2712).
* A. Lew, *Spectral gaps of simplicial complexes without large missing faces* (arXiv:1706.00358).
* I. Oppenheim, *Local spectral expansion approach to high dimensional expanders part I: Descent of
  spectral gaps* (arXiv:1709.04431).
-/

@[expose] public section

open Finset

namespace TopComb.Laplacian

open SetChain Expansion

/-- **An example for the bound by the degree**: the independence complex of a graph with more than
`2 k + 2` vertices, all of degree at most one, has `H̃_k = 0`. -/
theorem hZero_of_degree_le_one {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : ∀ v, G.degree v ≤ 1) {k : ℕ} (hk : 2 * k + 2 < Fintype.card V) :
    HZero ℝ (cliqueFaces Gᶜ univ) k :=
  acyc_indep_of_degree G hG (n := k + 1) (by omega)

/-- **An example for Kalai's formula**: the weighted number of two-dimensional spanning trees on six
vertices is `6 ^ 6`. -/
theorem sum_sq_card_redHom_six :
    ∑ T ∈ spanningTrees (Set.univ : Set (Finset (Fin 6))) 1,
      Nat.card (RedHom ℤ (skeletonWith Set.univ T 1) 1) ^ 2 = 46656 := by
  rw [sum_sq_card_redHom_simplex, Fintype.card_fin]
  norm_num [Nat.choose]

end TopComb.Laplacian
