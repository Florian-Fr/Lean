module

public import TopComb.Expansion.Graph
public import TopComb.Expansion.Multipartite
public import TopComb.Expansion.PureOverlap
public import TopComb.Expansion.RandomComplex.Threshold
public import TopComb.Expansion.Selection

/-!
# Coboundary expansion and topological overlap

This module collects the results on coboundary expansion with coefficients `ℤ/2`.

**Conventions.** A cochain is a function `Finset α → ZMod 2`, and a complex is a set
`S : Set (Finset α)` of finite sets that is closed under subsets, with the empty face. Faces are
counted by their number `n` of vertices: the index `n` stands for the degree `n - 1`. For a
simplicial complex `K` the set of the faces with the empty face is `TopComb.augFaces K`.

**Expansion.** `TopComb.Expansion.FaceNorm` is a norm on sets of faces. Examples are the Hamming
norm, the normalized Hamming norm `normalizedNorm S`, and `topNorm S r`. The last one weights a face
by the number of the faces with `r` vertices containing it, divided by a factor that depends only on
the dimension of the face, so that the faces of each dimension have total weight `1`
(`topNorm_norm_one`). The constants below are for these normalized norms.

* `IsExpanding N S n ε`, `expansionConst`: coboundary expansion, `ε ‖[φ]‖ ≤ ‖δφ‖`; `IsCofilling`:
  cofilling inequalities; `IsCosystolic`: large cosystoles.
* `isExpanding_iff`, `exists_isExpanding_iff`, `expansionConst_pos_iff`: expansion is the vanishing
  of the cohomology together with a cofilling inequality, and some positive constant exists if and
  only if the cohomology vanishes. `cohomologyVanishes_iff_hZero` is the comparison with simplicial
  homology.
* `isExpanding_one_iff`, `expansionConst_one`: in degree `0` this is the edge expansion of graphs.

**Examples of expanders.** The method is the averaging over contractions,
`isExpanding_of_contractions`, and its form for transitive groups with acyclic carriers,
`isExpanding_of_acyclicCarriers` (Lubotzky–Meshulam–Mozes).

* `isExpanding_complete_normalized`: the simplex with `N` vertices has the constant `N / (N - n)`
  (Meshulam–Wallach, Gromov); `isExpanding_skeleton`: its skeleta.
* `isExpanding_multipartite`: complete multipartite complexes.
* `isExpanding_matroid`: basis-transitive matroids; `isExpanding_linearIndepOn`: the linearly
  independent sets of a finite vector space.
* `isExpanding_building`, `isExpanding_glBuilding`: finite buildings, with a constant that does not
  depend on the thickness, and the flags of subspaces over a finite field.

**Topological overlap.** `topological_overlap` is Gromov's theorem for maps to `ℝ^d` in the form of
Dotterrer–Kaufman–Wagner: for every continuous map of an expanding, locally sparse complex to `ℝ^d`
some point lies in the images of many `d`-faces. `exists_point_norm_gt` has an explicit constant.

* `topological_first_selection`, `exists_point_fraction_gt`: the `d`-skeleton of a simplex, the
  topological first selection lemma.
* `overlap_of_isExpanding`: pure complexes of dimension `d`, without a sparsity hypothesis.
* `overlap_of_acyclicCarriers`, `overlap_building`, `overlap_flags`: building-like complexes, finite
  buildings and flags of subspaces.

**Random complexes.** `linialMeshulam α k p` is the random complex of Linial and Meshulam with the
full `(k - 1)`-skeleton, in which each `k`-face is present with probability `p`.

* `homological_connectivity_threshold`: the cohomology in degree `k - 1` vanishes with probability
  tending to `1` if `n p - k log n → ∞`, and with probability tending to `0` if it tends to `-∞`
  (Linial–Meshulam for `k = 2`, Meshulam–Wallach). `exists_real_not_vanishes_le` is a bound for the
  probability with explicit rates.

## Examples

* `isExpanding_octahedron`: the graph of the octahedron has the expansion constant `1` at least.
* `isExpanding_projectivePlane`: the incidence graphs of the projective planes over finite fields
  are expanders with a common constant.
* `exists_point_in_many_triangles`: a continuous map from the `2`-skeleton of a simplex with at
  least `5000` vertices to the plane sends more than the fraction `1 / 200` of the triangles to sets
  with a common point.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Expansion

/-- The graph of the octahedron, the complete multipartite graph with three classes of two vertices,
has expansion constant at least `1` in degree `0`, for the normalized Hamming norm. -/
theorem isExpanding_octahedron :
    IsExpanding (normalizedNorm (multipartite (Fin 3) (Fin 2)))
      (multipartite (Fin 3) (Fin 2)) 1 1 :=
  isExpanding_octahedral (by simp) (by simp)

/-- **Projective planes**: the incidence graph of the points and lines of the projective plane over
a finite field `k` has expansion constant at least `1 / 6` in degree `0`, for the norm `topNorm`
that weights a vertex by its degree, divided by the sum of all degrees, and each edge equally, with
total weight `1`. The vertices are the subspaces of dimension `1` and `2` of `k ^ 3`. -/
theorem isExpanding_projectivePlane (k : Type*) [Field k] [Finite k] [Fintype (ProperSubspace k 3)]
    [DecidableEq (ProperSubspace k 3)] :
    IsExpanding (topNorm {s : Finset (ProperSubspace k 3) |
        IsChain (· ≤ ·) (s : Set (ProperSubspace k 3))} 2)
      {s : Finset (ProperSubspace k 3) | IsChain (· ≤ ·) (s : Set (ProperSubspace k 3))} 1
        (1 / 6) := by
  have h := isExpanding_glBuilding k 3 (n := 1) (by omega)
  norm_num [Nat.factorial] at h ⊢
  exact h

open scoped Classical in
/-- For every continuous map from the `2`-skeleton of the simplex with `N + 1 ≥ 5000` vertices to
the plane, some point lies in the images of more than the fraction `1 / 200` of the triangles. -/
theorem exists_point_in_many_triangles {N : ℕ} (hN : 5000 ≤ N + 1)
    {f : (Fin (N + 1) → ℝ) → Fin 2 → ℝ} (hf : ContinuousOn f ((Cx.full N).skel 2).space) :
    ∃ p : Fin 2 → ℝ, 1 / 200 * ((N + 1).choose 3 : ℝ) <
      #((univ.powersetCard 3).filter fun σ => p ∈ f '' face σ) := by
  refine exists_point_fraction_gt (d := 2) two_pos (by omega) (by norm_num) ?_ hf
  have h1 : (5000 : ℝ) ≤ N + 1 := by exact_mod_cast hN
  have h2 : (24 : ℝ) / (N + 1) ≤ 24 / 5000 := by gcongr
  norm_num at h2 ⊢
  linarith

end TopComb.Expansion
