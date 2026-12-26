module

public import TopComb.ManifoldFaceNumbers.EvenDimension
public import TopComb.ManifoldFaceNumbers.Examples
public import TopComb.ManifoldFaceNumbers.GorensteinQuotient
public import TopComb.ManifoldFaceNumbers.KuehnelEquality
public import TopComb.ManifoldFaceNumbers.LowerBound

/-!
# Face numbers of triangulated manifolds: overview and examples

This is the entry module of the folder `TopComb.ManifoldFaceNumbers`. Let `K` be a finite simplicial
complex of dimension `d` with `n` vertices, `D = d + 1`, and `β_i` its reduced Betti numbers over a
field `k`. The predicate `TopComb.ManifoldFaceNumbers.IsHomologyManifold k K d` says that `K` is a
closed homology manifold over `k`; triangulations of closed topological manifolds are examples
(`TopComb.ManifoldFaceNumbers.isHomologyManifold_of_chartedSpace_ringHom`).

## The numbers `h''`

* `TopComb.ManifoldFaceNumbers.choose_mul_finrank_le_paramSocle`: the socle of the reduced face ring
  of a Buchsbaum complex has at least the dimension `(D choose i) β_{i-1}` in degree `i`.
* `TopComb.ManifoldFaceNumbers.novikSwartzNumber`, the number `h''_i`;
  `TopComb.ManifoldFaceNumbers.exists_isMSequence_novikSwartzNumber`: the numbers `h''_i` of a
  Buchsbaum complex are an M-sequence, so that `h''_i ≥ 0`.
* `TopComb.ManifoldFaceNumbers.IsSemiEulerian.hNumber_sub_sub`: Klee's formula for `h_{D-i} - h_i`.
* `TopComb.ManifoldFaceNumbers.novikSwartzNumber_sub_of_orientation`,
  `TopComb.ManifoldFaceNumbers.novikSwartzNumber_sub_of_chartedSpace`: the Dehn–Sommerville
  equations `h''_{D-i} = h''_i` for oriented closed manifolds, and for all closed manifolds in
  characteristic two.
* `TopComb.ManifoldFaceNumbers.finrank_paramSocle_inf_gradedPiece`,
  `TopComb.ManifoldFaceNumbers.mem_truncatedKernel_of_forall_X_mul_mem`: the socle of the reduced
  face ring of a closed homology manifold in characteristic two, and the Gorenstein property of the
  quotient by its part of degree less than `D`.

## Upper bounds

* `TopComb.ManifoldFaceNumbers.faceCount_le_of_chartedSpace`: the upper bound theorem for closed
  manifolds of odd dimension.
* `TopComb.ManifoldFaceNumbers.faceCount_le_of_chartedSpace_of_eulerChar`: the upper bound theorem
  for closed manifolds of dimension `2 m` with `(-1) ^ m (χ - 2) ≤ 0`.
* `TopComb.ManifoldFaceNumbers.choose_mul_finrank_homology_le`,
  `TopComb.ManifoldFaceNumbers.choose_mul_finrank_homology_le_of_orientation`: Kühnel's bound
  `(2m+1 choose m+1) β_m ≤ binom (n - m - 2) (m + 1)`. In the case of equality the lower Betti
  numbers vanish and all sets of `m + 1` vertices are faces
  (`TopComb.ManifoldFaceNumbers.IsHomologyManifold.homology_eq_zero_of_middle_eq`,
  `TopComb.ManifoldFaceNumbers.IsHomologyManifold.augFaceCount_of_middle_eq`).
* `TopComb.ManifoldFaceNumbers.choose_mul_eulerChar_le_of_chartedSpace`: Kühnel's inequality
  `(2m+1 choose m+1) (-1) ^ m (χ - 2) ≤ binom (n - m - 2) (m + 1)`.

## Lower bounds in characteristic two

* `TopComb.ManifoldFaceNumbers.exists_isMSequence_of_chartedSpace`: the g-theorem for manifolds
  (after K. Adiprasito): the numbers `h''_i - h''_{i-1}`, `1 ≤ i ≤ D / 2`, are an M-sequence.
* `TopComb.ManifoldFaceNumbers.choose_mul_alternatingBetti_le`:
  `h_{r+1} - h_r ≥ (d+2 choose r+1) (β_r - β_{r-1} + ⋯)` for `r + 1 ≤ D / 2`.
* `TopComb.ManifoldFaceNumbers.choose_two_mul_finrank_homology_le`:
  `(d+2 choose 2) β_1 ≤ binom (n - d - 1) 2` for connected closed manifolds of dimension `d ≥ 3`.

## Examples

* `TopComb.ManifoldFaceNumbers.finrank_homology_projectivePlaneSix`,
  `TopComb.ManifoldFaceNumbers.finrank_homology_torusSeven`,
  `TopComb.ManifoldFaceNumbers.finrank_homology_complexProjectivePlaneNine`: the projective plane
  with 6, the torus with 7 and the complex projective plane with 9 vertices meet Kühnel's bound. The
  first two complexes are identified with these surfaces in the folder
  `TopComb.TriangulatedSurfaces`. That the polyhedron with 9 vertices is homeomorphic to `ℂP²` is a
  theorem of W. Kühnel and T. F. Banchoff; it is not proved here.
* `TopComb.ManifoldFaceNumbers.seven_le_faceCount`: a closed surface with `χ ≤ 0` needs at least 7
  vertices.
* `TopComb.ManifoldFaceNumbers.nine_le_faceCount`: a closed manifold of dimension 4 with `χ ≥ 3`
  needs at least 9 vertices.
* `TopComb.ManifoldFaceNumbers.two_mul_add_three_le`: a connected closed manifold of dimension
  `d ≥ 3` with nonzero first homology in characteristic two needs at least `2 d + 3` vertices.

## References

* I. Novik, *Upper bound theorems for homology manifolds*, Israel J. Math. 108 (1998), 45–82.
* I. Novik and E. Swartz, *Socles of Buchsbaum modules, complexes and posets*, arXiv:0711.0783.
* I. Novik and E. Swartz, *Gorenstein rings through face rings of manifolds*, arXiv:0806.1017.
* I. Novik and E. Swartz, *Applications of Klee's Dehn–Sommerville relations*, arXiv:0805.2773.
* K. Adiprasito, *Combinatorial Lefschetz theorems beyond positivity*, arXiv:1812.10454: the
  Lefschetz property for spheres and manifolds, and Kühnel's bounds for the rational Betti
  numbers up to the middle degree.
-/

@[expose] public section

open PreAbstractSimplicialComplex CategoryTheory AlgebraicTopology Module

namespace TopComb.ManifoldFaceNumbers

variable {ι : Type} [Fintype ι] [LinearOrder ι] {K : PreAbstractSimplicialComplex ι}
  {M : Type} [TopologicalSpace M] [T2Space M]

/-- A triangulation of a closed surface with `χ ≤ 0` has at least 7 vertices. The torus
`TopComb.ManifoldFaceNumbers.torusSeven` has 7 vertices. -/
theorem seven_le_faceCount [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] (hne : K ≠ ⊥)
    (e : Nerve.Poly K ≃ₜ M) (hchi : K.eulerChar ≤ 0) : 7 ≤ K.faceCount 0 := by
  have h1 := heawood_inequality hne e
  by_contra! hlt
  have h2 := Nat.choose_le_choose 2 (show K.faceCount 0 - 3 ≤ 3 by omega)
  rw [show Nat.choose 3 2 = 3 from rfl] at h2
  omega

/-- A triangulation of a closed manifold of dimension 4 with `χ ≥ 3` has at least 9 vertices. The
triangulation `TopComb.ManifoldFaceNumbers.complexProjectivePlaneNine` has 9 vertices. -/
theorem nine_le_faceCount [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (hne : K ≠ ⊥) (e : Nerve.Poly K ≃ₜ M) (hchi : 3 ≤ K.eulerChar) : 9 ≤ K.faceCount 0 := by
  have h1 := choose_mul_eulerChar_le_of_chartedSpace (m := 2) two_ne_zero hne e
  by_contra! hlt
  have h2 := Nat.choose_le_choose 3 (show K.faceCount 0 - 4 ≤ 4 by omega)
  rw [show Nat.choose 4 3 = 4 from rfl] at h2
  have h3 : (2 * 2 + 1).choose (2 + 1) = 10 := by decide
  rw [h3, Nat.sub_sub] at h1
  push_cast at h1
  omega

/-- A triangulation of a connected closed manifold `M` of dimension `d ≥ 3` with `H_1(M; F) ≠ 0` for
a field `F` of characteristic two has at least `2 d + 3` vertices. -/
theorem two_mul_add_three_le [PathConnectedSpace M] {d : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (F : Type) [Field F] [CharP F 2] (hd : 3 ≤ d)
    (hne : K ≠ ⊥) (e : Nerve.Poly K ≃ₜ M)
    (hH : finrank F (((singularHomologyFunctor (ModuleCat.{0} F) 1).obj
      (ModuleCat.of F F)).obj (TopCat.of M)) ≠ 0) : 2 * d + 3 ≤ K.faceCount 0 := by
  have h1 := (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hH)).trans
    (choose_two_mul_finrank_homology_le F hd hne e)
  by_contra! hlt
  have h2 := Nat.choose_le_choose 2 (show K.faceCount 0 - d - 1 ≤ d + 1 by omega)
  have h3 : (d + 2).choose 2 = (d + 1).choose 1 + (d + 1).choose 2 := Nat.choose_succ_succ' _ _
  rw [Nat.choose_one_right] at h3
  omega

end TopComb.ManifoldFaceNumbers
