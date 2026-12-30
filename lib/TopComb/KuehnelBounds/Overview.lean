module

public import TopComb.KuehnelBounds.Embeddings
public import TopComb.KuehnelBounds.Example
public import TopComb.KuehnelBounds.Subcomplexes

/-!
# Kühnel's bounds for triangulated manifolds: overview and examples

This is the entry module of the folder `TopComb.KuehnelBounds`. Let `K` be a triangulation with `n`
vertices of a closed topological manifold `M` of dimension `d`, let `D = d + 1`, and let `b_i` be
the dimension of the reduced homology of `M` in degree `i`. The coefficients are a field of
characteristic two, or a field of characteristic zero where this is stated. The theorems hold for
all closed homology manifolds over a field of characteristic two
(`TopComb.ManifoldFaceNumbers.IsHomologyManifold`).

## Betti numbers and the number of vertices

* `TopComb.KuehnelBounds.choose_mul_finrank_singularHomology_le`,
  `TopComb.KuehnelBounds.choose_mul_finrank_singularHomology_le_of_charZero`: **Kühnel's bounds**
  `(D+1 choose j) b_{j-1} ≤ binom (n - D + j - 2) j` for `1 ≤ j ≤ D / 2`, with coefficients of
  characteristic two and zero. For homology manifolds:
  `TopComb.KuehnelBounds.choose_mul_finrank_le`,
  `TopComb.KuehnelBounds.choose_mul_finrank_le_of_charZero`.
* `TopComb.KuehnelBounds.finrank_eq_zero_of_eq`, `TopComb.KuehnelBounds.mem_of_eq`: in the case of
  equality the reduced homology in the degrees below `j - 1` vanishes and all sets of at most `j`
  vertices are faces.
* `TopComb.KuehnelBounds.choose_mul_finrank_le_pseudopower`: a bound in terms of the face numbers.
* `TopComb.KuehnelBounds.exists_isMSequence_lefschetz`: the M-sequences behind the bounds.
* `TopComb.KuehnelBounds.finrank_homologyOfCard_le_of_charZero`: the Betti numbers of a finite
  complex in characteristic zero are at most the Betti numbers over every other field.

For manifolds of dimension `2 m` the bound for the middle Betti number,
`(2m+1 choose m+1) b_m ≤ binom (n - m - 2) (m + 1)`, is in the folder
`TopComb.ManifoldFaceNumbers`: `TopComb.ManifoldFaceNumbers.choose_mul_finrank_homology_le`.

## Subcomplexes

Let `M` have dimension `2 m ≥ 2`, with coefficients of characteristic two.

* `TopComb.KuehnelBounds.faceCount_le_middle_of_chartedSpace`: the face numbers of a subcomplex of
  `K` satisfy `f_m ≤ (m + 2) f_{m-1} + (2m+1 choose m) b_m`.
* `TopComb.KuehnelBounds.choose_le_middle_of_chartedSpace`: if all sets of `m + 1` elements of a set
  of `r` vertices are faces, then `binom (r - m - 2) (m + 1) ≤ (2m+1 choose m+1) b_m`.

## Embeddings

The same two inequalities hold for piecewise linear embeddings in a closed piecewise linear manifold
of dimension `2 m ≥ 2`, which need not extend to a triangulation of the manifold.

* `TopComb.KuehnelBounds.choose_le_middle_of_skeleton`: **Kühnel's conjecture for piecewise linear
  embeddings**. If the `m`-skeleton of the `n`-simplex embeds, then
  `binom (n - m - 1) (m + 1) ≤ (2m+1 choose m+1) b_m`. The general form is
  `TopComb.KuehnelBounds.choose_le_middle_of_isPLOn`.
* `TopComb.KuehnelBounds.faceCount_le_middle_of_isPLOn`: the bound for the face numbers.

The passage from embeddings to subcomplexes of triangulations is due to K. Adiprasito and Z.
Patáková.

## Examples

* `TopComb.KuehnelBounds.finrank_homology_manifoldNine`: a manifold of dimension 3 with 9 vertices
  and `b_1 = 1` that meets the bound `10 b_1 ≤ binom (n - 4) 2`.
* `TopComb.KuehnelBounds.two_mul_add_four_le`: a closed manifold of dimension `d` with `b_i ≠ 0`,
  where `1 ≤ i` and `i + 1 ≤ D / 2`, needs at least `2 d + 4 - i` vertices. The manifold with 9
  vertices shows that this is sharp for `d = 3`, `i = 1`.
* `TopComb.KuehnelBounds.choose_two_le_of_surface`: if the complete graph with `r` vertices is a
  subcomplex of a triangulation of a closed surface, then `binom (r - 3) 2 ≤ 3 b_1`; for the torus
  this gives `r ≤ 7` (`TopComb.KuehnelBounds.card_le_seven`). The complexes
  `TopComb.MonomialIdeals.projectivePlaneSix` and `TopComb.ManifoldFaceNumbers.torusSeven` are cases
  of equality.

## Scope

W. Kühnel conjectured the bounds. K. Adiprasito stated and proved them for the rational Betti
numbers of all closed rational homology manifolds. The theorems of this folder apply to rational
homology manifolds that are homology manifolds over the field with two elements. Triangulated
topological manifolds, orientable or not, have this property. The suspension of the real projective
space of dimension 3 is a rational homology manifold without this property.

In the theorems on subcomplexes and embeddings the Betti number has coefficients of characteristic
two. The bounds for complete skeleta do not hold with rational coefficients for nonorientable
manifolds: the triangulation of the projective plane with 6 vertices contains the complete graph
with 6 vertices, and the first rational Betti number of the projective plane is zero.

## References

* W. Kühnel, *Tight polyhedral submanifolds and tight triangulations*, Lecture Notes in Math. 1612,
  Springer, 1995.
* K. Adiprasito, *Combinatorial Lefschetz theorems beyond positivity*, arXiv:1812.10454, Section
  1.6 (1) and Remark 4.9.
* K. Adiprasito and Z. Patáková, *A higher-dimensional version of Fáry's theorem*,
  arXiv:2404.12265.
* I. Novik and E. Swartz, *Socles of Buchsbaum modules, complexes and posets*, arXiv:0711.0783.
* I. Novik and E. Swartz, *Gorenstein rings through face rings of manifolds*, arXiv:0806.1017.
* S. Papadakis and V. Petrotou, *The characteristic 2 anisotropicity of simplicial spheres*,
  arXiv:2012.09815.
-/

@[expose] public section

open PreAbstractSimplicialComplex CategoryTheory AlgebraicTopology Module

namespace TopComb.KuehnelBounds

variable {ι : Type} [Finite ι] [LinearOrder ι] {K : PreAbstractSimplicialComplex ι} {M : Type}
  [TopologicalSpace M] [T2Space M] (F : Type) [Field F]

/-- **The number of vertices of a manifold with homology in degree `i`.** Let `K` be a triangulation
of a closed topological manifold `M` of dimension `d` with `H_i(M; F) ≠ 0`, where `F` is a field of
characteristic two or zero, `1 ≤ i` and `i + 1 ≤ (d + 1) / 2`. Then `K` has at least `2 d + 4 - i`
vertices. -/
theorem two_mul_add_four_le {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    (hF : CharP F 2 ∨ CharZero F) (hne : K ≠ ⊥) (e : Nerve.Poly K ≃ₜ M) {i : ℕ} (hi : 1 ≤ i)
    (hid : 2 * (i + 1) ≤ d + 1) (hH : finrank F (((singularHomologyFunctor (ModuleCat.{0} F) i).obj
      (ModuleCat.of F F)).obj (TopCat.of M)) ≠ 0) : 2 * d + 4 ≤ K.faceCount 0 + i := by
  have h1 : (d + 2).choose (i + 1) * (finrank F (((singularHomologyFunctor (ModuleCat.{0} F)
      (i + 1 - 1)).obj (ModuleCat.of F F)).obj (TopCat.of M)) - (if i + 1 = 1 then 1 else 0)) ≤
        (K.faceCount 0 - (d + 1) + (i + 1) - 2).choose (i + 1) := by
    rcases hF with hF | hF
    · exact choose_mul_finrank_singularHomology_le F hne e (Nat.succ_le_succ (Nat.zero_le i)) hid
    · exact choose_mul_finrank_singularHomology_le_of_charZero F hne e
        (Nat.succ_le_succ (Nat.zero_le i)) hid
  rw [Nat.add_sub_cancel, ite_eq_right (by omega), Nat.sub_zero] at h1
  have h2 := (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hH)).trans h1
  by_contra! hlt
  have h3 := Nat.choose_le_choose (i + 1)
    (show K.faceCount 0 - (d + 1) + (i + 1) - 2 ≤ d + 1 by omega)
  have h4 : (d + 2).choose (i + 1) = (d + 1).choose i + (d + 1).choose (i + 1) :=
    Nat.choose_succ_succ' _ _
  have h5 : 0 < (d + 1).choose i := Nat.choose_pos (by omega)
  omega

variable [CharP F 2] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

/-- **Complete graphs in triangulated surfaces.** If any two vertices of a set of `r` vertices of a
triangulation of a closed surface `M` are joined by an edge, then
`binom (r - 3) 2 ≤ 3 dim H_1(M; F)` for every field `F` of characteristic two. -/
theorem choose_two_le_of_surface (hne : K ≠ ⊥) (e : Nerve.Poly K ≃ₜ M) {W : Finset ι}
    (hW : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → {x, y} ∈ K) :
    (W.card - 3).choose 2 ≤ 3 * finrank F (((singularHomologyFunctor (ModuleCat.{0} F) 1).obj
      (ModuleCat.of F F)).obj (TopCat.of M)) := by
  refine choose_le_middle_of_chartedSpace (m := 1) F one_ne_zero hne e fun σ hσ hc => ?_
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
  exact hW x (hσ (by simp)) y (hσ (by simp)) hxy

/-- A complete graph in a triangulation of a closed surface with `dim H_1(M; F) ≤ 2`, for example of
the torus, has at most 7 vertices. The triangulation `TopComb.ManifoldFaceNumbers.torusSeven` of the
torus contains the complete graph with 7 vertices. -/
theorem card_le_seven (hne : K ≠ ⊥) (e : Nerve.Poly K ≃ₜ M) {W : Finset ι}
    (hW : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → {x, y} ∈ K)
    (hH : finrank F (((singularHomologyFunctor (ModuleCat.{0} F) 1).obj
      (ModuleCat.of F F)).obj (TopCat.of M)) ≤ 2) : W.card ≤ 7 := by
  have h1 := choose_two_le_of_surface F hne e hW
  by_contra! hlt
  have h2 := Nat.choose_le_choose 2 (show 5 ≤ W.card - 3 by omega)
  rw [show Nat.choose 5 2 = 10 by decide] at h2
  omega

end TopComb.KuehnelBounds
