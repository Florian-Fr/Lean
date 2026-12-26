module

public import TopComb.SubwordComplexes.BruhatEulerian
public import TopComb.SubwordComplexes.Multitriangulations

/-!
# Bruhat order, subword complexes and multitriangulations

Let `cs : CoxeterSystem M W` be a Coxeter system. The Bruhat order `cs.BruhatLE`, the Demazure
product `cs.demazureProd` and their basic properties, among them the subword property, the lifting
property and the chain property, are in `TauCeti.GroupTheory.Coxeter`.

## Subword complexes

Let `q : ι → B` be a family of letters, `S` a finite set of positions and `w : W`. The faces of the
subword complex `TopComb.subwordComplex cs q S w` are the nonempty sets `F ⊆ S` such that the word
of `S \ F` contains a reduced word for `w` (A. Knutson and E. Miller).

* `TopComb.SubwordComplex.isGreatest_demazureProd`: the Demazure product of a word is the greatest
  product of a subword.
* `TopComb.SubwordComplex.isVertexDecomposable_subwordComplex`,
  `TopComb.SubwordComplex.isShellable_subwordComplex`: subword complexes are vertex decomposable and
  shellable.
* `TopComb.SubwordComplex.isCombinatorialSphere_iff`,
  `TopComb.SubwordComplex.isCombinatorialBall_iff`: **for a word that contains a reduced word for
  `w` and has `ℓ w + d + 1` letters, `d ≥ 0`, the subword complex is a sphere of dimension `d` if
  the Demazure product of the word is `w`, and a ball of dimension `d` otherwise.** If the word does
  not contain a reduced word for `w`, the complex has no faces.
* `TopComb.SubwordComplex.mem_pseudomanifoldBoundary_iff`: the faces in the boundary.

## The Bruhat order

`TopComb.BruhatPoset cs` is the group `W` as a poset with the Bruhat order.

* `TopComb.BruhatPoset.instGradeOrder`, `TopComb.BruhatPoset.isThinPoset`,
  `TopComb.BruhatPoset.isEulerianPoset`: it is graded, thin and Eulerian.
* `TopComb.BruhatPoset.isShellable_orderComplex_Ioo`,
  `TopComb.BruhatPoset.nonempty_homeomorph_sphere_Ioo`: **open intervals are shellable spheres**
  (A. Björner and M. Wachs).

## Multitriangulations

* `TopComb.multitriangulationComplex_eq_subwordComplex`: the sets of diagonals of a convex polygon
  without `k + 1` pairwise crossing ones form a subword complex (C. Stump).
* `TopComb.nonempty_homeomorph_sphere_multitriangulationComplex`: this complex is a sphere.

## Examples

* The pentagon has five diagonals. In lexicographic order they give the word
  `s₀ s₁ s₀ s₁ s₀` of the symmetric group of three elements. The subword complex of this word and of
  `w₀ = s₀ s₁ s₀` is the circle with five vertices; its five edges are the triangulations of the
  pentagon.
* In the symmetric group of three elements, the open interval between `1` and `w₀` in the Bruhat
  order has the four elements `s₀`, `s₁`, `s₀ s₁`, `s₁ s₀`. Its order complex is the circle with
  four vertices.
-/

@[expose] public section

open TauCeti TauCeti.AbstractSimplicialComplex

namespace TopComb

/-- The diagonals of the pentagon, and the word they give. -/
example : relevantDiagonals 1 5 =
    {toLex (0, 2), toLex (0, 3), toLex (1, 3), toLex (1, 4), toLex (2, 4)} := by decide

/-- The complex of the triangulations of the pentagon is a circle. -/
example : Nonempty (Nerve.Poly (multitriangulationComplex 1 5) ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  nonempty_homeomorph_sphere_multitriangulationComplex le_rfl (by norm_num)

/-- The complex of the sets of diagonals of the heptagon without three pairwise crossing ones is a
sphere of dimension three. -/
example : Nonempty (Nerve.Poly (multitriangulationComplex 2 7) ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  nonempty_homeomorph_sphere_multitriangulationComplex (by norm_num) (by norm_num)

/-- The order complex of the open interval between the identity and the longest element of the
symmetric group of three elements is a circle. -/
example : Nonempty ((orderComplex (Set.Ioo (⊥ : BruhatPoset (permCoxeterSystem 3))
    (BruhatPoset.of _ Fin.revPerm))).Realization ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  refine BruhatPoset.nonempty_homeomorph_sphere_Ioo (d := 1) bot_le ?_
  rw [BruhatPoset.val_of, BruhatPoset.val_bot, CoxeterSystem.length_one, length_revPerm]
  decide

end TopComb
