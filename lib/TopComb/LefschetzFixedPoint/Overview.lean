module

public import TopComb.LefschetzFixedPoint.BooleanAutomorphisms
public import TopComb.LefschetzFixedPoint.CompleteLattices
public import TopComb.LefschetzFixedPoint.Lattices
public import TopComb.LefschetzFixedPoint.SimplicialLefschetz

/-!
# The Lefschetz fixed point theorem and fixed points in posets

This module imports the results on the Lefschetz fixed point theorem, on the Hopf trace formula for
simplicial maps, and on fixed points of maps of posets.

## The Lefschetz fixed point theorem

Let `X` be a compact Euclidean neighbourhood retract and `f : X → X` a map.

* `TopComb.IsENR.exists_isFixedPt_of_lefschetzNumber_ne_zero`: if the Lefschetz number of `f` over a
  field of characteristic zero is not zero, then `f` has a fixed point. The cases of finite
  simplicial complexes and finite CW complexes are
  `TopComb.exists_isFixedPt_realization_of_lefschetzNumber_ne_zero` and
  `TopComb.exists_isFixedPt_of_lefschetzNumber_ne_zero_of_cwComplex`.
* `TopComb.IsENR.exists_isFixedPt_of_homotopic_const`,
  `TopComb.IsENR.exists_isFixedPt_of_isSingularAcyclic`: maps that are homotopic to a constant map,
  and all self-maps of `ℚ`-acyclic spaces, have fixed points.

## The Hopf trace formula

Let `K` be a finite simplicial complex and `f : K → K` a simplicial map.

* `TopComb.sum_trace_simplicialMap`: the alternating sum of the traces of `f` on the reduced
  homology is `-1 + ∑ (-1)^{dim σ} ε(σ)`, where `σ` runs over the faces with `f(σ) = σ` and
  `ε(σ)` is the sign of the permutation of its vertices.
* `TopComb.lefschetzNumber_realizationMap_eq_finsum`: the sum `∑ (-1)^{dim σ} ε(σ)` is the Lefschetz
  number of the realization `|f|`, over any field.
* `TopComb.homologyMap_comp_orderedSimplicialHomologyIsoSingularHomology_hom`: the isomorphism of
  simplicial with singular homology is natural for all simplicial maps.

## Fixed points in posets

* `TopComb.exists_apply_eq_of_monotone`, `TopComb.mu_fixedPoints_of_monotone`: order-preserving
  self-maps of finite `ℚ`-acyclic posets have fixed points, and the Möbius number of the poset of
  the fixed points is zero.
* `TopComb.mu_lowerTwoCycles_of_antitone`, `TopComb.existsUnique_apply_eq_of_antitone`: the results
  for order-reversing maps.
* `TopComb.exists_apply_eq_of_monotone_diff_isCompl`,
  `TopComb.exists_apply_eq_of_not_complementedLattice` (Baclawski, Björner): the proper part of a
  finite lattice without the complements of an element, and the proper part of a noncomplemented
  finite lattice, have the fixed point property.
* `TopComb.card_fixedPointFree_orderIso_booleanProperPart`: the proper part of the Boolean lattice
  with `n` atoms has `(n - 1)!` automorphisms without fixed points.
* `TopComb.forall_exists_apply_eq_iff_forall_exists_isLUB` (Davis, Tarski): a lattice has the fixed
  point property if and only if it is complete.

## Examples

A reflection of the boundary of a triangle fixes one vertex and reverses the opposite edge. By the
formula with signs its Lefschetz number is `1 + 1 = 2`. The rotations of the boundary of a triangle
map no face onto itself, and their Lefschetz number is `0`.
-/

@[expose] public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopComb

/-- An exchange of the two vertices of an edge has sign `-1` on this edge. -/
theorem faceSign_swap_pair {ι : Type*} [DecidableEq ι] {a b : ι} (h : a ≠ b) :
    faceSign (Equiv.swap a b) {a, b} = -1 := by
  have hb : Set.BijOn (Equiv.swap a b) ({a, b} : Finset ι) ({a, b} : Finset ι) :=
    bijOn_iff_image_eq.2 (by simp [Finset.image_insert, Finset.pair_comm b a])
  let x : ({a, b} : Finset ι) := ⟨a, by simp⟩
  let y : ({a, b} : Finset ι) := ⟨b, by simp⟩
  have hxy : facePerm (Equiv.swap a b) {a, b} hb = Equiv.swap x y := by
    refine Equiv.ext fun z => ?_
    obtain rfl | rfl : z = x ∨ z = y := (Finset.mem_insert.1 z.2).imp Subtype.ext
      fun hz => Subtype.ext (Finset.mem_singleton.1 hz)
    · exact (Subtype.ext (Equiv.swap_apply_left a b)).trans (Equiv.swap_apply_left x y).symm
    · exact (Subtype.ext (Equiv.swap_apply_right a b)).trans (Equiv.swap_apply_right x y).symm
  rw [faceSign_eq_sign hb, hxy, Equiv.Perm.sign_swap fun e => h (congrArg Subtype.val e)]
  rfl

/-- A permutation of the vertices of a triangle, as a simplicial map of the boundary. -/
def triangleBoundaryMap (σ : Equiv.Perm (Fin 3)) :
    SimplicialMap (standardSuccSimplexBoundary 1).toPreAbstractSimplicialComplex
      (standardSuccSimplexBoundary 1).toPreAbstractSimplicialComplex where
  toFun := σ
  map_face' := by
    intro s hs
    obtain ⟨hs, hs'⟩ := mem_standardSuccSimplexBoundary_iff.1 hs
    refine mem_standardSuccSimplexBoundary_iff.2
      ⟨hs.image _, Finset.ssubset_univ_iff.2 fun h => hs'.ne ?_⟩
    rw [← Finset.card_eq_iff_eq_univ, ← Finset.card_image_of_injective s σ.injective, h,
      Finset.card_univ]

/-- The Lefschetz number of a permutation of the vertices of a triangle, as a sum over all proper
nonempty sets of vertices. -/
theorem lefschetzNumber_triangleBoundaryMap (σ : Equiv.Perm (Fin 3)) :
    (triangleBoundaryMap σ).realizationMap.lefschetzNumber ℚ =
      ((∑ s : Finset (Fin 3) with s.Nonempty ∧ s ≠ Finset.univ,
        (-1) ^ (s.card + 1) * faceSign σ s : ℤ) : ℚ) := by
  rw [lefschetzNumber_realizationMap_eq_finsum _ ℚ (Set.toFinite _)]
  congr 1
  refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
  congr 1
  ext s
  rw [Finset.mem_coe, Finset.mem_filter, ← Finset.ssubset_univ_iff]
  exact mem_standardSuccSimplexBoundary_iff.trans (and_iff_right (Finset.mem_univ s)).symm

/-- The reflection of the boundary of a triangle that exchanges two vertices has Lefschetz number
`2`. -/
theorem lefschetzNumber_triangleBoundaryMap_swap :
    (triangleBoundaryMap (Equiv.swap 0 1)).realizationMap.lefschetzNumber ℚ = 2 := by
  have h : ∑ s : Finset (Fin 3) with s.Nonempty ∧ s ≠ Finset.univ,
      (-1) ^ (s.card + 1) * faceSign (Equiv.swap (0 : Fin 3) 1) s = 2 := by
    rw [← Finset.sum_subset (s₁ := {{2}, {0, 1}}) (by decide) fun s _ hs => ?_,
      Finset.sum_pair (by decide), faceSign_swap_pair (by decide),
      faceSign_of_forall_eq (by decide), Finset.card_pair (by decide)]
    · norm_num
    · rw [faceSign_of_image_ne, mul_zero]
      revert s
      decide
  rw [lefschetzNumber_triangleBoundaryMap, h]
  norm_num

/-- The rotations of the boundary of a triangle have Lefschetz number `0`. -/
theorem lefschetzNumber_triangleBoundaryMap_finRotate :
    (triangleBoundaryMap (finRotate 3)).realizationMap.lefschetzNumber ℚ = 0 := by
  rw [lefschetzNumber_triangleBoundaryMap, Finset.sum_eq_zero fun s hs => ?_, Int.cast_zero]
  rw [faceSign_of_image_ne, mul_zero]
  revert s
  decide

/-- The proper part of the Boolean lattice with three atoms, a circle of six elements, has exactly
two automorphisms without fixed points. -/
theorem card_fixedPointFree_orderIso_booleanProperPart_fin_three :
    Nat.card {e : BooleanProperPart (Fin 3) ≃o BooleanProperPart (Fin 3) // ∀ s, e s ≠ s} = 2 := by
  rw [card_fixedPointFree_orderIso_booleanProperPart, Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

end TopComb
