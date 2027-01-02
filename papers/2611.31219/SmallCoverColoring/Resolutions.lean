module

public import SmallCoverColoring.Truncations

/-!
# The resolution of a labelling

This file contains Theorem 5 and Proposition 6 of arXiv:2611.31219. A labelling is a function `ν` on
sets, of which only the values at the facets are relevant. `IsResolution k X (P, ν) (P', ν')` means
that the labelled polytope `(P', ν')` is obtained by a resolution with labels in `X`.

## Main results

* `SmallCoverColoring.isNonsingularLabelling_iff`: a labelling is a characteristic map if and only
  if there is no circuit face.
* `SmallCoverColoring.theorem_5`, `SmallCoverColoring.theorem_5_labels`: Theorem 5.
* `SmallCoverColoring.proposition_6`: Proposition 6.

## References

* Dj. Baralić, R. Škrekovski, *Upper bound 2ⁿ − 1 for chromatic number of orbit polytope of a small
  cover is attained for every n ≥ 4*, arXiv:2611.31219.
-/

@[expose] public section

open Set Convex Relation TopComb.Polytopes TopComb.Polytope TopComb.QuasitoricManifolds

namespace SmallCoverColoring

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {k : Type*} {U : Type u} [Field k] [AddCommGroup U] [Module k U] [FiniteDimensional k U]
  {P : Set E}

/-- A labelling is a characteristic map if and only if there is no circuit face. -/
theorem isNonsingularLabelling_iff (hP : IsPolytope P) (hs : IsSimple P)
    (hd : affineDim P = Module.finrank k U) (ν : Set E → U) :
    IsNonsingularLabelling k P ν ↔ ∀ C, ¬ IsCircuitFace k P ν C := by
  classical
  obtain ⟨s, e, h, -⟩ := exists_isNumberedPair hP hs hd ν
  rw [h.isNonsingularLabelling_iff rfl, eq_empty_iff_forall_notMem]
  refine ⟨fun h1 C hC => ?_, fun h1 C hC => h1 _ (h.isCircuitFace_iff.2 ⟨C, hC, rfl⟩)⟩
  obtain ⟨D, hD, -⟩ := h.isCircuitFace_iff.1 hC
  exact h1 D hD

/-- **Theorem 5 of arXiv:2611.31219.** Let `P` be a simple polytope of dimension `d`, let `ν` be a
labelling of its facets by vectors of a vector space `U` of dimension `d`, and let `X ⊆ U` be a set
that spans `U`. Then `ν` has a resolution with labels from `X`. The result is a simple polytope of
dimension `d`. -/
theorem theorem_5 (hP : IsPolytope P) (hs : IsSimple P) (hd : affineDim P = Module.finrank k U)
    (ν : Set E → U) {X : Set U} (hX : Submodule.span k X = ⊤) :
    ∃ (P' : Set E) (ν' : Set E → U), IsResolution k X (P, ν) (P', ν') ∧ IsPolytope P' ∧
      IsSimple P' ∧ affineDim P' = affineDim P := by
  obtain ⟨⟨P', ν'⟩, h⟩ := exists_isResolution hP hs hd ν hX
  obtain ⟨h1, h2, h3, -⟩ := h.isPolytope_isSimple hP hs
  exact ⟨P', ν', h, h1, h2, h3⟩

/-- The remark before Theorem 5 of arXiv:2611.31219. If no label of `ν` is zero, then a resolution
truncates only faces of codimension at least `2`, and all original facets are kept with their
labels. -/
theorem theorem_5_labels (hP : IsPolytope P) (hs : IsSimple P)
    (hd : affineDim P = Module.finrank k U) {ν : Set E → U} (h0 : ∀ F, IsFacet P F → ν F ≠ 0)
    {X : Set U} {P' : Set E} {ν' : Set E → U} (h : IsResolution k X (P, ν) (P', ν')) :
    ReflTransGen (TruncationStep 2) P P' ∧
      ∀ F, IsFacet P F → IsFacet P' (F ∩ P') ∧ ν' (F ∩ P') = ν F := by
  refine ⟨h.truncationSteps hP hs fun C hC => ?_, fun F hF => h.label_eq hP hs hd hF (h0 F hF)⟩
  by_contra! hlt
  obtain ⟨F, rfl⟩ := Finset.card_eq_one.1
    (le_antisymm (by omega) hC.isCircuit.nonempty.card_pos : C.card = 1)
  exact hC.isCircuit.1 (by simpa using h0 F (hC.isFacet F (by simp)))

/-- **Proposition 6 of arXiv:2611.31219.** Let `P` be obtained from `P₀` by a resolution of `ν`. Let
`S` be a set of original facets with a common point in `P₀`. Then these facets have a common point
in `P` if and only if `ν(S)` is linearly independent. The labels may be zero. -/
theorem proposition_6 {P₀ : Set E} (hP₀ : IsPolytope P₀) (hs : IsSimple P₀)
    (hd : affineDim P₀ = Module.finrank k U) {ν ν' : Set E → U} {X : Set U}
    (h : IsResolution k X (P₀, ν) (P, ν')) {S : Set (Set E)} (hS : ∀ F ∈ S, IsFacet P₀ F)
    (hne : (P₀ ∩ ⋂₀ S).Nonempty) : (P ∩ ⋂₀ S).Nonempty ↔ LinearIndepOn k ν S :=
  h.nonempty_inter_iff hP₀ hs hd hS hne

end SmallCoverColoring
