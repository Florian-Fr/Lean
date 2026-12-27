module

public import TopComb.Polytopes.CyclicFaceVectors
public import TopComb.Polytopes.PolygonDiameters
public import TopComb.Polytopes.UnimodalFaceVectors

/-!
# Chapter 5: Numbers of faces

J. Matoušek, *Lectures on Discrete Geometry*, Sections 5.4 and 5.5, pp. 96 and 105.
-/

public section

open Set Convex TopComb.FaceNumbers TopComb.Polytope TopComb.Polytopes

namespace LecturesOnDiscreteGeometry

/-- **Polygons** (p. 96). A convex polygon has as many edges as vertices. -/
theorem page_96_polygons {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : IsPolytope P) (hd : affineDim P = 2) :
    {F | IsKFace P 1 F}.ncard = (P.extremePoints ℝ).ncard := by
  rw [← ncard_facets_eq_ncard_extremePoints hP hd]
  congr 1
  ext F
  rw [mem_ofPred_eq, mem_ofPred_eq, isKFace_def, isFacet_def, hd]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ⟨?_, by omega⟩, by omega⟩
  rintro rfl
  omega

/-- The g-vector of the example of a simplicial polytope whose f-vector is not unimodal. -/
private def exampleG : ℕ → ℕ :=
  Function.update (fun k => (148 + k - 1).choose k) 1 4203045807605

private theorem faceNumbers_exampleG : faceNumbersOfG 20 (fun j => exampleG j) 13 <
      faceNumbersOfG 20 (fun j => exampleG j) 12 ∧
    faceNumbersOfG 20 (fun j => exampleG j) 13 < faceNumbersOfG 20 (fun j => exampleG j) 14 := by
  simp only [faceNumbersOfG, gfEntry, exampleG, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- **Face numbers that are not unimodal** (p. 105). There is a simple polytope of dimension twenty
with fewer faces of dimension `7` than faces of dimension `6` and than faces of dimension `8`. So
its f-vector is not unimodal. -/
theorem page_105_not_unimodal :
    ∃ P : Set (EuclideanSpace ℝ (Fin 20)), IsPolytope P ∧ IsSimple P ∧ affineDim P = 20 ∧
      {F | IsKFace P 7 F}.ncard < {F | IsKFace P 6 F}.ncard ∧
      {F | IsKFace P 7 F}.ncard < {F | IsKFace P 8 F}.ncard := by
  have hg : TopComb.GTheorem.IsMSequence exampleG :=
    isMSequence_update_one (isMSequence_choose_add 148)
      (by simp only [Nat.add_sub_cancel, Nat.choose_one_right]; omega)
  obtain ⟨Q, hQ, hs, hdim, -, hf⟩ := exists_isSimplicial_fVector_eq (d := 20) (by omega) hg
  have hne : Q.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h, affineDim_empty] at hdim
    omega
  obtain ⟨P, hP, hPne, hPd, hpol⟩ : ∃ P : Set (EuclideanSpace ℝ (Fin 20)), IsPolytope P ∧
      P.Nonempty ∧ affineDim P = 20 ∧ IsCombinatoriallyPolar Q P := by
    have h := exists_isCombinatoriallyPolar hQ hne
    rwa [hdim] at h
  have h1 : ∀ k l, k + l + 1 = 21 → {F | IsKFace P l F}.ncard = fVector Q k := fun k l h => by
    rw [← fVector_succ]
    exact hpol.fVector_eq hQ hP (by rw [faceRank_of_nonempty hPne, hPd]; omega)
  obtain ⟨h2, h3⟩ := faceNumbers_exampleG
  rw [← hf 13 (by omega), ← hf 12 (by omega), Nat.cast_lt] at h2
  rw [← hf 13 (by omega), ← hf 14 (by omega), Nat.cast_lt] at h3
  refine ⟨P, hP, ?_, hPd, ?_, ?_⟩
  · exact (hpol.isSimplicial_iff hQ hP).1 hs
  · rw [h1 13 7 rfl, h1 14 6 rfl]
    exact h3
  · rw [h1 13 7 rfl, h1 12 8 rfl]
    exact h2

end LecturesOnDiscreteGeometry
