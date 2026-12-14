module

public import TopComb.FairDivision.Basic
public import TauCeti.Analysis.Convex.SimplicialComplex.Interpolation
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

/-!
# Piecewise affine interpolation on a finite triangulation

The interpolation theorem is provided by TauCeti. We record its behavior on
convex combinations explicitly, so several labelings can use the same face
and the same barycentric coordinates.
-/

noncomputable section

-- The paper uses Mathlib's set of barycentric coordinates.
-- Mathlib deprecates `stdSimplex` for the bundled `StdSimplex`, which has a different type.
set_option linter.deprecated false

open Set Geometry
open scoped BigOperators

namespace TopComb.FairDivision

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous interpolation of vertex values, with its common-barycentric
coordinate formula on every face. -/
structure VertexInterpolation (T : SimplicialComplex ℝ E) (h : E → F) where
  toFun : E → F
  continuousOn : ContinuousOn toFun T.space
  combination : ∀ s ∈ T.faces, ∀ w : E → ℝ,
    (∀ v ∈ s, 0 ≤ w v) → (∑ v ∈ s, w v = 1) →
    toFun (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v • h v

instance {T : SimplicialComplex ℝ E} {h : E → F} :
    CoeFun (VertexInterpolation T h) (fun _ => E → F) := ⟨VertexInterpolation.toFun⟩

/-- Finite geometric simplicial complexes admit continuous interpolation of
arbitrary vertex values. -/
theorem exists_vertexInterpolation (T : SimplicialComplex ℝ E)
    (hfin : T.faces.Finite) (h : E → F) : Nonempty (VertexInterpolation T h) := by
  classical
  let : Fintype T.faces := hfin.fintype
  obtain ⟨f, hfc, _, hfa⟩ := T.exists_continuousOn_simplexwise_affine
    (locallyFinite_of_finite _) h
  refine ⟨⟨f, hfc, ?_⟩⟩
  intro s hs w hw0 hw1
  obtain ⟨A, hAv, hAf⟩ := hfa s hs
  have hx : (∑ v ∈ s, w v • v) ∈ convexHull ℝ (s : Set E) :=
    (convex_convexHull ℝ _).sum_mem hw0 hw1
      (fun v hv => subset_convexHull ℝ _ hv)
  rw [hAf hx]
  calc
    A (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v • A v := by
      have hm := s.map_affineCombination id w hw1 A.toAffineMap
      simpa only [affineCombination_eq_centerMass hw1,
        Finset.centerMass_eq_of_sum_1 _ _ hw1, Function.comp_apply, id_eq,
        ContinuousAffineMap.coe_toAffineMap] using hm
    _ = ∑ v ∈ s, w v • h v := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [hAv hv]

/-- A chosen interpolation; its values outside the complex are immaterial. -/
def vertexInterpolation (T : SimplicialComplex ℝ E)
    (hfin : T.faces.Finite) (h : E → F) : VertexInterpolation T h :=
  Classical.choice (exists_vertexInterpolation T hfin h)

omit [FiniteDimensional ℝ E] in
/-- A point of a face has common barycentric coordinates for every
interpolation on that face. -/
theorem VertexInterpolation.exists_weights
    {s : Finset E} {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∃ w : E → ℝ, (∀ v ∈ s, 0 ≤ w v) ∧ (∑ v ∈ s, w v = 1) ∧
      (∑ v ∈ s, w v • v) = x :=
  Finset.mem_convexHull'.mp hx

/-- A triangulation face has at most as many vertices as the original
simplex. This compares affine spans directly, avoiding a dimension calculation. -/
theorem card_face_le {n : ℕ}
    {T : SimplicialComplex ℝ (Fin (n + 1) → ℝ)}
    (hspace : T.space = stdSimplex ℝ (Fin (n + 1)))
    {s : Finset (Fin (n + 1) → ℝ)} (hs : s ∈ T.faces) : s.card ≤ n + 1 := by
  classical
  let b : Finset (Fin (n + 1) → ℝ) := Finset.univ.image (fun i => Pi.single i (1 : ℝ))
  have hb : (b : Set (Fin (n + 1) → ℝ)) = range (fun i => Pi.single i (1 : ℝ)) := by
    simp [b]
  have hsub : (s : Set (Fin (n + 1) → ℝ)) ⊆
      ↑(affineSpan ℝ (b : Set (Fin (n + 1) → ℝ))) := by
    intro v hv
    have hvΔ : v ∈ stdSimplex ℝ (Fin (n + 1)) := hspace ▸ T.subset_space hs hv
    rw [← convexHull_rangle_single_eq_stdSimplex, ← hb] at hvΔ
    exact convexHull_subset_affineSpan _ hvΔ
  exact ((T.indep hs).card_le_card_of_subset_affineSpan hsub).trans
    ((Finset.card_image_le).trans_eq (by simp))

/-- A full-dimensional face of a triangulation of the simplex is a facet. -/
theorem mem_facets_of_card_eq {n : ℕ}
    {T : SimplicialComplex ℝ (Fin (n + 1) → ℝ)}
    (hspace : T.space = stdSimplex ℝ (Fin (n + 1)))
    {s : Finset (Fin (n + 1) → ℝ)} (hs : s ∈ T.faces)
    (hcard : s.card = n + 1) : s ∈ T.facets := by
  refine T.mem_facets.mpr ⟨hs, ?_⟩
  intro t ht hst
  apply Finset.eq_of_subset_of_card_le hst
  rw [hcard]
  exact card_face_le hspace ht

end TopComb.FairDivision
