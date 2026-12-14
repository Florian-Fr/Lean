module

public import TopComb.Obstruction.DegreeCalculus

@[expose] public section

/-!
# Brouwer degree as a sum of local indices

For a continuous map on an open subset of a finite-dimensional real normed space,
the Brouwer degree at a point with finite preimage is the sum of the local homological
indices at its preimages. Together with the boundary-degree formula, this is the
local-degree identity of Lemma 2.1 of arXiv:1902.00935.
-/

noncomputable section

open Set Module TopologicalSpace TauCeti

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An open domain in the fixed Euclidean coordinates used to compute degree. -/
def brouwerCoordinateDomain {Ω : Set E} (hΩ : IsOpen Ω) :
    Opens (EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
  ⟨euclidCoord E '' Ω, (euclidCoord E).toHomeomorph.isOpen_image.mpr hΩ⟩

/-- The restriction of a continuous map to its open domain in Euclidean coordinates. -/
def brouwerCoordinateMap {f : E → E} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : ContinuousOn f Ω) :
    C(brouwerCoordinateDomain hΩ, EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
  ⟨fun y => euclidCoord E (f ((euclidCoord E).symm y.val)),
    (euclidCoord E).continuous.comp <| hf.comp_continuous
      ((euclidCoord E).symm.continuous.comp continuous_subtype_val) fun y => by
        obtain ⟨x, hx, hxy⟩ := y.property
        rwa [← hxy, ContinuousLinearEquiv.symm_apply_apply]⟩

/-- The local homological index of a map on an open domain, with value zero outside the
domain. The same Euclidean orientation is used on source and target. -/
def brouwerLocalIndex {f : E → E} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : ContinuousOn f Ω) (x : E) : ℤ := by
  classical
  exact if hx : x ∈ Ω then
    ((euclidOrientation (finrank ℝ E)).comap
      (brouwerCoordinateDomain hΩ).isOpenEmbedding').localIndex
        (euclidOrientation (finrank ℝ E)) (brouwerCoordinateMap hΩ hf)
        ⟨euclidCoord E x, ⟨x, hx, rfl⟩⟩
  else 0

/-- The local-index sum in Lemma 2.1 of arXiv:1902.00935. Finiteness of the fiber suffices;
the map need not be differentiable or a local homeomorphism at its preimages. -/
theorem brouwerDegree_eq_sum_localIndex {f : E → E} {Ω : Set E} {p : E}
    (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω) (hfin : {x ∈ Ω | f x = p}.Finite) :
    brouwerDegree f Ω p = ∑ x ∈ hfin.toFinset, brouwerLocalIndex hΩ hf x := by
  let L := euclidCoord E
  let o := euclidOrientation (finrank ℝ E)
  let U := brouwerCoordinateDomain hΩ
  let g := brouwerCoordinateMap hΩ hf
  have hd := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := finrank ℝ E)
  have hmem (y : U) : g y = L p ↔ f (L.symm y.val) = p := by
    change L (f (L.symm y.val)) = L p ↔ _
    exact L.injective.eq_iff
  have hdomain (y : U) : L.symm y.val ∈ Ω := by
    obtain ⟨x, hx, hxy⟩ := y.property
    rwa [← hxy, L.symm_apply_apply]
  have hfinU : (g ⁻¹' {L p}).Finite := by
    refine (hfin.preimage (f := fun y : U => L.symm y.val)
      (fun y _ z _ h => Subtype.ext ?_)).subset (fun y hy => ⟨hdomain y, (hmem y).mp hy⟩)
    simpa using congrArg L h
  rw [brouwerDegree_def f Ω p L o, dite_eq_left ⟨hΩ, hf⟩]
  change (o.comap U.isOpenEmbedding').localDegree o hd g (L p) = _
  rw [(o.comap U.isOpenEmbedding').localDegree_eq_sum_localIndex o hd hd g hfinU]
  refine Finset.sum_bij (fun y _ => L.symm y.val) ?_ ?_ ?_ ?_
  · intro y hy
    rw [Finite.mem_toFinset] at hy ⊢
    exact ⟨hdomain y, (hmem y).mp hy⟩
  · intro y _ z _ h
    exact Subtype.ext (by simpa using congrArg L h)
  · intro x hx
    rw [Finite.mem_toFinset] at hx
    refine ⟨⟨L x, x, hx.1, rfl⟩, ?_, by simp⟩
    rw [Finite.mem_toFinset, mem_preimage, mem_singleton_iff, hmem]
    simpa using hx.2
  · intro y _
    rw [brouwerLocalIndex, dite_eq_left (hdomain y)]
    congr 1
    exact Subtype.ext (L.apply_symm_apply y.val).symm

end TopComb
