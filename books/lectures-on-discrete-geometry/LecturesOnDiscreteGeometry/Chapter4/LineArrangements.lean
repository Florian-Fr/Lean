module

public import TopComb.Arrangement.Zaslavsky.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Chapter 4: Vertices, edges and cells of an arrangement of lines

J. Matoušek, *Lectures on Discrete Geometry*, Section 4.1, pp. 42–43.

The lines are the zero sets of affine forms `f_i` on the plane that are not constant. A face of the
arrangement is the set `faceSet f σ` of the points with given signs `σ` of the forms; `faces f` is
the set of the sign vectors that occur and `faceDim f σ` the dimension of the face.
-/

public section

open Module TopComb.AffineArrangement

namespace LecturesOnDiscreteGeometry

variable {n : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}

/-- **Faces of a line arrangement** (p. 42). The nonempty faces are convex sets that partition the
plane. -/
theorem page_42_faces (f : Fin n → EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    (∀ σ, σ ∈ faces f ↔ (faceSet f σ).Nonempty) ∧ (∀ σ, Convex ℝ (faceSet f σ)) ∧
      ∀ x, ∃! σ, x ∈ faceSet f σ :=
  ⟨fun _ => Iff.rfl, convex_faceSet f, fun x => ⟨signVector f x, rfl, fun _ h => h.symm⟩⟩

private theorem finrank_hyperplane {g : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ} (hg : g.linear ≠ 0) :
    finrank ℝ (LinearMap.ker g.linear) = 1 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker g.linear
  rw [LinearMap.range_eq_top.2 (LinearMap.surjective hg), finrank_top, finrank_self,
    finrank_euclideanSpace_fin] at h1
  omega

private theorem direction_faceSpan_le {σ : Fin n → SignType} (hσ : σ ∈ faces f) {i : Fin n}
    (hi : σ i = 0) : (faceSpan f σ).direction ≤ LinearMap.ker (f i).linear := by
  obtain ⟨x, hx⟩ := hσ
  have hx' := faceSet_subset_faceSpan (f := f) (σ := σ) hx
  intro v hv
  have h1 := mem_faceSpan.1 (AffineSubspace.vadd_mem_of_mem_direction hv hx') i hi
  have h2 := mem_faceSpan.1 hx' i hi
  rw [AffineMap.map_vadd, h2] at h1
  simpa using h1

/-- **Cells** (p. 43). The cells, that is the faces of dimension two, are the faces on which no form
vanishes. They are open, and they are the connected components of the complement of the lines. -/
theorem page_43_cells (hf : ∀ i, (f i).linear ≠ 0) :
    (∀ σ ∈ faces f, faceDim f σ = 2 ↔ ∀ i, σ i ≠ 0) ∧
      (∀ σ : Fin n → SignType, (∀ i, σ i ≠ 0) → IsOpen (faceSet f σ)) ∧
      ∀ x : ↥{x | ∀ i, f i x ≠ 0},
        Subtype.val '' connectedComponent x = faceSet f (signVector f x) := by
  refine ⟨fun σ hσ => ⟨fun h i hi => ?_, fun h => ?_⟩, fun σ => isOpen_faceSet,
    fun x => image_connectedComponent_eq_faceSet (f := f) x⟩
  · have h1 := Submodule.finrank_mono (direction_faceSpan_le hσ hi)
    rw [finrank_hyperplane (hf i)] at h1
    unfold faceDim at h
    omega
  · have h1 : faceSpan f σ = ⊤ := by
      ext x
      simp [mem_faceSpan, h]
    rw [faceDim, h1, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]

/-- **Vertices** (p. 43). The faces of dimension zero are single points; each of them is the only
common point of the lines that contain it. -/
theorem page_43_vertices {σ : Fin n → SignType} (hσ : σ ∈ faces f) :
    faceDim f σ = 0 ↔ ∃ v, faceSet f σ = {v} ∧ ⋂ i ∈ {i | f i v = 0}, {x | f i x = 0} = {v} := by
  obtain ⟨v, hv⟩ := hσ
  have h0 : ∀ i, σ i = 0 ↔ f i v = 0 := fun i => by rw [← hv, signVector_eq_zero_iff]
  have h1 : (faceSpan f σ : Set _) = ⋂ i ∈ {i | f i v = 0}, {x | f i x = 0} := by
    ext x
    simp [mem_faceSpan, h0]
  have hv' : v ∈ faceSpan f σ := faceSet_subset_faceSpan (f := f) hv
  constructor
  · intro h
    have h2 : (faceSpan f σ : Set _) = {v} := by
      have h3 := Submodule.finrank_eq_zero.1 h
      refine Set.eq_singleton_iff_unique_mem.2 ⟨hv', fun x hx => ?_⟩
      have h4 := AffineSubspace.vsub_mem_direction hx hv'
      rw [h3, Submodule.mem_bot] at h4
      exact vsub_eq_zero_iff_eq.1 h4
    exact ⟨v, Set.eq_singleton_iff_unique_mem.2 ⟨hv, fun x hx => by
      simpa [h2] using faceSet_subset_faceSpan hx⟩, h1 ▸ h2⟩
  · rintro ⟨w, hw, -⟩
    have h2 := affineSpan_faceSet (f := f) ⟨v, hv⟩
    rw [hw] at h2
    rw [faceDim, ← h2, direction_affineSpan, vectorSpan_singleton, finrank_bot]

/-- **Edges** (p. 43). A face of dimension one lies on a line of the arrangement and spans this
line. -/
theorem page_43_edges (hf : ∀ i, (f i).linear ≠ 0) {σ : Fin n → SignType} (hσ : σ ∈ faces f)
    (h : faceDim f σ = 1) :
    ∃ i, faceSet f σ ⊆ {x | f i x = 0} ∧
      (affineSpan ℝ (faceSet f σ) : Set (EuclideanSpace ℝ (Fin 2))) = {x | f i x = 0} := by
  obtain ⟨i, hi⟩ : ∃ i, σ i = 0 := by
    by_contra! h1
    have := ((page_43_cells hf).1 σ hσ).2 h1
    omega
  have h2 := Submodule.eq_of_le_of_finrank_eq (direction_faceSpan_le hσ hi)
    (by rw [finrank_hyperplane (hf i)]; exact h)
  have h4 := affineSpan_faceSet hσ
  obtain ⟨x, hx⟩ := hσ
  have hx' := faceSet_subset_faceSpan (f := f) (σ := σ) hx
  have h3 : (faceSpan f σ : Set (EuclideanSpace ℝ (Fin 2))) = {x | f i x = 0} := by
    ext y
    refine ⟨fun hy => mem_faceSpan.1 hy i hi, fun hy => ?_⟩
    rw [SetLike.mem_coe, ← AffineSubspace.vsub_right_mem_direction_iff_mem hx', h2,
      LinearMap.mem_ker, AffineMap.linear_apply_vsub, mem_faceSpan.1 hx' i hi,
      vsub_eq_sub, sub_zero]
    exact hy
  exact ⟨i, h3 ▸ faceSet_subset_faceSpan, h4 ▸ h3⟩

end LecturesOnDiscreteGeometry
