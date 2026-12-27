module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TopComb.VoronoiDiagrams.ParaboloidLifting

/-!
# Polyhedra and sections of power diagrams

Every nonvertical hyperplane of `E × ℝ` is the lifted hyperplane of one site with one weight. So the
projection of every intersection of upper half-spaces is a power diagram, while Voronoi diagrams
give special polyhedra. The restriction of a power diagram to an affine subspace is a power diagram:
the sites are projected orthogonally, and the squared distance from the subspace is subtracted from
the weight.

## Main results

* `exists_liftedHyperplane_eq`: nonvertical hyperplanes are lifted hyperplanes.
* `exists_powerCell_projection`: **the projection of the intersection of finitely many nonvertical
  upper half-spaces is a power diagram**.
* `exists_dist_sq_comp_eq`: the squared distance from a point on an affine subspace.
* `exists_powerCell_section`: **a section of a power diagram by an affine subspace is a power
  diagram**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 5.7, Bibliography and remarks.
-/

public section

open Set Convex Module TopComb.Polytopes TopComb.PowerDiagrams
open scoped RealInnerProductSpace

namespace TopComb.VoronoiDiagrams

variable {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Every nonvertical hyperplane is the lifted hyperplane of a site with a weight.** -/
theorem exists_liftedHyperplane_eq {h : AffineSubspace ℝ (E × ℝ)} (hh : IsNonvertical h) :
    ∃ (p : E) (w : ℝ), liftedHyperplane p w = h := by
  refine ⟨(2 : ℝ)⁻¹ • (graphDualPoint h).1,
    ‖(2 : ℝ)⁻¹ • (graphDualPoint h).1‖ ^ 2 - (graphDualPoint h).2, ?_⟩
  rw [liftedHyperplane, smul_inv_smul₀ two_ne_zero, sub_sub_cancel]
  exact graphDual_graphDualPoint hh

/-- **Projections of polyhedra are power diagrams**: let `h i` be finitely many nonvertical
hyperplanes of `E × ℝ`, and let `P` be the polyhedron of the points on or above all of them. There
are sites and weights such that the nonempty proper faces of `P` correspond to the faces of the
power diagram, by the projection to `E`. The cell of `i` is the set of the points of `E` above which
`h i` is the highest of the hyperplanes. -/
theorem exists_powerCell_projection [Finite ι] {h : ι → AffineSubspace ℝ (E × ℝ)}
    (hh : ∀ i, IsNonvertical (h i)) :
    ∃ (p : ι → E) (w : ι → ℝ), (∀ i, liftedHyperplane (p i) (w i) = h i) ∧
      liftedPolyhedron p w = {z | ∀ i, z ∈ h i ∨ IsAbove z (h i)} ∧
      (∀ i, powerCell p w i = {x | ∃ t, (x, t) ∈ h i ∧
        ∀ j, (x, t) ∈ h j ∨ IsAbove (x, t) (h j)}) ∧
      ∃ Φ : {F : Set (E × ℝ) // IsFace {z | ∀ i, z ∈ h i ∨ IsAbove z (h i)} F ∧ F.Nonempty ∧
          F ≠ {z | ∀ i, z ∈ h i ∨ IsAbove z (h i)}} ≃o diagramFaces (powerCell p w),
        ∀ F, (Φ F : Set E) = Prod.fst '' F.1 := by
  choose p w hpw using fun i => exists_liftedHyperplane_eq (hh i)
  have h1 : liftedPolyhedron p w = {z | ∀ i, z ∈ h i ∨ IsAbove z (h i)} := by
    simp only [liftedPolyhedron, hpw]
  refine ⟨p, w, hpw, h1, fun i => ?_, ?_⟩
  · ext x
    simp only [mem_ofPred_eq, ← hpw, mem_liftedHyperplane, isAbove_liftedHyperplane, exists_eq_left]
    rw [mem_powerCell]
    refine forall_congr' fun j => ?_
    rw [← liftedForm_le_iff, le_iff_eq_or_lt, eq_comm]
  · rw [← h1]
    exact ⟨powerFaceOrderIso p w, fun F => coe_powerFaceOrderIso p w F⟩

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The squared distance on an affine subspace**: for an isometric affine embedding `φ` and a
point `p` there are a point `q` and a constant `c` with `dist (φ y) p ^ 2 = dist y q ^ 2 + c`. -/
theorem exists_dist_sq_comp_eq (φ : F →ᵃⁱ[ℝ] E) (p : E) :
    ∃ (q : F) (c : ℝ), ∀ y, dist (φ y) p ^ 2 = dist y q ^ 2 + c := by
  let L : F →L[ℝ] E := φ.linearIsometry.toContinuousLinearMap
  have hφ : ∀ y, φ y = φ 0 + L y := fun y => by
    have := φ.map_vadd 0 y
    simpa [L, add_comm] using this
  have hL : ∀ y, ‖L y‖ = ‖y‖ := φ.linearIsometry.norm_map
  refine ⟨-(ContinuousLinearMap.adjoint L (φ 0 - p)),
    ‖φ 0 - p‖ ^ 2 - ‖ContinuousLinearMap.adjoint L (φ 0 - p)‖ ^ 2, fun y => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, hφ, add_sub_right_comm, norm_add_sq_real, hL, sub_neg_eq_add,
    norm_add_sq_real, ← ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  ring

/-- **A section of a power diagram by an affine subspace is a power diagram.** The subspace is given
as the image of an isometric affine embedding `φ`. -/
theorem exists_powerCell_section (φ : F →ᵃⁱ[ℝ] E) (p : ι → E) (w : ι → ℝ) :
    ∃ (q : ι → F) (v : ι → ℝ), (∀ i, φ ⁻¹' powerCell p w i = powerCell q v i) ∧
      diagramFaces (powerCell q v) =
        {C | C.Nonempty ∧ ∃ D ∈ diagramFaces (powerCell p w), C = φ ⁻¹' D} := by
  choose q c hc using fun i => exists_dist_sq_comp_eq φ (p i)
  have h1 : ∀ i, φ ⁻¹' powerCell p w i = powerCell q (fun i => w i - c i) i := fun i => by
    ext y
    rw [mem_preimage, mem_powerCell, mem_powerCell]
    refine forall_congr' fun j => ?_
    rw [hc, hc]
    constructor <;> intro h <;> linarith
  refine ⟨q, fun i => w i - c i, h1, ?_⟩
  have h2 : ∀ σ : Set ι, ⋂ i ∈ σ, powerCell q (fun i => w i - c i) i =
      φ ⁻¹' ⋂ i ∈ σ, powerCell p w i := fun σ => by
    simp only [← h1, preimage_iInter]
  ext C
  constructor
  · rintro ⟨hC, σ, hσ, rfl⟩
    refine ⟨hC, ⋂ i ∈ σ, powerCell p w i, ⟨?_, σ, hσ, rfl⟩, h2 σ⟩
    rw [h2] at hC
    exact nonempty_of_nonempty_preimage hC
  · rintro ⟨hC, _, ⟨-, σ, hσ, rfl⟩, rfl⟩
    exact ⟨hC, σ, hσ, (h2 σ).symm⟩

end TopComb.VoronoiDiagrams
