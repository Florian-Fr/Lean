import RandomThresholds.TopologyQuadrangleSoundness
import RandomThresholds.PlanarEnumerationQuadrangle

/-! Actual root-quadrangle catalogue witness soundness. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
open AbstractSimplicialComplex
open AbstractSimplicialComplex.EdgePathClass
open PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open PlanarEnumeration

variable {U W : Type} [LinearOrder U] [Finite U] [DecidableEq W]
variable (G : SimpleGraph W) {r x z w : U}

theorem rootQuadrangle_boundary_edges (D : RootQuadrangle r x z w) :
    ({r,z} : Finset U) ∈ D.disk ∧ ({z,x} : Finset U) ∈ D.disk ∧
      ({r,w} : Finset U) ∈ D.disk ∧ ({w,x} : Finset U) ∈ D.disk := by
  have H : quadBoundary r x z w ≤ D.disk := by
    rw [← D.boundary]
    exact pseudomanifoldBoundary_le _ 2
  refine ⟨H (mem_quadBoundary_iff.mpr ⟨by simp,Or.inl (Finset.Subset.refl _)⟩),?_,?_,?_⟩
  · apply H
    exact mem_quadBoundary_iff.mpr ⟨by simp,Or.inr (Or.inl (by simp [Finset.insert_subset_iff]))⟩
  · apply H
    exact mem_quadBoundary_iff.mpr ⟨by simp,Or.inr (Or.inr (Or.inl (Finset.Subset.refl _)))⟩
  · apply H
    exact mem_quadBoundary_iff.mpr ⟨by simp,Or.inr (Or.inr (Or.inr (by simp [Finset.insert_subset_iff])))⟩

/-- Any actual root quadrangle in the catalogue, including each genuine
irreducible one, gives equal two-edge path classes when every disk
edge has been exposed or tested present under an injective labeling. -/
theorem rootQuadrangle_graph_sound (D : RootQuadrangle r x z w)
    (h : Distinct4 r x z w) (φ : U → W) (hφ : Function.Injective φ)
    (hedge : ∀ a b : U, a ≠ b → ({a,b} : Finset U) ∈ D.disk → G.Adj (φ a) (φ b)) :
    (ofEdge ((clique_isEdge_iff G).mpr (.inr (hedge r z h.vz (rootQuadrangle_boundary_edges D).1)))).comp
      (ofEdge ((clique_isEdge_iff G).mpr (.inr (hedge z x h.xz.symm (rootQuadrangle_boundary_edges D).2.1)))) =
    (ofEdge ((clique_isEdge_iff G).mpr (.inr (hedge r w h.vw (rootQuadrangle_boundary_edges D).2.2.1)))).comp
      (ofEdge ((clique_isEdge_iff G).mpr (.inr (hedge w x h.xw.symm (rootQuadrangle_boundary_edges D).2.2.2)))) :=
  labeled_disk_quad_edgepath_eq G D.disk D.isBall φ hφ hedge r z x w
    h.vz h.xz.symm h.vw h.xw.symm (rootQuadrangle_boundary_edges D).1
    (rootQuadrangle_boundary_edges D).2.1 (rootQuadrangle_boundary_edges D).2.2.1
    (rootQuadrangle_boundary_edges D).2.2.2

end RandomThresholds
