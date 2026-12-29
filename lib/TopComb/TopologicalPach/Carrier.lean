module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
public import Mathlib.Analysis.Convex.Combination
import TauCeti.Order.Chain

/-!
# A map prescribed at the barycenters of faces

For the upper bound in arXiv:1610.05053 the labels of nested faces form a chain
of subspaces. Barycentric subdivision makes each image point a convex combination
of the labels on a single chain.
-/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open Finset TauCeti AbstractSimplicialComplex
open TauCeti.PreAbstractSimplicialComplex

variable {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)

/-- A nonempty face, serving as a vertex of the barycentric subdivision. -/
abbrev Cell := SetLike.Face K.toPreAbstractSimplicialComplex

/-- A barycentric version of Claim 3.2 in arXiv:1610.05053. -/
theorem exists_carried {d : ℕ} (p : Cell K → Fin d → ℝ) :
    ∃ f : K.Realization → Fin d → ℝ, Continuous f ∧ ∀ x,
      ∃ S : Finset (Cell K), S.Nonempty ∧ IsChain (· ≤ ·) (S : Set (Cell K)) ∧
        (∀ s ∈ S, s.val ⊆ x.val.support) ∧ f x ∈ convexHull ℝ (p '' (S : Set _)) := by
  classical
  let L := barycentricSubdivision K.toPreAbstractSimplicialComplex
  let e := barycentricSubdivisionRealizationHomeomorph K
  let g (y : L.Realization) := ∑ s : Cell K, y.val s • p s
  have hg : Continuous g := by
    apply continuous_finsetSum
    intro s _
    exact ((continuous_apply s).comp (continuous_realization_coe L)).smul continuous_const
  refine ⟨g ∘ e.symm, hg.comp e.symm.continuous, ?_⟩
  intro x
  let y : L.Realization := e.symm x
  have hc := support_mem L y
  obtain ⟨hne, hch⟩ := mem_barycentricSubdivision_iff.mp hc
  obtain ⟨s, hs, hmax⟩ := IsChain.exists_isGreatest hch y.val.support.finite_toSet
    (Finset.coe_nonempty.mpr hne)
  have hy : x.val.support = s.val := by
    have hx : barycentricSubdivisionRealizationMap K y = x := by
      rw [← barycentricSubdivisionRealizationHomeomorph_apply]
      exact e.apply_symm_apply x
    rw [← hx, barycentricSubdivisionRealizationMap_val]
    exact support_barycentricSubdivisionLinearMap_eq_greatest K
      (Realization.nonneg L y) hs (fun a ha => hmax ha)
  refine ⟨y.val.support, hne, hch, fun a ha => hy.symm ▸ hmax ha, ?_⟩
  change ∑ s : Cell K, y.val s • p s ∈ _
  rw [← sum_subset (subset_univ y.val.support) (fun s _ hs => by
    rw [Finsupp.notMem_support_iff.mp hs, zero_smul])]
  exact (convex_convexHull ℝ _).sum_mem (fun s _ => Realization.nonneg L y s)
    (Realization.sum_eq_one L y)
    (fun s hs => subset_convexHull ℝ _ (Set.mem_image_of_mem p hs))

end TopComb.TopologicalPach
