module

public import TopComb.Geometry.QuotientManifold.SubmanifoldRelation
public import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Chapter I, Section 5: quotients of manifolds by equivalence relations

Proposition (5.1) of Chapter I of T. tom Dieck, *Transformation Groups* (p. 38), whose proof is
Exercise 4 of (5.18) (p. 45). A manifold is a Hausdorff second countable smooth manifold without
boundary. A submanifold `R ⊆ M × M` is given by a manifold `N` and a smooth embedding
`ι : N → M × M` with image `R`; the projection `pr₁ : R → M` is then `a ↦ (ι a).1`.
-/

public section

open Set Module Manifold TopComb

open scoped ContDiff Manifold

namespace TomDieck

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [SecondCountableTopology M] [ChartedSpace HM M]
  [IsManifold IM ∞ M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]

/-- **Proposition I.(5.1)** (p. 38) and **Exercise I.(5.18) 4** (p. 45). Let `R` be an equivalence
relation on the manifold `M`. If `R` is a closed submanifold of `M × M` and `pr₁ : R → M` is a
submersion, then `M/R`, with the quotient topology, is a Hausdorff second countable space and
carries the structure of a smooth manifold such that `M → M/R` is a submersion. The dimension of
`M/R` is `2 dim M - dim R`. -/
theorem proposition_I_5_1 (R : Setoid M) (ι : N → M × M)
    (hι : IsSmoothEmbedding IN (IM.prod IM) ∞ ι) (hR : range ι = {p | R p.1 p.2})
    (hcl : IsClosed {p : M × M | R p.1 p.2}) (hsub : IsSubmersion IN IM ∞ fun a => (ι a).1) :
    T2Space (Quotient R) ∧ SecondCountableTopology (Quotient R) ∧
      ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin (2 * finrank ℝ EM - finrank ℝ EN))) (Quotient R),
        IsManifold (𝓡 (2 * finrank ℝ EM - finrank ℝ EN)) ∞ (Quotient R) ∧
          IsSubmersion IM (𝓡 (2 * finrank ℝ EM - finrank ℝ EN)) ∞ (Quotient.mk R) :=
  ⟨t2Space_quotient_of_isSubmersion hι hR hsub (hR ▸ hcl),
    Topology.IsOpenQuotientMap.secondCountableTopology
      (hasSmoothTransports_of_isSubmersion hι hR hsub).isOpenQuotientMap,
    exists_isManifold_quotient (by simp) hι hR hsub finrank_euclideanSpace_fin⟩

end TomDieck
