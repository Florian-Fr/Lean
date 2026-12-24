module

public import TopComb.EquivariantRetracts.SmoothManifolds

/-!
# Chapter II, Section 8: differentiable `G`-manifolds are `G`-ENRs

T. tom Dieck, *Transformation Groups*, II (8.7), p. 158.

A Lie group is Mathlib's `LieGroup I ∞ G` for a model with corners `I` on a finite-dimensional real
vector space. A differentiable `G`-manifold is a smooth Hausdorff second countable manifold without
boundary with a smooth action (`ContMDiffSMul I IM ∞ G M`). A `G`-ENR is `TopComb.IsGENR G M`.
-/

@[expose] public section

open TopComb
open scoped ContDiff Manifold

namespace TomDieck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [T2Space M] [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]

include I IM

/-- **Proposition II.(8.7)** (p. 158). Let `G` be a compact Lie group. A differentiable `G`-manifold
`M` with a finite number of orbit types is a `G`-ENR. -/
theorem proposition_II_8_7 (hfin : (Set.range (orbitTypeOf G : M → OrbitType G)).Finite) :
    IsGENR G M :=
  isGENR_of_contMDiffSMul IM I G M hfin

end TomDieck
